use criterion::{Criterion, criterion_group, criterion_main};
use pn_backend::engine::{ExploreConfig, explore};
use pn_backend::ir::{
    CompiledNet, DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind,
    SemanticAction, SourceAnchorId,
};

fn synthetic_concurrent_net(threads: usize) -> CompiledNet {
    let mut db = DiagnosticDb::new();
    let f = db.intern("worker");
    let mut nb = NetBuilder::new();
    let mut res = Vec::new();
    for i in 0..threads {
        let r = db.add_resource(
            format!("m{i}"),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );
        let p = nb.add_place(
            format!("m{i}"),
            PlaceRoleKind::ResourcePool(r),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        res.push((r, p));
    }
    for i in 0..threads {
        let u = db.add_exec_unit(
            ExecUnitKind::OsThread,
            format!("t{i}"),
            f,
            SourceAnchorId::NONE,
        );
        let mut prev = nb.add_place(
            format!("t{i}_0"),
            PlaceRoleKind::Control(u),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        for step in 0..4 {
            let nxt = nb.add_place(
                format!("t{i}_{}", step + 1),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let t = nb.add_transition(
                format!("t{i}_s{step}"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            nb.add_input(prev, t, 1);
            nb.add_output(t, nxt, 1);
            prev = nxt;
        }
        let (r, mp) = res[i];
        let mid = nb.add_place(
            format!("t{i}_locked"),
            PlaceRoleKind::Control(u),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let end = nb.add_place(
            format!("t{i}_end"),
            PlaceRoleKind::FuncEnd(u),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let tl = nb.add_transition(
            format!("t{i}_lock"),
            Some(u),
            SemanticAction::AcquireEnter {
                unit: u,
                res: r,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(prev, tl, 1);
        nb.add_input(mp, tl, 1);
        nb.add_output(tl, mid, 1);
        let tu = nb.add_transition(
            format!("t{i}_unlock"),
            Some(u),
            SemanticAction::Release {
                unit: u,
                res: r,
                is_write: true,
                is_cleanup: false,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(mid, tu, 1);
        nb.add_output(tu, mp, 1);
        nb.add_output(tu, end, 1);
    }
    nb.build()
}

fn bench_explore(c: &mut Criterion) {
    let net = synthetic_concurrent_net(4);
    c.bench_function("explore_4_threads_seq", |b| {
        b.iter(|| explore(&net, &ExploreConfig::default(), &[]))
    });
    c.bench_function("explore_4_threads_por", |b| {
        b.iter(|| {
            explore(
                &net,
                &ExploreConfig {
                    use_por: true,
                    ..ExploreConfig::default()
                },
                &[],
            )
        })
    });
}

criterion_group!(benches, bench_explore);
criterion_main!(benches);
