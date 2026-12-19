use rustc_middle::mir::{Operand, Place, Rvalue};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicApi {
    Read,
    Write,
    ReadWrite,
}

pub fn atomic_api_from_name(fn_name: &str) -> Option<AtomicApi> {
    let last_segment = fn_name.rsplit("::").next().unwrap_or(fn_name);
    match last_segment {
        "load" => Some(AtomicApi::Read),
        "store" => Some(AtomicApi::Write),
        "compare_exchange"
        | "compare_exchange_weak"
        | "fetch_add"
        | "fetch_sub"
        | "fetch_and"
        | "fetch_or"
        | "fetch_xor"
        | "fetch_max"
        | "fetch_min"
        | "fetch_nand"
        | "fetch_update"
        | "swap" => Some(AtomicApi::ReadWrite),
        _ => None,
    }
}

pub fn operand_place<'a, 'tcx>(operand: &'a Operand<'tcx>) -> Option<&'a Place<'tcx>> {
    match operand {
        Operand::Move(place) | Operand::Copy(place) => Some(place),
        _ => None,
    }
}

pub fn rvalue_read_places<'a, 'tcx>(rvalue: &'a Rvalue<'tcx>) -> Vec<&'a Place<'tcx>> {
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand) => operand_place(operand).into_iter().collect(),
        Rvalue::BinaryOp(_, pair) => {
            let (left, right) = &**pair;
            [operand_place(left), operand_place(right)]
                .into_iter()
                .flatten()
                .collect()
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Discriminant(place)
        | Rvalue::CopyForDeref(place) => vec![place],
        Rvalue::Aggregate(_, operands) => operands.iter().filter_map(operand_place).collect(),
        _ => Vec::new(),
    }
}
