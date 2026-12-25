use std::fmt;

use miette::{Diagnostic, SourceSpan};
use thiserror::Error;
use winnow::ascii::{digit1, multispace0};
use winnow::combinator::{alt, delimited, opt, preceded, separated};
use winnow::prelude::*;
use winnow::token::take_while;

use crate::ast::{
    AtomPred, CmpOp, CtlFormula, FairnessConstraint, LtlFormula, PlaceRef, ResRef, SpecFormula,
    TransFilter, UnitRef,
};

#[derive(Debug, Error, Diagnostic)]
#[error("Specification formula parse error: {message}")]
#[diagnostic(code(pn_check::dsl::parse_error))]
pub struct DslParseError {
    #[source_code]
    pub src: String,
    #[label("{message}")]
    pub span: SourceSpan,
    pub message: String,
}

impl DslParseError {
    fn at(src: &str, offset: usize, message: impl Into<String>) -> Self {
        let len = if offset < src.len() { 1 } else { 0 };
        Self {
            src: src.to_string(),
            span: SourceSpan::from((offset.min(src.len()), len)),
            message: message.into(),
        }
    }
}

/// Parses a temporal specification string (`INV: ...`, `CTL: ...`, `LTL: ...`, or
/// `FAIR(J(...), C(..., ...)) => CTL|LTL: ...`) into a `SpecFormula`.
pub fn parse_spec(input: &str) -> Result<SpecFormula, DslParseError> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err(DslParseError::at(input, 0, "empty specification"));
    }

    let mut slice = input;
    match spec_parser.parse_next(&mut slice) {
        Ok(spec) => {
            let _ = multispace0::<&str, winnow::error::ContextError>.parse_next(&mut slice);
            if !slice.is_empty() {
                let offset = input.len() - slice.len();
                return Err(DslParseError::at(
                    input,
                    offset,
                    format!("unexpected trailing input near '{}'", slice.chars().take(24).collect::<String>()),
                ));
            }
            Ok(spec)
        }
        Err(_) => {
            let offset = input.len().saturating_sub(slice.len());
            Err(DslParseError::at(
                input,
                offset,
                "invalid temporal logic syntax",
            ))
        }
    }
}

/// Convenience helper for `--spec` CLI inputs and `[specs]` config entries.
pub fn parse_spec_named(default_name: &str, input: &str) -> Result<SpecFormula, DslParseError> {
    let mut spec = parse_spec(input)?;
    let has_default = match &spec {
        SpecFormula::Invariant { name, .. }
        | SpecFormula::Ctl { name, .. }
        | SpecFormula::Ltl { name, .. } => name.is_empty(),
    };
    if has_default {
        match &mut spec {
            SpecFormula::Invariant { name, .. }
            | SpecFormula::Ctl { name, .. }
            | SpecFormula::Ltl { name, .. } => {
                *name = default_name.to_string();
            }
        }
    }
    Ok(spec)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SpecKindTag {
    Inv,
    Ctl,
    Ltl,
}

#[derive(Debug, Clone)]
enum ExprNode {
    Atom(AtomPred),
    Not(Box<ExprNode>),
    And(Box<ExprNode>, Box<ExprNode>),
    Or(Box<ExprNode>, Box<ExprNode>),
    Implies(Box<ExprNode>, Box<ExprNode>),
    Iff(Box<ExprNode>, Box<ExprNode>),
    Unary { op: TemporalUnaryOp, arg: Box<ExprNode> },
    Binary { op: TemporalBinaryOp, lhs: Box<ExprNode>, rhs: Box<ExprNode> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TemporalUnaryOp {
    EX,
    AX,
    EF,
    AF,
    EG,
    AG,
    X,
    F,
    G,
    Y,
    O,
    H,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TemporalBinaryOp {
    EU,
    AU,
    U,
    R,
    W,
    S,
}

impl ExprNode {
    fn contains_ctl(&self) -> bool {
        match self {
            Self::Atom(_) => false,
            Self::Not(a) => a.contains_ctl(),
            Self::And(a, b) | Self::Or(a, b) | Self::Implies(a, b) | Self::Iff(a, b) => {
                a.contains_ctl() || b.contains_ctl()
            }
            Self::Unary { op, arg } => {
                matches!(
                    op,
                    TemporalUnaryOp::EX
                        | TemporalUnaryOp::AX
                        | TemporalUnaryOp::EF
                        | TemporalUnaryOp::AF
                        | TemporalUnaryOp::EG
                        | TemporalUnaryOp::AG
                ) || arg.contains_ctl()
            }
            Self::Binary { op, lhs, rhs } => {
                matches!(op, TemporalBinaryOp::EU | TemporalBinaryOp::AU)
                    || lhs.contains_ctl()
                    || rhs.contains_ctl()
            }
        }
    }

    fn contains_ltl(&self) -> bool {
        match self {
            Self::Atom(_) => false,
            Self::Not(a) => a.contains_ltl(),
            Self::And(a, b) | Self::Or(a, b) | Self::Implies(a, b) | Self::Iff(a, b) => {
                a.contains_ltl() || b.contains_ltl()
            }
            Self::Unary { op, arg } => {
                matches!(
                    op,
                    TemporalUnaryOp::X
                        | TemporalUnaryOp::F
                        | TemporalUnaryOp::G
                        | TemporalUnaryOp::Y
                        | TemporalUnaryOp::O
                        | TemporalUnaryOp::H
                ) || arg.contains_ltl()
            }
            Self::Binary { op, lhs, rhs } => {
                matches!(
                    op,
                    TemporalBinaryOp::U | TemporalBinaryOp::R | TemporalBinaryOp::W | TemporalBinaryOp::S
                ) || lhs.contains_ltl()
                    || rhs.contains_ltl()
            }
        }
    }

    fn into_ctl(self) -> Result<CtlFormula, &'static str> {
        Ok(match self {
            Self::Atom(AtomPred::Fired(_) | AtomPred::Stepped(_)) => {
                return Err("edge predicates fired(...)/stepped(...) are only supported in LTL; use enabled(...) in INV/CTL");
            }
            Self::Atom(a) => CtlFormula::Atom(a),
            Self::Not(x) => CtlFormula::Not(Box::new(x.into_ctl()?)),
            Self::And(l, r) => CtlFormula::And(Box::new(l.into_ctl()?), Box::new(r.into_ctl()?)),
            Self::Or(l, r) => CtlFormula::Or(Box::new(l.into_ctl()?), Box::new(r.into_ctl()?)),
            Self::Implies(l, r) => {
                CtlFormula::Implies(Box::new(l.into_ctl()?), Box::new(r.into_ctl()?))
            }
            Self::Iff(l, r) => {
                let l = l.into_ctl()?;
                let r = r.into_ctl()?;
                CtlFormula::And(
                    Box::new(CtlFormula::Implies(Box::new(l.clone()), Box::new(r.clone()))),
                    Box::new(CtlFormula::Implies(Box::new(r), Box::new(l))),
                )
            }
            Self::Unary { op, arg } => {
                let inner = Box::new(arg.into_ctl()?);
                match op {
                    TemporalUnaryOp::EX => CtlFormula::EX(inner),
                    TemporalUnaryOp::AX => CtlFormula::AX(inner),
                    TemporalUnaryOp::EF => CtlFormula::EF(inner),
                    TemporalUnaryOp::AF => CtlFormula::AF(inner),
                    TemporalUnaryOp::EG => CtlFormula::EG(inner),
                    TemporalUnaryOp::AG => CtlFormula::AG(inner),
                    _ => return Err("LTL temporal operator used inside CTL formula"),
                }
            }
            Self::Binary { op, lhs, rhs } => {
                let l = Box::new(lhs.into_ctl()?);
                let r = Box::new(rhs.into_ctl()?);
                match op {
                    TemporalBinaryOp::EU => CtlFormula::EU(l, r),
                    TemporalBinaryOp::AU => CtlFormula::AU(l, r),
                    _ => return Err("LTL temporal binary operator used inside CTL formula"),
                }
            }
        })
    }

    fn into_ltl(self) -> Result<LtlFormula, &'static str> {
        Ok(match self {
            Self::Atom(a) => LtlFormula::Atom(a),
            Self::Not(x) => LtlFormula::Not(Box::new(x.into_ltl()?)),
            Self::And(l, r) => LtlFormula::And(Box::new(l.into_ltl()?), Box::new(r.into_ltl()?)),
            Self::Or(l, r) => LtlFormula::Or(Box::new(l.into_ltl()?), Box::new(r.into_ltl()?)),
            Self::Implies(l, r) => {
                LtlFormula::Implies(Box::new(l.into_ltl()?), Box::new(r.into_ltl()?))
            }
            Self::Iff(l, r) => {
                let l = l.into_ltl()?;
                let r = r.into_ltl()?;
                LtlFormula::And(
                    Box::new(LtlFormula::Implies(Box::new(l.clone()), Box::new(r.clone()))),
                    Box::new(LtlFormula::Implies(Box::new(r), Box::new(l))),
                )
            }
            Self::Unary { op, arg } => {
                let inner = Box::new(arg.into_ltl()?);
                match op {
                    TemporalUnaryOp::X => LtlFormula::X(inner),
                    TemporalUnaryOp::F => LtlFormula::F(inner),
                    TemporalUnaryOp::G => LtlFormula::G(inner),
                    TemporalUnaryOp::Y => LtlFormula::Y(inner),
                    TemporalUnaryOp::O => LtlFormula::O(inner),
                    TemporalUnaryOp::H => LtlFormula::H(inner),
                    _ => return Err("CTL branching operator used inside LTL formula"),
                }
            }
            Self::Binary { op, lhs, rhs } => {
                let l = Box::new(lhs.into_ltl()?);
                let r = Box::new(rhs.into_ltl()?);
                match op {
                    TemporalBinaryOp::U => LtlFormula::U(l, r),
                    TemporalBinaryOp::R => LtlFormula::R(l, r),
                    TemporalBinaryOp::W => LtlFormula::W(l, r),
                    TemporalBinaryOp::S => LtlFormula::S(l, r),
                    _ => return Err("CTL E[...]/A[...] operator used inside LTL formula"),
                }
            }
        })
    }
}

fn ws<'i, O>(
    mut inner: impl Parser<&'i str, O, winnow::error::ContextError>,
) -> impl Parser<&'i str, O, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let _ = multispace0.parse_next(input)?;
        let out = inner.parse_next(input)?;
        let _ = multispace0.parse_next(input)?;
        Ok(out)
    }
}

fn ident<'i>(input: &mut &'i str) -> winnow::Result<String> {
    let s: &str = take_while(1.., |c: char| {
        c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '#' | ':' | '.')
    })
    .parse_next(input)?;
    Ok(s.to_string())
}

fn quoted_str<'i>(input: &mut &'i str) -> winnow::Result<String> {
    delimited(
        '"',
        take_while(0.., |c: char| c != '"'),
        '"',
    )
    .map(ToString::to_string)
    .parse_next(input)
}

fn name_or_quoted<'i>(input: &mut &'i str) -> winnow::Result<String> {
    ws(alt((quoted_str, ident))).parse_next(input)
}

fn unit_ref<'i>(input: &mut &'i str) -> winnow::Result<UnitRef> {
    ws(alt((
        digit1.try_map(|s: &str| s.parse::<u32>().map(UnitRef::Id)),
        quoted_str.map(UnitRef::Name),
        ident.map(UnitRef::Name),
    )))
    .parse_next(input)
}

fn res_ref<'i>(input: &mut &'i str) -> winnow::Result<ResRef> {
    ws(alt((
        digit1.try_map(|s: &str| s.parse::<u32>().map(ResRef::Id)),
        quoted_str.map(ResRef::Name),
        ident.map(ResRef::Name),
    )))
    .parse_next(input)
}

fn place_ref<'i>(input: &mut &'i str) -> winnow::Result<PlaceRef> {
    ws(alt((
        digit1.try_map(|s: &str| s.parse::<u32>().map(PlaceRef::Id)),
        quoted_str.map(PlaceRef::Name),
        ident.map(PlaceRef::Name),
    )))
    .parse_next(input)
}

fn cmp_op<'i>(input: &mut &'i str) -> winnow::Result<CmpOp> {
    ws(alt((
        "==".value(CmpOp::Eq),
        "!=".value(CmpOp::Ne),
        "<=".value(CmpOp::Le),
        ">=".value(CmpOp::Ge),
        "<".value(CmpOp::Lt),
        ">".value(CmpOp::Gt),
        "=".value(CmpOp::Eq),
    )))
    .parse_next(input)
}

fn keyword<'i>(kw: &'static str) -> impl Parser<&'i str, &'i str, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let _ = multispace0.parse_next(input)?;
        if !input.starts_with(kw) {
            return Err(winnow::error::ContextError::new());
        }
        let rest = &input[kw.len()..];
        if let Some(next_ch) = rest.chars().next()
            && (next_ch.is_ascii_alphanumeric() || next_ch == '_')
        {
            return Err(winnow::error::ContextError::new());
        }
        *input = rest;
        let _ = multispace0.parse_next(input)?;
        Ok(kw)
    }
}

fn spec_prefix<'i>(input: &mut &'i str) -> winnow::Result<(SpecKindTag, Option<String>)> {
    let tag = ws(alt((
        keyword("INV").value(SpecKindTag::Inv),
        keyword("CTL").value(SpecKindTag::Ctl),
        keyword("LTL").value(SpecKindTag::Ltl),
    )))
    .parse_next(input)?;
    let custom_name = opt(ws(quoted_str)).parse_next(input)?;
    ws(":").parse_next(input)?;
    Ok((tag, custom_name))
}

#[derive(Debug)]
struct MsgErr(&'static str);

impl fmt::Display for MsgErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for MsgErr {}

fn fairness_item<'i>(input: &mut &'i str) -> winnow::Result<FairnessConstraint> {
    ws(alt((
        delimited(
            (keyword("C"), ws("(")),
            (expr_iff, ws(","), expr_iff),
            ws(")"),
        )
        .try_map(|(t, _, r)| {
            Ok::<_, MsgErr>(FairnessConstraint::Compassion {
                trigger: t.into_ltl().map_err(MsgErr)?,
                response: r.into_ltl().map_err(MsgErr)?,
            })
        }),
        delimited((opt(keyword("J")), ws("(")), expr_iff, ws(")")).try_map(|f| {
            Ok::<_, MsgErr>(FairnessConstraint::Justice(f.into_ltl().map_err(MsgErr)?))
        }),
        expr_iff.try_map(|f| Ok::<_, MsgErr>(FairnessConstraint::Justice(f.into_ltl().map_err(MsgErr)?))),
    )))
    .parse_next(input)
}

fn fairness_clause<'i>(input: &mut &'i str) -> winnow::Result<Vec<FairnessConstraint>> {
    let items: Vec<FairnessConstraint> = delimited(
        (keyword("FAIR"), ws("(")),
        separated(1.., fairness_item, ws(",")),
        ws(")"),
    )
    .parse_next(input)?;
    ws("=>").parse_next(input)?;
    Ok(items)
}

fn spec_parser<'i>(input: &mut &'i str) -> winnow::Result<SpecFormula> {
    let _ = multispace0.parse_next(input)?;
    let leading_fair = opt(fairness_clause).parse_next(input)?;
    let prefix = opt(spec_prefix).parse_next(input)?;
    let trailing_fair = if leading_fair.is_none() {
        opt(fairness_clause).parse_next(input)?
    } else {
        None
    };
    let fairness = leading_fair.or(trailing_fair).unwrap_or_default();
    let body = expr_iff.parse_next(input)?;

    match prefix {
        Some((SpecKindTag::Inv, name)) => {
            let pred = body
                .into_ctl()
                .map_err(|_| winnow::error::ContextError::new())?;
            Ok(SpecFormula::Invariant {
                name: name.unwrap_or_default(),
                pred,
            })
        }
        Some((SpecKindTag::Ctl, name)) => {
            let formula = body
                .into_ctl()
                .map_err(|_| winnow::error::ContextError::new())?;
            Ok(SpecFormula::Ctl {
                name: name.unwrap_or_default(),
                fairness,
                formula,
            })
        }
        Some((SpecKindTag::Ltl, name)) => {
            let formula = body
                .into_ltl()
                .map_err(|_| winnow::error::ContextError::new())?;
            Ok(SpecFormula::Ltl {
                name: name.unwrap_or_default(),
                fairness,
                formula,
            })
        }
        None => {
            if body.contains_ctl() && !body.contains_ltl() {
                let formula = body
                    .into_ctl()
                    .map_err(|_| winnow::error::ContextError::new())?;
                Ok(SpecFormula::Ctl {
                    name: String::new(),
                    fairness,
                    formula,
                })
            } else if body.contains_ltl() || !fairness.is_empty() {
                let formula = body
                    .into_ltl()
                    .map_err(|_| winnow::error::ContextError::new())?;
                Ok(SpecFormula::Ltl {
                    name: String::new(),
                    fairness,
                    formula,
                })
            } else {
                let pred = body
                    .into_ctl()
                    .map_err(|_| winnow::error::ContextError::new())?;
                Ok(SpecFormula::Invariant {
                    name: String::new(),
                    pred,
                })
            }
        }
    }
}

fn expr_iff<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let mut lhs = expr_implies.parse_next(input)?;
    while opt(ws("<->")).parse_next(input)?.is_some() {
        let rhs = expr_implies.parse_next(input)?;
        lhs = ExprNode::Iff(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn expr_implies<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let lhs = expr_or.parse_next(input)?;
    if opt(ws("->")).parse_next(input)?.is_some() {
        let rhs = expr_implies.parse_next(input)?;
        Ok(ExprNode::Implies(Box::new(lhs), Box::new(rhs)))
    } else {
        Ok(lhs)
    }
}

fn expr_or<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let mut lhs = expr_and.parse_next(input)?;
    while opt(ws(alt(("||", "\\/")))).parse_next(input)?.is_some() {
        let rhs = expr_and.parse_next(input)?;
        lhs = ExprNode::Or(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn expr_and<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let mut lhs = expr_bin_temporal.parse_next(input)?;
    while opt(ws(alt(("&&", "/\\")))).parse_next(input)?.is_some() {
        let rhs = expr_bin_temporal.parse_next(input)?;
        lhs = ExprNode::And(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn expr_bin_temporal<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let mut lhs = expr_unary.parse_next(input)?;
    while let Some(op) = opt(alt((
        keyword("U").value(TemporalBinaryOp::U),
        keyword("R").value(TemporalBinaryOp::R),
        keyword("W").value(TemporalBinaryOp::W),
        keyword("S").value(TemporalBinaryOp::S),
    )))
    .parse_next(input)?
    {
        let rhs = expr_unary.parse_next(input)?;
        lhs = ExprNode::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        };
    }
    Ok(lhs)
}

fn expr_unary<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let _ = multispace0.parse_next(input)?;
    if opt(ws("!")).parse_next(input)?.is_some() {
        let inner = expr_unary.parse_next(input)?;
        return Ok(ExprNode::Not(Box::new(inner)));
    }
    if let Some(op) = opt(alt((
        keyword("EX").value(TemporalUnaryOp::EX),
        keyword("AX").value(TemporalUnaryOp::AX),
        keyword("EF").value(TemporalUnaryOp::EF),
        keyword("AF").value(TemporalUnaryOp::AF),
        keyword("EG").value(TemporalUnaryOp::EG),
        keyword("AG").value(TemporalUnaryOp::AG),
        keyword("X").value(TemporalUnaryOp::X),
        keyword("F").value(TemporalUnaryOp::F),
        keyword("G").value(TemporalUnaryOp::G),
        keyword("Y").value(TemporalUnaryOp::Y),
        keyword("O").value(TemporalUnaryOp::O),
        keyword("H").value(TemporalUnaryOp::H),
    )))
    .parse_next(input)?
    {
        let inner = expr_unary.parse_next(input)?;
        return Ok(ExprNode::Unary {
            op,
            arg: Box::new(inner),
        });
    }
    expr_primary.parse_next(input)
}

fn expr_primary<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    let _ = multispace0.parse_next(input)?;
    // CTL binary `E[lhs U rhs]` and `A[lhs U rhs]`
    if opt(keyword("E")).parse_next(input)?.is_some() {
        let (lhs, _, rhs) = delimited(
            ws("["),
            (expr_iff, keyword("U"), expr_iff),
            ws("]"),
        )
        .parse_next(input)?;
        return Ok(ExprNode::Binary {
            op: TemporalBinaryOp::EU,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        });
    }
    if opt(keyword("A")).parse_next(input)?.is_some() {
        let (lhs, _, rhs) = delimited(
            ws("["),
            (expr_iff, keyword("U"), expr_iff),
            ws("]"),
        )
        .parse_next(input)?;
        return Ok(ExprNode::Binary {
            op: TemporalBinaryOp::AU,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        });
    }
    if input.trim_start().starts_with('(') {
        return delimited(ws("("), expr_iff, ws(")")).parse_next(input);
    }
    atom_pred.map(ExprNode::Atom).parse_next(input)
}

fn atom_pred<'i>(input: &mut &'i str) -> winnow::Result<AtomPred> {
    ws(alt((
        keyword("true").value(AtomPred::True),
        keyword("false").value(AtomPred::False),
        keyword("deadlocked").value(AtomPred::Deadlocked),
        keyword("all_finished").value(AtomPred::AllFinished),
        keyword("co_enabled_race").value(AtomPred::CoEnabledRace),
        keyword("sync_lock_at_await").value(AtomPred::SyncLockAtAwait),
        keyword("double_lock").value(AtomPred::DoubleLock),
        delimited(
            (keyword("holds"), ws("(")),
            (unit_ref, ws(","), res_ref),
            ws(")"),
        )
        .map(|(unit, _, res)| AtomPred::Holds { unit, res }),
        delimited(
            (keyword("contends"), ws("(")),
            (unit_ref, ws(","), res_ref),
            ws(")"),
        )
        .map(|(unit, _, res)| AtomPred::Contends { unit, res }),
        delimited(
            (keyword("waiting"), ws("(")),
            (unit_ref, ws(","), res_ref),
            ws(")"),
        )
        .map(|(unit, _, res)| AtomPred::Waiting { unit, res }),
        delimited((keyword("enabled"), ws("(")), trans_filter, ws(")"))
            .map(AtomPred::Enabled),
        delimited((keyword("fired"), ws("(")), trans_filter, ws(")"))
            .map(AtomPred::Fired),
        delimited((keyword("stepped"), ws("(")), trans_filter, ws(")"))
            .map(AtomPred::Stepped),
        delimited((keyword("unit_active"), ws("(")), unit_ref, ws(")"))
            .map(AtomPred::UnitActive),
        delimited((keyword("unit_finished"), ws("(")), unit_ref, ws(")"))
            .map(AtomPred::UnitFinished),
        (
            delimited((keyword("place"), ws("(")), place_ref, ws(")")),
            cmp_op,
            ws(digit1.try_map(|s: &str| s.parse::<u16>())),
        )
            .map(|(place, op, value)| AtomPred::PlaceCard { place, op, value }),
        (
            delimited((ws("M"), ws("[")), place_ref, ws("]")),
            cmp_op,
            ws(digit1.try_map(|s: &str| s.parse::<u16>())),
        )
            .map(|(place, op, value)| AtomPred::PlaceCard { place, op, value }),
    )))
    .parse_next(input)
}

fn trans_filter<'i>(input: &mut &'i str) -> winnow::Result<TransFilter> {
    filter_or.parse_next(input)
}

fn filter_or<'i>(input: &mut &'i str) -> winnow::Result<TransFilter> {
    let mut lhs = filter_and.parse_next(input)?;
    while opt(ws("||")).parse_next(input)?.is_some() {
        let rhs = filter_and.parse_next(input)?;
        lhs = TransFilter::Or(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn filter_and<'i>(input: &mut &'i str) -> winnow::Result<TransFilter> {
    let mut lhs = filter_primary.parse_next(input)?;
    while opt(ws("&&")).parse_next(input)?.is_some() {
        let rhs = filter_primary.parse_next(input)?;
        lhs = TransFilter::And(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn filter_primary<'i>(input: &mut &'i str) -> winnow::Result<TransFilter> {
    let _ = multispace0.parse_next(input)?;
    if opt(ws("!")).parse_next(input)?.is_some() {
        let inner = filter_primary.parse_next(input)?;
        return Ok(TransFilter::Not(Box::new(inner)));
    }
    if input.trim_start().starts_with('(') {
        return delimited(ws("("), trans_filter, ws(")")).parse_next(input);
    }
    ws(alt((
        alt((keyword("any"), "*")).value(TransFilter::Any),
        preceded((keyword("unit"), ws("=")), unit_ref).map(TransFilter::Unit),
        preceded((keyword("res"), ws("=")), res_ref).map(TransFilter::Resource),
        preceded((keyword("verb"), ws("=")), name_or_quoted).map(TransFilter::Verb),
        preceded(
            (keyword("trans"), ws("=")),
            ws(digit1.try_map(|s: &str| s.parse::<u32>())),
        )
        .map(TransFilter::TransId),
        name_or_quoted.map(TransFilter::Verb),
    )))
    .parse_next(input)
}

impl fmt::Display for SpecFormula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invariant { name, .. } => write!(f, "INV({name})"),
            Self::Ctl { name, .. } => write!(f, "CTL({name})"),
            Self::Ltl { name, .. } => write!(f, "LTL({name})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_inv_ctl_ltl_and_fairness_formulas() {
        let inv = parse_spec("INV: !deadlocked").unwrap();
        assert!(matches!(inv, SpecFormula::Invariant { .. }));

        let ctl = parse_spec(r#"CTL "no-lost-wake": AG(waiting(0, 1) -> AF(unit_finished(0) || enabled(verb=wake)))"#).unwrap();
        assert!(matches!(ctl, SpecFormula::Ctl { name, .. } if name == "no-lost-wake"));
        assert!(
            parse_spec("CTL: AG(fired(verb=wake))").is_err(),
            "edge predicate fired(...) must be rejected inside CTL"
        );
        assert!(
            parse_spec("INV: !stepped(verb=lock)").is_err(),
            "edge predicate stepped(...) must be rejected inside INV"
        );

        let fair_ltl = parse_spec(
            "FAIR(J(enabled(any) -> fired(any)), C(enabled(unit=0), fired(unit=0))) => LTL: G(contends(0, mtx) -> F(holds(0, mtx)))",
        )
        .unwrap();
        match fair_ltl {
            SpecFormula::Ltl { fairness, .. } => assert_eq!(fairness.len(), 2),
            other => panic!("unexpected: {other:?}"),
        }

        let past = parse_spec("LTL: G(fired(verb=unlock) -> O(fired(verb=lock)))").unwrap();
        assert!(matches!(past, SpecFormula::Ltl { .. }));

        let card = parse_spec("INV: M[Pool_0] >= 0 && !sync_lock_at_await && !co_enabled_race").unwrap();
        assert!(matches!(card, SpecFormula::Invariant { .. }));

        assert!(parse_spec("CTL: AG(broken ???)").is_err());
    }
}
