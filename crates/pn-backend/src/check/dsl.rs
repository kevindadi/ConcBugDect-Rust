//! Specification DSL parser and semantic validator for temporal properties.
//!
//! Parses user-supplied and built-in temporal specifications in three top-level modes:
//! - `INV ["name"]: <state_prop>` (desugared to `AG(<state_prop>)`; forbids `FAIR(...)`)
//! - `[FAIR(...) =>] CTL ["name"]: <ctl_formula>` (branching-time CTL with state-only fairness)
//! - `[FAIR(...) =>] LTL ["name"]: <ltl_formula>` (state-event future/past LTL with state/edge fairness)
//!
//! # Grammar & Validation Invariants
//! - **Non-greedy CTL Until (`E[phi U psi]` / `A[phi U psi]`)**: The left operand `phi` is
//!   parsed with unparenthesized LTL `U` disabled so `expr_bin_temporal` never greedily
//!   steals the `U psi` delimiter belonging to `E[...]`/`A[...]`.
//! - **Digit-prefixed identifiers**: Unquoted references (`place_ref`, `unit_ref`, `res_ref`)
//!   read a full identifier first and treat it as a numeric `Id` only when every character is
//!   an ASCII digit, so identifiers like `0_start` or `1_mtx` parse cleanly as `Name(...)`.
//! - **Bare parenthesized fairness**: Explicit `J(...)` and `C(..., ...)` wrappers require
//!   their leading keyword so bare parenthesized expressions like `FAIR((a || b) -> c)` fall
//!   through to `expr_iff` without premature `)` termination.
//! - **Fairness semantic checks**: Rejects `FAIR(...)` on `INV:`, and rejects edge predicates
//!   (`fired`/`stepped`) as well as temporal/past operators inside `FAIR(...)` on `CTL:`.

use std::fmt;

use miette::{Diagnostic, SourceSpan};
use thiserror::Error;
use winnow::ascii::{digit1, multispace0};
use winnow::combinator::{alt, delimited, opt, preceded, separated};
use winnow::prelude::*;
use winnow::token::take_while;

use crate::check::ast::{
    AtomPred, CmpOp, CtlFormula, FairnessConstraint, LtlFormula, PlaceRef, ResRef, SpecFormula,
    TransFilter, UnitRef,
};

#[derive(Debug, Error, Diagnostic)]
#[error("Specification formula parse error: {message}")]
#[diagnostic(code(crate::check::dsl::parse_error))]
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
/// `FAIR(J(...), C(..., ...)) => CTL|LTL: ...`) into a validated [`SpecFormula`].
pub fn parse_spec(input: &str) -> Result<SpecFormula, DslParseError> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err(DslParseError::at(input, 0, "empty specification"));
    }

    let mut slice = input;
    match spec_parser.parse_next(&mut slice) {
        Ok(parsed) => {
            let _ = multispace0::<&str, winnow::error::ContextError>.parse_next(&mut slice);
            if !slice.is_empty() {
                let offset = input.len() - slice.len();
                return Err(DslParseError::at(
                    input,
                    offset,
                    format!(
                        "unexpected trailing input near '{}'",
                        slice.chars().take(24).collect::<String>()
                    ),
                ));
            }
            validate_and_lower_spec(input, parsed)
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
    Unary {
        op: TemporalUnaryOp,
        arg: Box<ExprNode>,
    },
    Binary {
        op: TemporalBinaryOp,
        lhs: Box<ExprNode>,
        rhs: Box<ExprNode>,
    },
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

#[derive(Debug, Clone)]
enum RawFairness {
    Justice(ExprNode),
    Compassion {
        trigger: ExprNode,
        response: ExprNode,
    },
}

struct ParsedSpec {
    prefix: Option<(SpecKindTag, Option<String>)>,
    fairness: Vec<RawFairness>,
    body: ExprNode,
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

    /// Lowers a CTL `FAIR(...)` sub-expression into a purely state-propositional [`LtlFormula`],
    /// rejecting edge predicates (`fired`/`stepped`) and all temporal/past operators.
    fn into_ctl_fairness_ltl(self) -> Result<LtlFormula, &'static str> {
        Ok(match self {
            Self::Atom(AtomPred::Fired(_) | AtomPred::Stepped(_)) => {
                return Err("edge predicates fired(...)/stepped(...) are not supported inside CTL FAIR(...) constraints; use LTL:");
            }
            Self::Atom(a) => LtlFormula::Atom(a),
            Self::Not(x) => LtlFormula::Not(Box::new(x.into_ctl_fairness_ltl()?)),
            Self::And(l, r) => LtlFormula::And(
                Box::new(l.into_ctl_fairness_ltl()?),
                Box::new(r.into_ctl_fairness_ltl()?),
            ),
            Self::Or(l, r) => LtlFormula::Or(
                Box::new(l.into_ctl_fairness_ltl()?),
                Box::new(r.into_ctl_fairness_ltl()?),
            ),
            Self::Implies(l, r) => LtlFormula::Implies(
                Box::new(l.into_ctl_fairness_ltl()?),
                Box::new(r.into_ctl_fairness_ltl()?),
            ),
            Self::Iff(l, r) => {
                let l = l.into_ctl_fairness_ltl()?;
                let r = r.into_ctl_fairness_ltl()?;
                LtlFormula::And(
                    Box::new(LtlFormula::Implies(Box::new(l.clone()), Box::new(r.clone()))),
                    Box::new(LtlFormula::Implies(Box::new(r), Box::new(l))),
                )
            }
            Self::Unary { .. } | Self::Binary { .. } => {
                return Err("temporal operators are not supported inside CTL FAIR(...) constraints; use state propositions only");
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

fn lower_fairness_ctl(raw: Vec<RawFairness>) -> Result<Vec<FairnessConstraint>, &'static str> {
    raw.into_iter()
        .map(|item| match item {
            RawFairness::Justice(e) => Ok(FairnessConstraint::Justice(e.into_ctl_fairness_ltl()?)),
            RawFairness::Compassion { trigger, response } => Ok(FairnessConstraint::Compassion {
                trigger: trigger.into_ctl_fairness_ltl()?,
                response: response.into_ctl_fairness_ltl()?,
            }),
        })
        .collect()
}

fn lower_fairness_ltl(raw: Vec<RawFairness>) -> Result<Vec<FairnessConstraint>, &'static str> {
    raw.into_iter()
        .map(|item| match item {
            RawFairness::Justice(e) => Ok(FairnessConstraint::Justice(e.into_ltl()?)),
            RawFairness::Compassion { trigger, response } => Ok(FairnessConstraint::Compassion {
                trigger: trigger.into_ltl()?,
                response: response.into_ltl()?,
            }),
        })
        .collect()
}

fn validate_and_lower_spec(input: &str, parsed: ParsedSpec) -> Result<SpecFormula, DslParseError> {
    let ParsedSpec {
        prefix,
        fairness,
        body,
    } = parsed;

    match prefix {
        Some((SpecKindTag::Inv, name)) => {
            if !fairness.is_empty() {
                return Err(DslParseError::at(
                    input,
                    0,
                    "fairness constraints FAIR(...) are not supported on INV: specifications; use CTL: or LTL:",
                ));
            }
            let pred = body
                .into_ctl()
                .map_err(|msg| DslParseError::at(input, 0, msg))?;
            Ok(SpecFormula::Invariant {
                name: name.unwrap_or_default(),
                pred,
            })
        }
        Some((SpecKindTag::Ctl, name)) => {
            let fairness = lower_fairness_ctl(fairness)
                .map_err(|msg| DslParseError::at(input, 0, msg))?;
            let formula = body
                .into_ctl()
                .map_err(|msg| DslParseError::at(input, 0, msg))?;
            Ok(SpecFormula::Ctl {
                name: name.unwrap_or_default(),
                fairness,
                formula,
            })
        }
        Some((SpecKindTag::Ltl, name)) => {
            let fairness = lower_fairness_ltl(fairness)
                .map_err(|msg| DslParseError::at(input, 0, msg))?;
            let formula = body
                .into_ltl()
                .map_err(|msg| DslParseError::at(input, 0, msg))?;
            Ok(SpecFormula::Ltl {
                name: name.unwrap_or_default(),
                fairness,
                formula,
            })
        }
        None => {
            if body.contains_ctl() && !body.contains_ltl() {
                let fairness = lower_fairness_ctl(fairness)
                    .map_err(|msg| DslParseError::at(input, 0, msg))?;
                let formula = body
                    .into_ctl()
                    .map_err(|msg| DslParseError::at(input, 0, msg))?;
                Ok(SpecFormula::Ctl {
                    name: String::new(),
                    fairness,
                    formula,
                })
            } else if body.contains_ltl() || !fairness.is_empty() {
                let fairness = lower_fairness_ltl(fairness)
                    .map_err(|msg| DslParseError::at(input, 0, msg))?;
                let formula = body
                    .into_ltl()
                    .map_err(|msg| DslParseError::at(input, 0, msg))?;
                Ok(SpecFormula::Ltl {
                    name: String::new(),
                    fairness,
                    formula,
                })
            } else {
                let pred = body
                    .into_ctl()
                    .map_err(|msg| DslParseError::at(input, 0, msg))?;
                Ok(SpecFormula::Invariant {
                    name: String::new(),
                    pred,
                })
            }
        }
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
    delimited('"', take_while(0.., |c: char| c != '"'), '"')
        .map(ToString::to_string)
        .parse_next(input)
}

fn name_or_quoted<'i>(input: &mut &'i str) -> winnow::Result<String> {
    ws(alt((quoted_str, ident))).parse_next(input)
}

/// Parses an entity reference as either a quoted name (`Name`), an all-digit numeric `u32`
/// (`Id`), or an unquoted identifier including digit-prefixed names like `0_start` (`Name`).
fn id_or_name<'i>(input: &mut &'i str) -> winnow::Result<Result<u32, String>> {
    ws(alt((
        quoted_str.map(Err),
        ident.map(|s| {
            if s.bytes().all(|b| b.is_ascii_digit())
                && let Ok(id) = s.parse::<u32>()
            {
                Ok(id)
            } else {
                Err(s)
            }
        }),
    )))
    .parse_next(input)
}

fn unit_ref<'i>(input: &mut &'i str) -> winnow::Result<UnitRef> {
    id_or_name
        .map(|r| match r {
            Ok(id) => UnitRef::Id(id),
            Err(name) => UnitRef::Name(name),
        })
        .parse_next(input)
}

fn res_ref<'i>(input: &mut &'i str) -> winnow::Result<ResRef> {
    id_or_name
        .map(|r| match r {
            Ok(id) => ResRef::Id(id),
            Err(name) => ResRef::Name(name),
        })
        .parse_next(input)
}

fn place_ref<'i>(input: &mut &'i str) -> winnow::Result<PlaceRef> {
    id_or_name
        .map(|r| match r {
            Ok(id) => PlaceRef::Id(id),
            Err(name) => PlaceRef::Name(name),
        })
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

fn fairness_item<'i>(input: &mut &'i str) -> winnow::Result<RawFairness> {
    // Explicit `C(trigger, response)` and `J(expr)` require their leading keyword so bare
    // parenthesized items such as `FAIR((a || b) -> c)` fall through cleanly to `expr_iff`.
    ws(alt((
        delimited(
            (keyword("C"), ws("(")),
            (expr_iff, ws(","), expr_iff),
            ws(")"),
        )
        .map(|(trigger, _, response)| RawFairness::Compassion { trigger, response }),
        delimited((keyword("J"), ws("(")), expr_iff, ws(")")).map(RawFairness::Justice),
        expr_iff.map(RawFairness::Justice),
    )))
    .parse_next(input)
}

fn fairness_clause<'i>(input: &mut &'i str) -> winnow::Result<Vec<RawFairness>> {
    let items: Vec<RawFairness> = delimited(
        (keyword("FAIR"), ws("(")),
        separated(1.., fairness_item, ws(",")),
        ws(")"),
    )
    .parse_next(input)?;
    ws("=>").parse_next(input)?;
    Ok(items)
}

fn spec_parser<'i>(input: &mut &'i str) -> winnow::Result<ParsedSpec> {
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

    Ok(ParsedSpec {
        prefix,
        fairness,
        body,
    })
}

fn expr_iff<'i>(input: &mut &'i str) -> winnow::Result<ExprNode> {
    expr_iff_mode(true).parse_next(input)
}

fn expr_iff_mode<'i>(
    allow_ltl_u: bool,
) -> impl Parser<&'i str, ExprNode, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let mut lhs = expr_implies_mode(allow_ltl_u).parse_next(input)?;
        while opt(ws("<->")).parse_next(input)?.is_some() {
            let rhs = expr_implies_mode(allow_ltl_u).parse_next(input)?;
            lhs = ExprNode::Iff(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
}

fn expr_implies_mode<'i>(
    allow_ltl_u: bool,
) -> impl Parser<&'i str, ExprNode, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let lhs = expr_or_mode(allow_ltl_u).parse_next(input)?;
        if opt(ws("->")).parse_next(input)?.is_some() {
            let rhs = expr_implies_mode(allow_ltl_u).parse_next(input)?;
            Ok(ExprNode::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }
}

fn expr_or_mode<'i>(
    allow_ltl_u: bool,
) -> impl Parser<&'i str, ExprNode, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let mut lhs = expr_and_mode(allow_ltl_u).parse_next(input)?;
        while opt(ws(alt(("||", "\\/")))).parse_next(input)?.is_some() {
            let rhs = expr_and_mode(allow_ltl_u).parse_next(input)?;
            lhs = ExprNode::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
}

fn expr_and_mode<'i>(
    allow_ltl_u: bool,
) -> impl Parser<&'i str, ExprNode, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let mut lhs = expr_bin_temporal_mode(allow_ltl_u).parse_next(input)?;
        while opt(ws(alt(("&&", "/\\")))).parse_next(input)?.is_some() {
            let rhs = expr_bin_temporal_mode(allow_ltl_u).parse_next(input)?;
            lhs = ExprNode::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
}

fn expr_bin_temporal_mode<'i>(
    allow_ltl_u: bool,
) -> impl Parser<&'i str, ExprNode, winnow::error::ContextError> {
    move |input: &mut &'i str| {
        let mut lhs = expr_unary.parse_next(input)?;
        loop {
            let op = if allow_ltl_u {
                opt(alt((
                    keyword("U").value(TemporalBinaryOp::U),
                    keyword("R").value(TemporalBinaryOp::R),
                    keyword("W").value(TemporalBinaryOp::W),
                    keyword("S").value(TemporalBinaryOp::S),
                )))
                .parse_next(input)?
            } else {
                // Inside the left-hand side of CTL `E[lhs U rhs]` / `A[lhs U rhs]`,
                // stop before `U` so the enclosing bracket parser consumes `U rhs`.
                opt(alt((
                    keyword("R").value(TemporalBinaryOp::R),
                    keyword("W").value(TemporalBinaryOp::W),
                    keyword("S").value(TemporalBinaryOp::S),
                )))
                .parse_next(input)?
            };
            let Some(op) = op else {
                break;
            };
            let rhs = expr_unary.parse_next(input)?;
            lhs = ExprNode::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }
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
    // CTL binary `E[lhs U rhs]` and `A[lhs U rhs]`.
    // Parse `lhs` with `allow_ltl_u = false` so infix LTL `U` does not steal the `U rhs` arm.
    if opt((keyword("E"), ws("["))).parse_next(input)?.is_some() {
        let lhs = expr_iff_mode(false).parse_next(input)?;
        let _ = keyword("U").parse_next(input)?;
        let rhs = expr_iff.parse_next(input)?;
        let _ = ws("]").parse_next(input)?;
        return Ok(ExprNode::Binary {
            op: TemporalBinaryOp::EU,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        });
    }
    if opt((keyword("A"), ws("["))).parse_next(input)?.is_some() {
        let lhs = expr_iff_mode(false).parse_next(input)?;
        let _ = keyword("U").parse_next(input)?;
        let rhs = expr_iff.parse_next(input)?;
        let _ = ws("]").parse_next(input)?;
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

    #[test]
    fn parses_ctl_eu_au_digit_prefixed_idents_and_parenthesized_fairness() {
        let eu = parse_spec("CTL: E[!deadlocked U all_finished]").unwrap();
        assert!(matches!(
            eu,
            SpecFormula::Ctl {
                formula: CtlFormula::EU(_, _),
                ..
            }
        ));

        let au = parse_spec("CTL: A[unit_active(0) && !deadlocked U all_finished || unit_finished(0)]").unwrap();
        assert!(matches!(
            au,
            SpecFormula::Ctl {
                formula: CtlFormula::AU(_, _),
                ..
            }
        ));

        let nested = parse_spec("CTL: E[E[true U unit_finished(0)] U all_finished]").unwrap();
        assert!(matches!(
            nested,
            SpecFormula::Ctl {
                formula: CtlFormula::EU(_, _),
                ..
            }
        ));

        // Digit-prefixed unquoted identifiers must parse as Name, not numeric Id + trailing garbage.
        let card = parse_spec("INV: M[0_start] == 1 && place(1_wait) == 0").unwrap();
        match card {
            SpecFormula::Invariant {
                pred: CtlFormula::And(lhs, rhs),
                ..
            } => {
                assert!(matches!(
                    *lhs,
                    CtlFormula::Atom(AtomPred::PlaceCard {
                        place: PlaceRef::Name(ref s),
                        op: CmpOp::Eq,
                        value: 1
                    }) if s == "0_start"
                ));
                assert!(matches!(
                    *rhs,
                    CtlFormula::Atom(AtomPred::PlaceCard {
                        place: PlaceRef::Name(ref s),
                        op: CmpOp::Eq,
                        value: 0
                    }) if s == "1_wait"
                ));
            }
            other => panic!("unexpected parsed AST: {other:?}"),
        }

        let digit_unit_res = parse_spec("INV: holds(0_worker, 2_mtx)").unwrap();
        assert!(matches!(
            digit_unit_res,
            SpecFormula::Invariant {
                pred: CtlFormula::Atom(AtomPred::Holds {
                    unit: UnitRef::Name(ref u),
                    res: ResRef::Name(ref r),
                }),
                ..
            } if u == "0_worker" && r == "2_mtx"
        ));

        // Bare parenthesized fairness item `FAIR((a || b) -> c)`.
        let bare_fair = parse_spec(
            "FAIR((enabled(any) || deadlocked) -> fired(any)) => LTL: G(!deadlocked)",
        )
        .unwrap();
        match bare_fair {
            SpecFormula::Ltl { fairness, .. } => {
                assert_eq!(fairness.len(), 1);
                assert!(matches!(
                    &fairness[0],
                    FairnessConstraint::Justice(LtlFormula::Implies(_, _))
                ));
            }
            other => panic!("unexpected: {other:?}"),
        }
    }

    #[test]
    fn rejects_invalid_fairness_on_inv_and_ctl() {
        let err_inv = parse_spec("FAIR(J(!deadlocked)) => INV: !deadlocked").unwrap_err();
        assert!(
            err_inv.message.contains("INV"),
            "expected clear INV fairness error, got: {}",
            err_inv.message
        );

        let err_ctl_edge = parse_spec("FAIR(J(fired(any))) => CTL: AG(!deadlocked)").unwrap_err();
        assert!(
            err_ctl_edge.message.contains("fired"),
            "expected clear CTL edge-fairness error, got: {}",
            err_ctl_edge.message
        );

        let err_ctl_stepped =
            parse_spec("FAIR(C(enabled(any), stepped(any))) => CTL: AF(all_finished)").unwrap_err();
        assert!(
            err_ctl_stepped.message.contains("stepped"),
            "expected clear CTL stepped-fairness error, got: {}",
            err_ctl_stepped.message
        );

        let err_ctl_temporal =
            parse_spec("FAIR(J(F(all_finished))) => CTL: AF(all_finished)").unwrap_err();
        assert!(
            err_ctl_temporal.message.contains("temporal"),
            "expected clear CTL temporal-fairness error, got: {}",
            err_ctl_temporal.message
        );

        let err_ctl_branching =
            parse_spec("FAIR(J(AG(!deadlocked))) => CTL: AF(all_finished)").unwrap_err();
        assert!(
            err_ctl_branching.message.contains("temporal"),
            "expected clear CTL branching-fairness error, got: {}",
            err_ctl_branching.message
        );

        // State-only propositional fairness on CTL remains accepted.
        assert!(
            parse_spec("FAIR((enabled(unit=0) || !deadlocked) -> all_finished) => CTL: AF(all_finished)")
                .is_ok()
        );
    }
}
