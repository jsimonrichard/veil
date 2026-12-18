module

public meta import Lean
public meta import Veil.Frontend.DSL.Module.Representation
public meta import Veil.Backend.SMT.Result

public meta section

/-!
# Verification Condition Metadata

This module defines metadata types for verification conditions. There are two
distinct kinds of VCs:

1. **Induction VCs** - Check that propositions are inductive (invariant preservation)
2. **Trace VCs** - Check symbolic trace containment (sat/unsat queries)

These are represented as a sum type `VCMetadata` to allow a single VCManager
to handle both.
-/

open Lean

namespace Veil

/-- The proof style used for a VC. -/
inductive VCStyle where
  /-- Weakest precondition style: uses VeilM semantics. -/
  | wp
  /-- Transition style: uses Transition semantics. -/
  | tr
deriving Inhabited, BEq, Hashable

instance : ToString VCStyle where
  toString style :=
    match style with
    | .wp => "wp"
    | .tr => "tr"

instance : ToJson VCStyle where
  toJson style :=
    match style with
    | .wp => "wp"
    | .tr => "tr"

instance : FromJson VCStyle where
  fromJson? json := do
    let s ← fromJson? json
    match s with
    | "wp" => pure .wp
    | "tr" => pure .tr
    | _ => .error s!"Invalid VCStyle: {s}"

/-! ## Induction VC Metadata -/

/-- VC kinds for inductive verification only. -/
inductive InductionVCKind where
  /-- Primary VCs are those that are _needed_ to derive other VCs. We
  try to prove these by SMT, if possible. -/
  | primary
  /-- Derived VCs typically do not require proof by SMT — they rely on
  applications of primary VCs (and potentially other derived VCs). -/
  | derived
  /-- Alternative VCs are associated with a primary VC and only run
  when all dischargers of the primary VC fail. -/
  | alternative
deriving Inhabited, BEq, Hashable

instance : ToString InductionVCKind where
  toString kind :=
    match kind with
    | .primary => "primary"
    | .derived => "derived"
    | .alternative => "alternative"

instance : ToJson InductionVCKind where
  toJson kind :=
    match kind with
    | .primary => "primary"
    | .derived => "derived"
    | .alternative => "alternative"

instance : FromJson InductionVCKind where
  fromJson? json := do
    let s ← fromJson? json
    match s with
    | "primary" => pure .primary
    | "derived" => pure .derived
    | "alternative" => pure .alternative
    | _ => .error s!"Invalid InductionVCKind: {s}"

/-- Metadata for inductive verification conditions (invariant preservation). -/
structure InductionVCMetadata where
  /-- The kind of this VC (primary, derived, alternative). -/
  kind : InductionVCKind
  /-- The proof style used for this VC (WP or TR). -/
  style : VCStyle
  /-- The action that this VC is about. -/
  action : Name
  /-- The property that this VC is about. -/
  property : Name
  /-- Module parameters for the VC statement. -/
  baseParams : Array Parameter
  /-- Extra parameters for the VC statement. -/
  extraParams : Array Parameter
  /-- The declarations that this VC's _statement_ depends on. The proof
  might need additional dependencies. -/
  stmtDerivedFrom : Std.HashSet Name
  /-- What the VC is supposed to check. Used to disambiguate between multiple VCs with the same name. -/
  assertion : Option Term := none
deriving Inhabited

instance : BEq InductionVCMetadata where
  beq a b :=
    a.kind == b.kind &&
    a.style == b.style &&
    a.action == b.action &&
    a.property == b.property &&
    a.baseParams == b.baseParams &&
    a.extraParams == b.extraParams &&
    a.stmtDerivedFrom.toArray == b.stmtDerivedFrom.toArray &&
    a.assertion == b.assertion

instance : ToString InductionVCMetadata where
  toString m := s!"({m.kind}: {m.action}.{m.property})"

instance : ToJson InductionVCMetadata where
  toJson m :=
    Json.mkObj [
      ("kind", toJson m.kind),
      ("style", toJson m.style),
      ("action", toJson m.action),
      ("property", toJson m.property),
    ]

instance : FromJson InductionVCMetadata where
  fromJson? json := do
    let kind ← json.getObjValAs? InductionVCKind "kind"
    let style ← json.getObjValAs? VCStyle "style"
    let action ← json.getObjValAs? Name "action"
    let property ← json.getObjValAs? Name "property"
    pure {
      kind := kind
      style := style
      action := action
      property := property
      baseParams := #[]
      extraParams := #[]
      stmtDerivedFrom := ∅
    }

/-! ## Unified VC Metadata -/

/-- Unified VC metadata type for VCManager.

Today every VC is an induction VC (invariant preservation checking). Trace queries are not VCs:
they are solved by the trace commands themselves. -/
inductive VCMetadata where
  /-- Induction VC for invariant preservation checking. -/
  | induction : InductionVCMetadata → VCMetadata
deriving Inhabited, BEq

instance : ToString VCMetadata where
  toString
  | .induction m => toString m

instance : ToJson VCMetadata where
  toJson
  | .induction m => Json.mkObj [("type", "induction"), ("data", toJson m)]

instance : FromJson VCMetadata where
  fromJson? json := do
    let type ← json.getObjValAs? String "type"
    let data ← json.getObjVal? "data"
    match type with
    | "induction" => return .induction (← FromJson.fromJson? data)
    | _ => .error s!"Unknown VCMetadata type: {type}"

/-! ## Helper Accessors -/

/-- Get the action name for display purposes. -/
def VCMetadata.actionName? : VCMetadata → Option Name
  | .induction m => some m.action

/-- Get the property name for display purposes. -/
def VCMetadata.propertyName? : VCMetadata → Option Name
  | .induction m => some m.property

/-- Get a display name for the VC. -/
def VCMetadata.displayName : VCMetadata → String
  | .induction m => s!"{m.action}.{m.property}"

/-- Get the kind string for display purposes. -/
def VCMetadata.kindString : VCMetadata → String
  | .induction m => toString m.kind

/-- Check if this is an induction VC. -/
def VCMetadata.isInduction : VCMetadata → Bool
  | .induction _ => true

end Veil
