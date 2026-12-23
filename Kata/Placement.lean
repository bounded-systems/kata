import Kata.Invariants

/-! # Placements: where a value is used, as W3C Web Annotations

A placement says "value `i` is used here". It is a W3C Web Annotation
(https://www.w3.org/TR/annotation-model/):

* the **body** is the value placed, by id. `none` is a placement with no provenance: a
  value seen in the output that names no value in the system;
* the **target** is a `SpecificResource`: a `source` (the page or file) and one or more
  **selectors** saying where in it.

Only the parts of the model the invariants need are kept. -/

namespace Kata

/-- Web Annotation selectors (a subset of §4.2). -/
inductive Selector where
  | css          (value : String)                          -- CssSelector
  | xpath        (value : String)                          -- XPathSelector
  | fragment     (value : String)                          -- FragmentSelector
  | textQuote    (exact pre suf : String)                  -- TextQuoteSelector
  | textPosition (start stop : Nat)                        -- TextPositionSelector
  deriving DecidableEq, Repr

/-- A `SpecificResource` target: a source and its selectors. -/
structure Target where
  source    : String
  selector  : List Selector
  deriving DecidableEq, Repr

/-- A Web Annotation, reduced to its body (a value id, or none) and its target. -/
structure Annotation where
  id         : String
  body       : Option Nat
  target     : Target
  motivation : String := "identifying"
  deriving DecidableEq, Repr

/-- A placement: an annotation together with at least one selector. -/
structure Placement where
  anno      : Annotation
  selected  : anno.target.selector ≠ []

namespace System
variable {S : System}

/-- Value `i` has a placement among `ps`. -/
def Placed (ps : List Placement) (i : Nat) : Prop := ∃ p ∈ ps, p.anno.body = some i

/-- **Every used value is placed.** `used` is the set of values seen in the output (for
    example, what design-check extracts from a rendered page). -/
def UsedPlaced (used : Nat → Prop) (ps : List Placement) : Prop :=
  ∀ i, used i → Placed ps i

/-- A placement traces when its body names a value that traces. -/
def PlacementTraced (S : System) (n : Nat) (p : Placement) : Prop :=
  ∃ i, p.anno.body = some i ∧ S.Traced n i

/-- **used_has_placement.** Under `UsedPlaced`, a used value has at least one placement,
    and that placement has at least one selector. -/
theorem used_has_placement {used : Nat → Prop} {ps : List Placement}
    (h : UsedPlaced used ps) {i : Nat} (hu : used i) :
    ∃ p ∈ ps, p.anno.body = some i ∧ p.anno.target.selector ≠ [] := by
  obtain ⟨p, hp, hb⟩ := h i hu
  exact ⟨p, hp, hb, p.selected⟩

/-- **no_provenance_fails_trace.** A placement with no body does not trace. -/
theorem no_provenance_fails_trace {n : Nat} {p : Placement} (h : p.anno.body = none) :
    ¬ S.PlacementTraced n p := by
  rintro ⟨i, hb, _⟩
  rw [h] at hb; cases hb

/-- A placement whose body names no value in the system does not trace either. -/
theorem dangling_fails_trace {n i : Nat} {p : Placement}
    (hb : p.anno.body = some i) (hnone : S.get i = none) : ¬ S.PlacementTraced n p := by
  rintro ⟨j, hj, t⟩
  rw [hb] at hj; cases hj
  cases t <;> simp_all

/-- A placement of an imported value does not trace. -/
theorem imported_placement_fails_trace {n i : Nat} {v : Value} {src : String} {p : Placement}
    (hb : p.anno.body = some i) (hv : S.get i = some v) (hev : v.evidence = .imported src) :
    ¬ S.PlacementTraced n p := by
  rintro ⟨j, hj, t⟩
  rw [hb] at hj; cases hj
  exact imported_not_traced hv hev t

/-- **placement_traces.** In a well-formed system, a placement whose body names a value in
    the system traces, within that value's rank + 1 steps. -/
theorem placement_traces (wf : S.WellFormed) {i : Nat} {v : Value} {p : Placement}
    (hb : p.anno.body = some i) (hv : S.get i = some v) :
    S.PlacementTraced (v.layer.rank + 1) p :=
  ⟨i, hb, trace wf hv⟩

end System
end Kata
