import Kata.Placement

/-! # Graphics: assets hold roles, a binding supplies the values

A graphic is split by concern.

* An **asset** holds geometry plus paint **roles** (`ink`, `surface`, ...) and no values.
* A **binding** maps each role to a value id (a token). It is derived, and the values sit
  below it.
* A second binding, used under forced colors, maps each role to a system color.

A role's paint traces when the binding names a value that traces. An unbound role is a
paint with no provenance. -/

namespace Kata

/-- An asset: its paint roles. Geometry is not modelled; it carries no values. -/
structure Asset where
  roles : List String

/-- A binding from paint roles to value ids. `none` = the role is unbound. -/
abbrev Binding := String → Option Nat

/-- System colors allowed under forced colors (CSS Color 4 §6.2, a subset). -/
inductive SystemColor
  | canvas | canvasText | linkText | buttonFace | buttonText | highlight | highlightText
  | grayText
  deriving DecidableEq

/-- A forced-colors binding: every role to a system color. -/
abbrev ForcedBinding := String → Option SystemColor

namespace System
variable {S : System}

/-- Role `r`'s paint traces under binding `b`. -/
def RoleTraced (S : System) (n : Nat) (b : Binding) (r : String) : Prop :=
  ∃ i, b r = some i ∧ S.Traced n i

/-- **role_traces.** In a well-formed system, a role bound to an existing value traces. -/
theorem role_traces (wf : S.WellFormed) {b : Binding} {r : String} {i : Nat} {v : Value}
    (hb : b r = some i) (hv : S.get i = some v) :
    S.RoleTraced (v.layer.rank + 1) b r :=
  ⟨i, hb, trace wf hv⟩

/-- **unbound_role_fails.** A role with no binding has no provenance: it never traces. -/
theorem unbound_role_fails {n : Nat} {b : Binding} {r : String} (h : b r = none) :
    ¬ S.RoleTraced n b r := by
  rintro ⟨i, hi, _⟩
  rw [h] at hi; cases hi

/-- A binding covers an asset when every role is bound to an existing value. -/
def Covers (S : System) (b : Binding) (a : Asset) : Prop :=
  ∀ r ∈ a.roles, ∃ i v, b r = some i ∧ S.get i = some v

/-- **asset_traces.** In a well-formed system, if the binding covers the asset, every
    paint role of the asset traces (within the top layer's bound, 10 steps). -/
theorem asset_traces (wf : S.WellFormed) {b : Binding} {a : Asset} (hc : S.Covers b a) :
    ∀ r ∈ a.roles, ∃ n, n ≤ 10 ∧ S.RoleTraced n b r := by
  intro r hr
  obtain ⟨i, v, hb, hv⟩ := hc r hr
  refine ⟨v.layer.rank + 1, ?_, role_traces wf hb hv⟩
  cases v.layer <;> decide

/-- A forced-colors binding is complete for an asset when every role maps to a system
    color: only system colors are used. -/
def ForcedComplete (fb : ForcedBinding) (a : Asset) : Prop :=
  ∀ r ∈ a.roles, ∃ c, fb r = some c

end System
end Kata
