import Kata.Model

/-! # The invariants, proved -/

namespace Kata
namespace System
variable {S : System}

/-! ## Down only ⇒ acyclic -/

/-- The rank of value `i`'s layer (0 if absent). -/
def rankOf (S : System) (i : Nat) : Nat := ((S.get i).map (·.layer.rank)).getD 0

/-- Under down only, every edge goes strictly down in rank. -/
theorem edge_descends (h : S.DownOnly) {i j : Nat} (e : S.Edge i j) :
    S.rankOf j < S.rankOf i := by
  obtain ⟨v, fn, f, ins, hv, hev, hj⟩ := e
  obtain ⟨w, hw, hlt⟩ := h i v fn f ins hv hev j hj
  simp only [rankOf, hv, hw, Option.map_some, Option.getD_some]
  exact hlt

/-- Under down only, every path goes strictly down in rank. -/
theorem reach_descends (h : S.DownOnly) {i k : Nat} (r : S.Reach i k) :
    S.rankOf k < S.rankOf i := by
  induction r with
  | step e => exact edge_descends h e
  | trans e _ ih => exact Nat.lt_trans ih (edge_descends h e)

/-- **down_only_acyclic.** No value depends on itself, by any path. -/
theorem down_only_acyclic (h : S.DownOnly) (i : Nat) : ¬ S.Reach i i :=
  fun r => Nat.lt_irrefl _ (reach_descends h r)

/-! ## Trace it -/

/-- **trace.** In a well-formed system every value is traced, in at most
    `rank + 1` derivation steps, to proofs and valid blessings. -/
theorem trace (wf : S.WellFormed) {i : Nat} {v : Value} (hv : S.get i = some v) :
    S.Traced (v.layer.rank + 1) i := by
  suffices key : ∀ n i v, S.get i = some v → v.layer.rank < n → S.Traced n i from
    key _ i v hv (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i v _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro i v hv hlt
    match hev : v.evidence with
    | .proven _ _ _  => exact .proven hv hev
    | .blessed p s   => exact .blessed hv hev (wf.pinned i v p s hv hev)
    | .imported src  => exact absurd hev (wf.noImports i v src hv)
    | .derived fn f ins =>
      refine .derived hv hev ?_
      intro j hj
      obtain ⟨w, hw, hwlt⟩ := wf.downOnly i v fn f ins hv hev j hj
      exact ih j w hw (Nat.lt_of_lt_of_le hwlt (Nat.le_of_lt_succ hlt))

/-- An imported value is never traced. -/
theorem imported_not_traced {n i : Nat} {v : Value} {src : String}
    (hv : S.get i = some v) (hev : v.evidence = .imported src) : ¬ S.Traced n i := by
  intro t
  cases t with
  | proven hv' hev' => rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'
  | blessed hv' hev' _ => rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'
  | derived hv' hev' _ => rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'

/-- **taint.** A value derived from an imported input is not traced: one picked value
    fails trace for everything built on it. -/
theorem taint {n i j : Nat} {v w : Value} {fn : String} {f : List Nat → Nat}
    {ins : List Nat} {src : String}
    (hv : S.get i = some v) (hev : v.evidence = .derived fn f ins) (hj : j ∈ ins)
    (hw : S.get j = some w) (hwev : w.evidence = .imported src) : ¬ S.Traced n i := by
  intro t
  cases t with
  | proven hv' hev' => rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'
  | blessed hv' hev' _ => rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'
  | derived hv' hev' hall =>
    rw [hv] at hv'; cases hv'; rw [hev] at hev'; cases hev'
    exact imported_not_traced hw hwev (hall j hj)

/-! ## Pinning: change unblesses -/

/-- **unbless_on_change.** If the content's hash is no longer the pinned hash, the
    blessing does not validate. -/
theorem unbless_on_change {v : Value} {p : Pin} {s : Sig} {c : Nat}
    (hc : S.scheme.hashOf c ≠ p.hash) : ¬ S.BlessOk { v with content := c } p s :=
  fun ⟨hp, _⟩ => hc hp.symm

/-- **repin_needs_new_sig.** Moving the pin to a new hash does not carry the old
    signature: a signature made over `h` verifies no other hash. -/
theorem repin_needs_new_sig {s : Sig} {h h' : Hash} (hne : h ≠ h') (hs : s.over = h) :
    S.scheme.verify s h' = false := by
  cases hv : S.scheme.verify s h' with
  | false => rfl
  | true => exact absurd (hs ▸ S.scheme.binding s h' hv) hne

/-- With an injective hash, any change of content at all unblesses. -/
theorem unbless_any_change {v : Value} {p : Pin} {s : Sig} {c : Nat}
    (inj : ∀ a b, S.scheme.hashOf a = S.scheme.hashOf b → a = b)
    (ok : S.BlessOk v p s) (hc : c ≠ v.content) : ¬ S.BlessOk { v with content := c } p s :=
  unbless_on_change fun h => hc (inj _ _ (h.trans ok.1))

/-! ## Fix low -/

/-- **one_owner.** Under unique names, a name has exactly one owning layer, so a flag on
    it has exactly one place to be fixed. -/
theorem one_owner (hu : S.UniqueNames) {n : String} {L₁ L₂ : Layer}
    (h₁ : S.Owns n L₁) (h₂ : S.Owns n L₂) : L₁ = L₂ := by
  obtain ⟨i, v, hv, hn, hl⟩ := h₁
  obtain ⟨j, w, hw, hn', hl'⟩ := h₂
  have hij : i = j := hu i j v w hv hw (hn.trans hn'.symm)
  subst hij
  rw [hv] at hw; cases hw
  exact hl.symm.trans hl'

/-- **override_breaks_fix_low.** Re-declaring a name at another layer (a CSS override, a
    brand-level hex) breaks unique ownership. -/
theorem override_breaks_fix_low {i j : Nat} {v w : Value}
    (hv : S.get i = some v) (hw : S.get j = some w) (hn : v.name = w.name)
    (hl : v.layer ≠ w.layer) : ¬ S.UniqueNames := by
  intro hu
  have := hu i j v w hv hw hn
  subst this
  rw [hv] at hw; cases hw
  exact hl rfl

/-! ## No imports -/

/-- **no_imports.** In a well-formed system every value's evidence is a proof, a valid
    blessing, or a derivation. -/
theorem no_imports (wf : S.WellFormed) {i : Nat} {v : Value} (hv : S.get i = some v) :
    (∃ c pf about, v.evidence = .proven c pf about) ∨
    (∃ p s, v.evidence = .blessed p s ∧ S.BlessOk v p s) ∨
    (∃ fn f ins, v.evidence = .derived fn f ins) := by
  match hev : v.evidence with
  | .proven c pf a    => exact .inl ⟨c, pf, a, rfl⟩
  | .blessed p s      => exact .inr (.inl ⟨p, s, rfl, wf.pinned i v p s hv hev⟩)
  | .derived fn f ins => exact .inr (.inr ⟨fn, f, ins, rfl⟩)
  | .imported src     => exact absurd hev (wf.noImports i v src hv)

/-! ## Proofs sit at the layer they constrain -/

/-- **proof_at_its_layer.** Under `ProofsAtLayer`, a proof that constrains value `j` sits on
    `j`'s layer, so every proof about a value lives with the value's owner. -/
theorem proof_at_its_layer (h : S.ProofsAtLayer) {i j : Nat} {v w : Value} {claim : Prop}
    {pf : claim} {about : List Nat}
    (hv : S.get i = some v) (hev : v.evidence = .proven claim pf about) (hj : j ∈ about)
    (hw : S.get j = some w) : v.layer = w.layer := by
  obtain ⟨w', hw', hl⟩ := h i v claim pf about hv hev j hj
  rw [hw] at hw'; cases hw'
  exact hl.symm

/-! ## The generator is untrusted -/

/-- **untrusted_generator.** If the re-check passes on a bounded system, every derived value
    computes from its inputs, whatever produced the contents. -/
theorem untrusted_generator {n : Nat} (hb : S.Bounded n) (hc : S.genCheck n = true) :
    S.Computes := by
  intro i v fn f ins hv hev
  have hi : i < n := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hb i hle] at hv; cases hv
  have hci : S.checkDerived i = true :=
    List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  unfold checkDerived at hci
  rw [hv] at hci
  simp only [hev] at hci
  cases hm : ins.mapM S.get with
  | none => rw [hm] at hci; cases hci
  | some ws =>
    rw [hm] at hci
    exact ⟨ws, rfl, beq_iff_eq.mp hci⟩

end System
end Kata
