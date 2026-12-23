import Kata.Graphic

/-! # Examples from the fleet's own design work

Toy encodings: contents are naturals, the hash is the identity, and a signature verifies
iff it is the owner's and names the hash. A real scheme is a passkey signature over sha256.
The real proofs live in synoptic (`Contrast.by_construction`) and in the colors and type proofs;
`band-moat` below is the shape of that theorem on small numbers, not its numbers. -/

namespace Kata.Examples
open Kata

def toyScheme : Scheme where
  hashOf := id
  verify s h := s.signer == "owner" && s.over == h
  binding s h hv := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.2

/-- Blessed by the owner over its own content. -/
def bless (c : Nat) : Evidence := .blessed ⟨c⟩ ⟨"owner", c⟩

def product (xs : List Nat) : Nat := xs.foldl (· * ·) 1

/-- The good system. -/
def good : List Value :=
  [ -- 0. TCP initial window, 10 segments (RFC 6928): a perception/network axiom, blessed.
    ⟨"initcwnd", .perception, 10, bless 10⟩
    -- 1. Segment payload, 1460 bytes on a 1500-byte Ethernet MTU: an axiom, blessed.
  , ⟨"mss", .perception, 1460, bless 1460⟩
    -- 2. First-flight budget: derived, 10 × 1460 = 14600 bytes (the "~14 KB").
  , ⟨"first-flight-bytes", .delivery, 14600, .derived "initcwnd × mss" product [0, 1]⟩
    -- 3. The forest hue, 166°: the owner's choice, blessed.
  , ⟨"forest-hue", .choice, 166, bless 166⟩
    -- 4. Band/moat: any surface in the dark band and text in the light band clear the bar.
  , ⟨"band-moat", .token, 3,
      .proven (∀ s t : Nat, s ≤ 2 → 9 ≤ t → 3 * (s + 1) ≤ t + 1) (by intro s t _ _; omega) [6]⟩
    -- 5. Distinct, metric one: ΔEOK ≥ 0.02 (in hundredths). A perception axiom, blessed.
  , ⟨"jnd", .perception, 2, bless 2⟩
    -- 6. Paper, L = 97.02% (basis points), C = 0: the neutral L that maximizes the least
    --    distinctness margin under both metrics (#F5F5F5). Toy: the rule is a constant
    --    here; the colors repo computes it over the palette.
  , ⟨"paper-L", .token, 9702, .derived "maximin neutral L, both metrics" (fun _ => 9702) [5, 7]⟩
    -- 7. Distinct, metric two: CIEDE2000 ≥ 2 (in hundredths). A perception axiom, blessed.
  , ⟨"jnd-ciede2000", .perception, 200, bless 200⟩ ]

def goodSys : System := ⟨fun i => good[i]?, toyScheme⟩

/-- The picked system: the same paper value, picked by eye, with no derivation. Same
    value, no evidence: it fails trace. -/
def picked : List Value :=
  good.set 6 ⟨"paper-L", .token, 9702, .imported "picked by eye"⟩
    ++ [⟨"card-on-paper", .pinning, 9702, .derived "role alias" (fun xs => xs.headD 0) [6]⟩]

def pickedSys : System := ⟨fun i => picked[i]?, toyScheme⟩

/-! ## The good system is well formed -/

theorem good_downOnly : goodSys.DownOnly := by
  intro i v fn f ins hv hev j hj
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [goodSys, good, bless] at hv <;> subst hv <;> simp at hev
  · obtain ⟨-, -, rfl⟩ := hev
    simp at hj
    rcases hj with rfl | rfl <;> exact ⟨_, rfl, by decide⟩
  · obtain ⟨-, -, rfl⟩ := hev
    simp at hj
    rcases hj with rfl | rfl <;> exact ⟨_, rfl, by decide⟩

theorem good_wf : goodSys.WellFormed where
  downOnly := good_downOnly
  noImports := by
    intro i v src hv
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [goodSys, good, bless] at hv <;> subst hv <;> simp
  pinned := by
    intro i v p s hv hev
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [goodSys, good, bless] at hv <;> subst hv <;> simp at hev <;>
      obtain ⟨rfl, rfl⟩ := hev <;> exact ⟨rfl, rfl⟩
  computes := by
    intro i v fn f ins hv hev
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [goodSys, good, bless] at hv <;> subst hv <;> simp at hev
    · obtain ⟨-, rfl, rfl⟩ := hev; exact ⟨_, rfl, rfl⟩
    · obtain ⟨-, rfl, rfl⟩ := hev; exact ⟨_, rfl, rfl⟩
  proofsAtLayer := by
    intro i v claim pf about hv hev
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [goodSys, good, bless] at hv <;> subst hv <;> simp at hev
    obtain ⟨-, -, rfl⟩ := hev
    intro j hj; simp at hj; subst hj; exact ⟨_, rfl, rfl⟩
  unique := by
    intro i j v w hv hw hn
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
      simp [goodSys, good, bless] at hv hw <;> subst hv hw <;> simp at hn ⊢

/-- The re-check passes on the good system (`gen --check`). -/
theorem good_genCheck : goodSys.genCheck 8 = true := by decide

/-- A generator that proposes 14,000 bytes for the first flight fails the re-check. -/
example : (⟨fun i => (good.set 2 ⟨"first-flight-bytes", .delivery, 14000,
    .derived "initcwnd × mss" product [0, 1]⟩)[i]?, toyScheme⟩ : System).genCheck 8 = false := by
  decide

/-- The ~14 KB first flight traces to its two blessed axioms in at most 6 steps. -/
example : goodSys.Traced 6 2 := System.trace good_wf (v := good[2]) rfl

/-- The fixed paper traces. -/
example : goodSys.Traced 3 6 := System.trace good_wf (v := good[6]) rfl

/-- The picked paper fails trace, and so does everything built on it. -/
example (n : Nat) : ¬ pickedSys.Traced n 6 :=
  System.imported_not_traced (v := picked[6]) rfl rfl

example (n : Nat) : ¬ pickedSys.Traced n 8 :=
  System.taint (v := picked[8]) (w := picked[6]) rfl rfl (List.mem_singleton_self 6) rfl rfl

/-- Moving the forest hue from 166° to 167° unblesses it: the pin still says 166. -/
example : ¬ goodSys.BlessOk { good[3] with content := 167 } ⟨166⟩ ⟨"owner", 166⟩ :=
  System.unbless_on_change (by decide)

/-- And the owner's 166° signature does not verify a 167° pin. -/
example : toyScheme.verify ⟨"owner", 166⟩ 167 = false := by decide

/-- An override: brand re-declaring `paper-L` as its own value breaks fix low. -/
example : ¬ (⟨fun i => (good ++ [⟨"paper-L", .pinning, 9702, bless 9702⟩])[i]?, toyScheme⟩
    : System).UniqueNames :=
  System.override_breaks_fix_low (i := 6) (j := 8) rfl rfl rfl (by decide)

end Kata.Examples

/-! ## Placements -/

namespace Kata.Examples
open Kata

/-- Paper used as the page background, placed with a CSS selector. -/
def paperOnPage : Placement :=
  ⟨⟨"anno:paper-body-bg", some 6, ⟨"https://example.org/", [.css "body"]⟩, "identifying"⟩,
   by simp⟩

/-- A colour seen on the page that names no value: no provenance. -/
def strayGrey : Placement :=
  ⟨⟨"anno:stray-grey", none, ⟨"https://example.org/", [.css ".card"]⟩, "identifying"⟩,
   by simp⟩

example : goodSys.PlacementTraced 3 paperOnPage :=
  System.placement_traces good_wf (v := good[6]) rfl rfl

example (n : Nat) : ¬ goodSys.PlacementTraced n strayGrey :=
  System.no_provenance_fails_trace rfl

/-! SVG paint is a value like any other: a `fill` or `stroke` is placed by a selector
into the graphic, and the same theorems apply. -/

/-- An SVG `fill` that names the paper token. -/
def svgFillToken : Placement :=
  ⟨⟨"anno:svg-rect-fill", some 6, ⟨"https://example.org/mark.svg", [.css "svg > rect"]⟩,
    "identifying"⟩, by simp⟩

/-- The same `fill` written as a literal that names no value. -/
def svgFillLiteral : Placement :=
  ⟨⟨"anno:svg-rect-fill-literal", none, ⟨"https://example.org/mark.svg", [.css "svg > rect"]⟩,
    "identifying"⟩, by simp⟩

example : goodSys.PlacementTraced 3 svgFillToken :=
  System.placement_traces good_wf (v := good[6]) rfl rfl

example (n : Nat) : ¬ goodSys.PlacementTraced n svgFillLiteral :=
  System.no_provenance_fails_trace rfl

/-- In the picked system the fill's value was picked by eye: it fails trace too. -/
example (n : Nat) : ¬ pickedSys.PlacementTraced n svgFillToken :=
  System.imported_placement_fails_trace (v := picked[6]) rfl rfl rfl

/-- A mark: geometry plus one paint role, no values. -/
def mark : Asset := ⟨["surface"]⟩

/-- The mark's binding: `surface` to the paper token. -/
def markBinding : Binding := fun r => if r = "surface" then some 6 else none

example : goodSys.Covers markBinding mark := by
  intro r hr; simp [mark] at hr; subst hr; exact ⟨6, good[6], rfl, rfl⟩

example : ∀ r ∈ mark.roles, ∃ n, n ≤ 10 ∧ goodSys.RoleTraced n markBinding r :=
  System.asset_traces good_wf (by intro r hr; simp [mark] at hr; subst hr; exact ⟨6, good[6], rfl, rfl⟩)

/-- An `accent` role the binding leaves unbound: no provenance. -/
example (n : Nat) : ¬ goodSys.RoleTraced n markBinding "accent" :=
  System.unbound_role_fails rfl

/-- Used = paper only; it is placed. -/
example : System.UsedPlaced (· = 6) [paperOnPage, strayGrey] := by
  intro i hi; subst hi; exact ⟨paperOnPage, by simp, rfl⟩

end Kata.Examples
