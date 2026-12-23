/-! # Nested derivation: the model

A design system is a set of values. Each value lives on one layer and carries one piece
of evidence. The four rules are invariants over that set:

* **down only** — a derived value reads only values on strictly lower layers;
* **trace it** — every value reaches proofs or blessings in finitely many steps;
* **fix low** — every value has exactly one owning layer;
* **no imports** — nothing enters without evidence.

Plus **pinning**: a blessing is a signature over a content hash, and a change to the
content unblesses the value.

Core Lean 4 only; no Mathlib. Every theorem is in `Kata/Invariants.lean`. -/

namespace Kata

/-! ## Layers -/

/-- The layers, bottom to top. The order is `rank`. -/
inductive Layer where
  | perception  -- axioms: JND, gamut, contrast, frame budget, network limits
  | choice      -- the owner's few choices: hues, scale ratios
  | token       -- derived tokens: colors, type, size, state
  | structure   -- baobab: layout and states, role names only, no values
  | pinning     -- brand: roles → tokens, fonts, the mark
  | delivery    -- how the bytes arrive over HTTP
  | render      -- how the browser draws them
  | access      -- lone: accessibility contracts per role
  | copy        -- prose, entities, labels
  | check       -- design-check: the linter on top
  deriving DecidableEq, Repr

def Layer.rank : Layer → Nat
  | .perception => 0 | .choice => 1 | .token => 2 | .structure => 3 | .pinning => 4
  | .delivery => 5 | .render => 6 | .access => 7 | .copy => 8 | .check => 9

/-- `a < b` iff `a` is strictly below `b`. -/
instance : LT Layer := ⟨fun a b => a.rank < b.rank⟩

instance (a b : Layer) : Decidable (a < b) := inferInstanceAs (Decidable (a.rank < b.rank))

/-! ## Pins and signatures -/

/-- A content hash. Abstract: the real one is sha256 over the value and its inputs. -/
abbrev Hash := Nat

/-- A pin names the content hash a blessing was made over. -/
structure Pin where
  hash : Hash
  deriving DecidableEq, Repr

/-- A signature, made by `signer` over the hash `over`. -/
structure Sig where
  signer : String
  over   : Hash
  deriving DecidableEq, Repr

/-- A signature scheme, kept abstract. The only property the model needs is `binding`:
    a signature verifies only the hash it was made over. (For example, a passkey signature.) -/
structure Scheme where
  hashOf  : Nat → Hash
  verify  : Sig → Hash → Bool
  binding : ∀ s h, verify s h = true → s.over = h

/-! ## Evidence and values -/

/-- How a value got here. Exactly one of:
    * `proven` — a Lean proposition, its proof, and the values it constrains (`about`);
    * `blessed` — a signature over the pinned content hash;
    * `derived` — a named function `f` applied to other values (by id);
    * `imported` — none of the above: a preset, a kit, a picked hex. Representable, so the
      model can say it is rejected. -/
inductive Evidence where
  | proven   (claim : Prop) (pf : claim) (about : List Nat)
  | blessed  (pin : Pin) (sig : Sig)
  | derived  (fn : String) (f : List Nat → Nat) (inputs : List Nat)
  | imported (source : String)

/-- A value: a name, the layer that owns it, its content (encoded as `Nat`), its evidence. -/
structure Value where
  name     : String
  layer    : Layer
  content  : Nat
  evidence : Evidence

/-- A system: values by id, and the signature scheme blessings are checked against. -/
structure System where
  get    : Nat → Option Value
  scheme : Scheme

namespace System
variable (S : System)

/-- A dependency edge `i → j`: value `i` is derived and `j` is one of its inputs. -/
def Edge (i j : Nat) : Prop :=
  ∃ v fn f ins, S.get i = some v ∧ v.evidence = .derived fn f ins ∧ j ∈ ins

/-- Paths of one or more edges. -/
inductive Reach : Nat → Nat → Prop where
  | step  {i j}   : S.Edge i j → Reach i j
  | trans {i j k} : S.Edge i j → Reach j k → Reach i k

/-- A blessing validates: the pin is the hash of the current content, and the signature
    verifies that pin. -/
def BlessOk (v : Value) (p : Pin) (s : Sig) : Prop :=
  p.hash = S.scheme.hashOf v.content ∧ S.scheme.verify s p.hash = true

/-- `Traced S n i`: value `i` reaches proofs and valid blessings in at most `n` derivation
    steps. Inductive, so every witness is a finite tree. -/
inductive Traced : Nat → Nat → Prop where
  | proven  {n i v claim pf about} :
      S.get i = some v → v.evidence = .proven claim pf about → Traced n i
  | blessed {n i v p s} :
      S.get i = some v → v.evidence = .blessed p s → S.BlessOk v p s → Traced n i
  | derived {n i v fn f ins} :
      S.get i = some v → v.evidence = .derived fn f ins →
      (∀ j ∈ ins, Traced n j) → Traced (n + 1) i

/-! ## The rules, as properties of a system -/

/-- **Down only.** Every input of a derived value exists and is on a strictly lower layer. -/
def DownOnly : Prop :=
  ∀ i v fn f ins, S.get i = some v → v.evidence = .derived fn f ins →
    ∀ j ∈ ins, ∃ w, S.get j = some w ∧ w.layer < v.layer

/-- **No imports.** No value carries `imported` evidence. -/
def NoImports : Prop :=
  ∀ i v src, S.get i = some v → v.evidence ≠ .imported src

/-- **Pinned.** Every blessing in the system validates against current content. -/
def Pinned : Prop :=
  ∀ i v p s, S.get i = some v → v.evidence = .blessed p s → S.BlessOk v p s

/-- **Computes.** A derived value's content is its function applied to its inputs' contents. -/
def Computes : Prop :=
  ∀ i v fn f ins, S.get i = some v → v.evidence = .derived fn f ins →
    ∃ ws : List Value, ins.mapM S.get = some ws ∧ v.content = f (ws.map (·.content))

/-- **Fix low.** A name has one value, so one owning layer. An override (the same name
    again, higher up) breaks this. -/
def UniqueNames : Prop :=
  ∀ i j v w, S.get i = some v → S.get j = some w → v.name = w.name → i = j

/-- The layer that owns name `n`. -/
def Owns (n : String) (L : Layer) : Prop :=
  ∃ i v, S.get i = some v ∧ v.name = n ∧ v.layer = L

/-- **Proofs sit at the layer they constrain.** Every value a proof constrains exists and
    is on the proof's own layer. (A contrast proof between two colors is a token proof,
    not a brand or lone check.) -/
def ProofsAtLayer : Prop :=
  ∀ i v claim pf about, S.get i = some v → v.evidence = .proven claim pf about →
    ∀ j ∈ about, ∃ w, S.get j = some w ∧ w.layer = v.layer

/-- A well-formed design system: all the rules at once. -/
structure WellFormed : Prop where
  downOnly      : S.DownOnly
  noImports     : S.NoImports
  pinned        : S.Pinned
  computes      : S.Computes
  unique        : S.UniqueNames
  proofsAtLayer : S.ProofsAtLayer

/-! ## The generator is untrusted -/

/-- The kernel's re-check of one value: a derived value's content must equal its function
    recomputed on its inputs. Other values pass. -/
def checkDerived (i : Nat) : Bool :=
  match S.get i with
  | none => true
  | some v =>
    match v.evidence with
    | .derived _ f ins =>
      match ins.mapM S.get with
      | some ws => v.content == f (ws.map (·.content))
      | none => false
    | _ => true

/-- The system has no values at ids `n` and above. -/
def Bounded (n : Nat) : Prop := ∀ i, n ≤ i → S.get i = none

/-- Re-check every value below `n`. This is `gen --check`: whatever proposed the contents,
    only this check decides. -/
def genCheck (n : Nat) : Bool := (List.range n).all S.checkDerived

end System
end Kata
