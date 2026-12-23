import Kata.Invariants

/-! # Identity: a name and a content id per value

Every value carries two ids.

* **Name**: an idem.is URI derived from the value's natural key, such as
  `https://idem.is/token/aya/paper`. It is the same across versions and is never minted.
* **Content id**: an RFC 6920 named-information URI, `ni:///sha-256;<base64url>`, over the
  canonical bytes of the value together with its inputs' content ids. This is a Merkle
  chain down the derivation, so changing an input changes every content id above it.
  (`urn:sha256` is not a registered URN namespace, which is why `ni:` is used.)

A blessing signs the content id, so a pin names exactly the `ni:` it covers.

The hash is kept abstract. Its one assumed law is injectivity, which is the
collision-resistance assumption that synoptic states as `merkle_injective`. -/

namespace Kata

/-- The idem.is name of a natural key such as `token/aya/paper`. -/
def idemUri (key : String) : String := "https://idem.is/" ++ key

/-- An RFC 6920 `ni:` URI from the base64url of a sha-256 digest. Rendering only. -/
def niUri (b64url : String) : String := "ni:///sha-256;" ++ b64url

/-- A Merkle hash over a list (the value's canonical bytes, then its inputs' content ids). -/
structure Merkle where
  H   : List Nat → Hash
  inj : ∀ a b, H a = H b → a = b

namespace Merkle

/-- A value's content id: its content, followed by its inputs' content ids. -/
def cid (M : Merkle) (content : Nat) (inputCids : List Hash) : Hash := M.H (content :: inputCids)

/-- One step up a derivation path: this value's content, and its other inputs' ids on
    either side of the input we follow. -/
structure Step where
  content : Nat
  pre     : List Hash
  post    : List Hash

/-- The content id at the top of a path whose bottom content id is `leaf`. -/
def chain (M : Merkle) : List Step → Hash → Hash
  | [], leaf => leaf
  | s :: rest, leaf => chain M rest (M.cid s.content (s.pre ++ leaf :: s.post))

/-- One step: changing one input's content id changes the value's content id. -/
theorem cid_changes_on_input_change (M : Merkle) {c : Nat} {pre post : List Hash} {a b : Hash}
    (hab : a ≠ b) : M.cid c (pre ++ a :: post) ≠ M.cid c (pre ++ b :: post) := by
  intro h
  have h1 := M.inj _ _ h
  have h2 : pre ++ a :: post = pre ++ b :: post := List.cons.inj h1 |>.2
  have h3 := List.append_cancel_left h2
  exact hab (List.cons.inj h3).1

/-- **content_id_changes_on_input_change.** Along any derivation path, a changed content
    id at the bottom changes the content id at the top. -/
theorem content_id_changes_on_input_change (M : Merkle) (steps : List Step) {a b : Hash} (hab : a ≠ b) :
    M.chain steps a ≠ M.chain steps b := by
  induction steps generalizing a b with
  | nil => exact hab
  | cons s rest ih => exact ih (M.cid_changes_on_input_change hab)

end Merkle

namespace System
variable {S : System}

/-- A blessing over a content id: the pin is that `ni:` id, and the signature verifies it. -/
def BlessOkCid (S : System) (cid : Hash) (p : Pin) (s : Sig) : Prop :=
  p.hash = cid ∧ S.scheme.verify s p.hash = true

/-- **unbless_on_change_ni.** A blessing pinned to one content id does not validate for
    another. -/
theorem unbless_on_change_ni {cid : Hash} {p : Pin} {s : Sig} (hc : cid ≠ p.hash) :
    ¬ S.BlessOkCid cid p s :=
  fun ⟨hp, _⟩ => hc hp.symm

/-- **unbless_upstream.** A blessing on a value is lost when anything below it changes:
    the content id at the top of the path moves, so the pin no longer matches. -/
theorem unbless_upstream (M : Merkle) (steps : List Merkle.Step) {a b : Hash} {p : Pin}
    {s : Sig} (hab : a ≠ b) (ok : S.BlessOkCid (M.chain steps a) p s) :
    ¬ S.BlessOkCid (M.chain steps b) p s :=
  unbless_on_change_ni fun h =>
    M.content_id_changes_on_input_change steps hab (ok.1.symm.trans h.symm)

end System
end Kata
