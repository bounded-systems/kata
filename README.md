# kata — a system of derived constraints

型があるから型破り、型が無ければ形無し — with form you can break form; without form, formless.

kata (型, form) is the set of axioms, proven layers and blessings that design work is made
within. This repo is its formal model in Lean 4: layers, values, evidence (proven, blessed,
derived), content-hash pins, and the rules as theorems. A blessing is a signed step outside
the derived form. yurai (由来, origin) is the provenance property: every value traces to its
origin.

Related words:

- Shuhari (守破離): the three stages of mastering a kata: first you follow it exactly, then you break from it, then you leave it behind.
- Shibari (縛り): a rule you set for yourself to make something harder and more interesting. Gamers use it for self-imposed challenge runs.
- Teikei (定型): fixed form, like the 5-7-5 of haiku, whose season word (kigo) is a constraint that sets off the imagery.
- Seiyaku (制約): the plain word for "constraint". It's correct, but it carries none of the creative sense.

The model is general. Color (aya), type, delivery and render budgets, copy, and placements
are instances of it.

- `Kata/Model.lean`: the definitions.
- `Kata/Invariants.lean`: the theorems (down only, trace, unbless on change, fix low, no imports,
  proofs at their layer, untrusted generator).
- `Kata/Placement.lean`: placements as W3C Web Annotations.
- `Kata/Identity.lean`: an idem.is name and an RFC 6920 `ni:` content id per value, as a Merkle chain.
- `Kata/Graphic.lean`: assets hold paint roles, a binding maps roles to tokens; a covered asset traces.
- `Kata/Examples.lean`: a well-formed example system and a picked-value counterexample.
- `Axioms.lean`: `lake env lean Axioms.lean` prints each theorem's axioms.

Build: `lake build` (toolchain in `lean-toolchain`). Core Lean only.
