import Thomistica

/-
# A first tutorial

This file is meant to be read from top to bottom and then changed.  Open it in VS Code with
the Lean 4 extension (or in the browser workspace described in the README).  Put the cursor
on any line of a proof and the panel on the right shows what Lean knows there.  A red
underline means Lean rejects something.

Everything here is checked whenever the project is built, so every claim in it is proved.
-/

namespace Tutorial
open Thomistica

/-! ## 1. Declare your terms

`vocabulum` introduces a vocabulary of simple terms.  The first name is the name of the
vocabulary; the rest are the terms. -/

vocabulum Res := homo, animal, lapis, albus, currens

/-! ## 2. State a consequence and check it

Premises go in a list; `⊨` reads "therefore".  The four categorical forms are

* `omnis S est P`
* `nullus S est P`
* `quidam S est P`
* `quidam S non est P`

The tactic `scholastice` decides whether the consequence holds.  If Lean accepts the line,
the consequence is formally valid: it holds in every model, whatever the terms signify. -/

example : [omnis animal est albus, omnis homo est animal] ⊨ omnis homo est albus := by
  scholastice

example : [nullus animal est lapis, quidam albus est animal] ⊨ quidam albus non est lapis := by
  scholastice

/-- Give a result a name with `theorem` and you can use it later. -/
theorem homines_non_sunt_lapides :
    [omnis homo est animal, nullus animal est lapis] ⊨ nullus homo est lapis := by
  scholastice

/-! ## 3. What an invalid argument looks like

Remove the `--` from the three lines below.  Lean underlines `scholastice` in red: there is
no proof, because the consequence does not hold (it is the undistributed middle).

A failure of the tactic is not yet a refutation.  Section 4 shows how to refute. -/

-- example : [omnis homo est animal, omnis lapis est animal] ⊨ omnis lapis est homo := by
--   scholastice

/-! ## 4. Refute an argument with a countermodel

To show that a consequence fails, describe a case in which the premises are true and the
conclusion false.  `Model.simplex W ext` is the simplest kind of model: `W` is the collection
of things, and `ext` says which term is true of which thing.

Here there are two things, `true` (a man) and `false` (a stone); both are animals for the
sake of the example. -/

private noncomputable def duo : Model Res :=
  Model.simplex Bool fun term thing =>
    match term with
    | .homo => thing = true
    | .lapis => thing = false
    | .animal => True
    | _ => False

theorem medium_non_distributum :
    ¬ [omnis homo est animal, omnis lapis est animal] ⊨ omnis lapis est homo := by
  -- `non_sequitur model time` leaves two goals: the premises are true, the conclusion false.
  refine non_sequitur duo () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, duo,
      homo, animal, lapis]

/-! ## 5. Empty terms

Nothing is assumed to exist.  An affirmative with an empty subject is false, and a negative
is true.  So the universal affirmative has existential import, and the particular negative
does not. -/

example : [omnis homo est animal] ⊨ quidam homo est animal := by scholastice

example : [omnis homo est animal] ⊨ quidam animal est homo := by scholastice

/-- Obversion in this direction is good … -/
example : [omnis homo est non-lapis] ⊨ nullus homo est lapis := by scholastice

/-- … but not in the other: with no men, the negative is true and the affirmative false.
The library proves that this direction fails (`obversio_E_non_valet`) and that it holds once
the subject is not empty (`obversio_E_cum_constantia`). -/
example : ¬ ∀ S P : Trm Res, [nullus S est P] ⊨ omnis S est non-P := obversio_E_non_valet

/-! ## 6. Compound terms

* `non-P`           infinite term, "non-P"
* `.et S R`         "S that is R"; also written `S.qui R`
* `.vel S R`        "S or R"
* `.aliud P`        "other than P" -/

example : [omnis (.et homo albus) est currens, quidam homo est albus] ⊨
    quidam homo est currens := by scholastice

example : [omnis homo est animal, quidam homo est albus] ⊨
    omnis (homo.qui albus) est animal := by scholastice

/-! ## 7. Propositions joined together

* `.neg φ`       it is not the case that φ
* `.et φ ψ`      φ and ψ
* `.vel φ ψ`     φ or ψ
* `.si φ ψ`      if φ then ψ -/

example (φ ψ : Prp Res) : [.si φ ψ, .neg ψ] ⊨ .neg φ := by scholastice

example : [.neg (omnis homo est albus)] ⊨ quidam homo non est albus := by scholastice

/-! ## 8. Tense and modality

Terms can be ampliated: `.olim P` (what was P), `.futurum P` (what will be P),
`.possibile P` (what can be P).  Propositions take `.olim`, `.futurum`, `.possibile` and
`.necesse` as well. -/

/-- From being to possibility: what is so, can be so. -/
example : [quidam homo est albus] ⊨ quidam homo est (.possibile albus) := by scholastice

/-- The composite sense: it is necessary that every man is an animal; therefore every man is
an animal. -/
example : [.necesse (omnis homo est animal)] ⊨ omnis homo est animal := by scholastice

/-! ## 9. Exponibles

`tantum S est P` (only S is P), `omnis S praeter X est P` (every S except X is P) and
`omnis S inquantum R est P` (every S, in so far as it is R, is P) are expounded as
John of St. Thomas expounds them. -/

example : [tantum homo est currens] ⊨ quidam homo est currens := by scholastice

example : [tantum homo est currens] ⊨ nullus (.aliud homo) est currens := by scholastice

/-! ## 10. Use what is already proved

The library's theorems can be cited by name instead of proved again.  The moods of the
syllogism take the terms in the order minor, middle, major. -/

example : [omnis animal est albus, omnis homo est animal] ⊨ omnis homo est albus :=
  Barbara homo animal albus

example : [omnis homo est animal] ⊨ quidam animal est homo :=
  conversio_per_accidens_A homo animal

/-- `Reductio` derives the imperfect moods from the perfect ones, as the mnemonic names
direct.  `#print` shows the derivation. -/
example : [nullus lapis est animal, omnis homo est animal] ⊨ nullus homo est lapis :=
  Reductio.Cesare homo animal lapis

#print Reductio.Cesare

/-! ## 11. Verbs, names and identity

`Thomistica/Polyadica.lean` adds Klima's polyadic language.  Declare the verbs and the names
as ordinary inductive types; variables are numbered.  `.aliquis 0 A B` is `(∃x.A)(B)`, "some x
which is A is B", and `.quilibet 0 A B` is `(∀x.A)(B)`.  The tactic is `polyadice`. -/

inductive Verbum | videt
inductive Nomina | brunellus

-- Omnis homo videt omnem asinum; Brunellus est asinus; ergo omnis homo videt Brunellum.
example :
    ([.quilibet 0 (.praed (.var 0) homo) (.quilibet 1 (.praed (.var 1) animal)
        (.duo .videt (.var 0) (.var 1))),
      .praed (.par .brunellus) animal] : List (Frm Res Verbum Nomina)) ⊨ₚ
    .quilibet 0 (.praed (.var 0) homo) (.duo .videt (.var 0) (.par .brunellus)) := by
  polyadice

-- Identity: what is true of a thing is true of it under any of its names.
example (a b : Nomen Nomina) :
    ([a ≐ b, .praed a homo] : List (Frm Res Verbum Nomina)) ⊨ₚ .praed b homo := by
  polyadice

/-! ## Where to go next

* The README has a table of what each file covers, with the chapter of John of St. Thomas
  or the essay of Klima it follows.
* `Thomistica/Exempla.lean` has longer worked examples.
* `Thomistica/Fallaciae.lean` shows many countermodels, one for each fallacy.
* To find the statement of anything, put the cursor on its name and press F12. -/

end Tutorial
