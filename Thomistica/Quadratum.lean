import Thomistica.Exemplar

/-
# The square of opposition, equipollence, and conversion

All the relations of the traditional square hold (NAA II §4, NAA VI appendix), because the
universal affirmative has existential import and the particular negative does not.
The treatment of empty terms is the one Parsons states (§1.4.2):

> Affirmative categorical propositions are false when any of their main terms are empty.
> Negative categorical propositions are true when any of their main terms are empty.
-/

namespace Thomistica
open Thomistica

variable {ι : Type} (S P : Trm ι)

/-! ## Empty terms -/

theorem affirmativa_subiecto_vacuo_falsa (M : Model ι) (t : M.Time) (h : M.Vacuus S t) :
    ¬ M.Verum (omnis S est P) t ∧ ¬ M.Verum (quidam S est P) t := by scholastice

theorem affirmativa_praedicato_vacuo_falsa (M : Model ι) (t : M.Time) (h : M.Vacuus P t) :
    ¬ M.Verum (omnis S est P) t ∧ ¬ M.Verum (quidam S est P) t := by scholastice

/-- *Negativa cuius subiectum pro nullo supponit est vera.* -/
theorem negativa_subiecto_vacuo_vera (M : Model ι) (t : M.Time) (h : M.Vacuus S t) :
    M.Verum (nullus S est P) t ∧ M.Verum (quidam S non est P) t := by scholastice

theorem negativa_praedicato_vacuo_vera (M : Model ι) (t : M.Time) (h : M.Vacuus P t) :
    M.Verum (nullus S est P) t ∧ M.Verum (quidam S non est P) t := by scholastice

/-- Existential import of the universal affirmative. -/
theorem importatio_existentialis : [omnis S est P] ⊨ quidam S est S := by scholastice

/-- Even "Every S is S" is false of an empty term ("Every dodo is a dodo"). -/
theorem identica_vacua_falsa (M : Model ι) (t : M.Time) (h : M.Vacuus S t) :
    ¬ M.Verum (omnis S est S) t := by scholastice

/-- The particular negative has no existential import: `Some A isn't B ∴ Some A is A`
is not valid (Parsons §1.4.2). -/
theorem O_sine_importatione : ¬ ∀ S P : Trm ι, [quidam S non est P] ⊨ quidam S est S := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () ?_ ?_ (h (.non (.ens .rationis)) (.ens .rationis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-! ## The square -/

/-- A and O are contradictories. -/
theorem contradictoriae_AO (M : Model ι) (t : M.Time) :
    M.Verum (quidam S non est P) t ↔ ¬ M.Verum (omnis S est P) t := Iff.rfl

/-- E and I are contradictories. -/
theorem contradictoriae_EI (M : Model ι) (t : M.Time) :
    M.Verum (nullus S est P) t ↔ ¬ M.Verum (quidam S est P) t := Iff.rfl

/-- A and E are contraries: they cannot both be true. -/
theorem contrariae (M : Model ι) (t : M.Time) :
    ¬ (M.Verum (omnis S est P) t ∧ M.Verum (nullus S est P) t) := by scholastice

/-- I and O are subcontraries: they cannot both be false. -/
theorem subcontrariae (M : Model ι) (t : M.Time) :
    M.Verum (quidam S est P) t ∨ M.Verum (quidam S non est P) t := by scholastice

/-- Subalternation on the affirmative side. -/
theorem subalternatio_AI : [omnis S est P] ⊨ quidam S est P := by scholastice

/-- Subalternation on the negative side. -/
theorem subalternatio_EO : [nullus S est P] ⊨ quidam S non est P := by scholastice

/-! ## Equipollence -/

theorem aequipollentia_non_omnis : [.neg (omnis S est P)] ⊨ quidam S non est P := by scholastice
theorem aequipollentia_non_omnis' : [quidam S non est P] ⊨ .neg (omnis S est P) := by scholastice
theorem aequipollentia_non_quidam : [.neg (quidam S est P)] ⊨ nullus S est P := by scholastice
theorem aequipollentia_non_quidam' : [nullus S est P] ⊨ .neg (quidam S est P) := by scholastice
theorem aequipollentia_non_nullus : [.neg (nullus S est P)] ⊨ quidam S est P := by scholastice
theorem aequipollentia_non_nullus' : [quidam S est P] ⊨ .neg (nullus S est P) := by scholastice

/-! ## Conversion -/

/-- Simple conversion of the universal negative. -/
theorem conversio_simplex_E : [nullus S est P] ⊨ nullus P est S := by scholastice

/-- Simple conversion of the particular affirmative. -/
theorem conversio_simplex_I : [quidam S est P] ⊨ quidam P est S := by scholastice

/-- Conversion *per accidens* of the universal affirmative. -/
theorem conversio_per_accidens_A : [omnis S est P] ⊨ quidam P est S := by scholastice

/-- Conversion *per accidens* of the universal negative. -/
theorem conversio_per_accidens_E : [nullus S est P] ⊨ quidam P non est S := by scholastice

/-- Contraposition of the universal affirmative is valid given the *constantia* of the
contraposed subject, that is, the added premise that there is a non-P. -/
theorem contrapositio_cum_constantia :
    [omnis S est P, quidam non-P est non-P] ⊨ omnis non-P est non-S := by scholastice

/-- Without that premise contraposition fails: "Every being is a being" is true where
something exists, but "Every non-being is a non-being" is false, its subject being empty. -/
theorem contrapositio_non_valet :
    ¬ ∀ S P : Trm ι, [omnis S est P] ⊨ omnis non-P est non-S := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () ?_ ?_ (h (.ens .rationis) (.ens .rationis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-! ## Infinite terms and obversion -/

/-- From an affirmative with an infinite predicate to the negative. -/
theorem obversio_A : [omnis S est non-P] ⊨ nullus S est P := by scholastice

theorem obversio_I : [quidam S est non-P] ⊨ quidam S non est P := by scholastice

/-- The converse needs the subject to stand for something that exists: a negative is true
of an empty subject, an affirmative with an infinite predicate is not. -/
theorem obversio_E_cum_constantia :
    [nullus S est P, omnis S est (.ens .rationis)] ⊨ omnis S est non-P := by scholastice

theorem obversio_E_non_valet : ¬ ∀ S P : Trm ι, [nullus S est P] ⊨ omnis S est non-P := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () ?_ ?_ (h (.non (.ens .rationis)) (.ens .rationis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- A doubly infinite term is true of what exists and is P. -/
theorem non_non (M : Model ι) (t : M.Time) (u : M.Thing) :
    M.TrueOf (non-non-P) t u ↔ M.actual t u ∧ M.TrueOf P t u := by scholastice

/-- "Some S is not P" is equivalent to "there is no S, or some S fails to be P" (NAA III §3.2). -/
theorem O_expositio (M : Model ι) (t : M.Time) :
    M.Verum (quidam S non est P) t ↔
      (¬ ∃ u, M.TrueOf S t u) ∨ ∃ u, M.TrueOf S t u ∧ ¬ M.TrueOf P t u := by scholastice

end Thomistica
