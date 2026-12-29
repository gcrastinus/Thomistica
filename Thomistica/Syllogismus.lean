import Thomistica.Significatio
import Thomistica.Exemplar

/-
# The assertoric syllogism

All twenty-four traditional moods are formally valid in this semantics, including the
subaltern moods and those that need the existential import of a universal premise
(Darapti, Felapton, Bramantip, Fesapo).  `S`, `M`, `P` are the minor, middle and major terms;
the major premise is listed first.
-/

namespace Thomistica
open Thomistica

variable {ι : Type} (S M P : Trm ι)

/-! ## First figure -/

theorem Barbara : [omnis M est P, omnis S est M] ⊨ omnis S est P := by scholastice
theorem Celarent : [nullus M est P, omnis S est M] ⊨ nullus S est P := by scholastice
theorem Darii : [omnis M est P, quidam S est M] ⊨ quidam S est P := by scholastice
theorem Ferio : [nullus M est P, quidam S est M] ⊨ quidam S non est P := by scholastice
theorem Barbari : [omnis M est P, omnis S est M] ⊨ quidam S est P := by scholastice
theorem Celaront : [nullus M est P, omnis S est M] ⊨ quidam S non est P := by scholastice

/-! ## Second figure -/

theorem Cesare : [nullus P est M, omnis S est M] ⊨ nullus S est P := by scholastice
theorem Camestres : [omnis P est M, nullus S est M] ⊨ nullus S est P := by scholastice
theorem Festino : [nullus P est M, quidam S est M] ⊨ quidam S non est P := by scholastice
theorem Baroco : [omnis P est M, quidam S non est M] ⊨ quidam S non est P := by scholastice
theorem Cesaro : [nullus P est M, omnis S est M] ⊨ quidam S non est P := by scholastice
theorem Camestrop : [omnis P est M, nullus S est M] ⊨ quidam S non est P := by scholastice

/-! ## Third figure -/

theorem Darapti : [omnis M est P, omnis M est S] ⊨ quidam S est P := by scholastice
theorem Disamis : [quidam M est P, omnis M est S] ⊨ quidam S est P := by scholastice
theorem Datisi : [omnis M est P, quidam M est S] ⊨ quidam S est P := by scholastice
theorem Felapton : [nullus M est P, omnis M est S] ⊨ quidam S non est P := by scholastice
theorem Bocardo : [quidam M non est P, omnis M est S] ⊨ quidam S non est P := by scholastice
theorem Ferison : [nullus M est P, quidam M est S] ⊨ quidam S non est P := by scholastice

/-! ## Fourth figure (the indirect moods of the first) -/

theorem Bramantip : [omnis P est M, omnis M est S] ⊨ quidam S est P := by scholastice
theorem Camenes : [omnis P est M, nullus M est S] ⊨ nullus S est P := by scholastice
theorem Dimaris : [quidam P est M, omnis M est S] ⊨ quidam S est P := by scholastice
theorem Fesapo : [nullus P est M, omnis M est S] ⊨ quidam S non est P := by scholastice
theorem Fresison : [nullus P est M, quidam M est S] ⊨ quidam S non est P := by scholastice
theorem Camenop : [omnis P est M, nullus M est S] ⊨ quidam S non est P := by scholastice

/-! ## Singular terms and the expository syllogism -/

/-- The expository syllogism (third figure with a singular middle): "This M is P, this M is S,
so some S is P."  It is a material consequence, good in any model where `M` is singular. -/
theorem syllogismus_expositorius (𝔐 : Model ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M est P, quidam M est S] (quidam S est P) := by
  unfold Model.Singularis at hM
  scholastice

/-- Negative expository syllogism: "This M is not P, this M is S, so some S is not P." -/
theorem syllogismus_expositorius_negativus (𝔐 : Model ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M non est P, quidam M est S] (quidam S non est P) := by
  unfold Model.Singularis at hM
  scholastice

/-! ## Some invalid forms

A form is invalid when some choice of terms and some model make the premises true and the
conclusion false.  Each proof exhibits such a choice. -/

/-- Undistributed middle (AAA in the second figure): "Every substance is a being, every
being of reason is a being, so every being of reason is a substance." -/
theorem medium_non_distributum :
    ¬ ∀ S M P : Trm ι, [omnis P est M, omnis S est M] ⊨ omnis S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun u => u = true) (fun u => u = true)
    (fun _ _ => trivial) (fun _ h => h)) () ?_ ?_
    (h (.ens .rationis) (.ens .rationis) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- Two particular premises conclude nothing (III in the first figure): "Some being is real,
some non-real being is a being, so some non-real being is real." -/
theorem ex_particularibus_nihil :
    ¬ ∀ S M P : Trm ι, [quidam M est P, quidam S est M] ⊨ quidam S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun u => u = true) (fun u => u = true)
    (fun _ _ => trivial) (fun _ h => h)) () ?_ ?_
    (h (.non (.ens .realis)) (.ens .rationis) (.ens .realis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

end Thomistica
