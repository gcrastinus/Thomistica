import Thomistica.Exemplar

/-
# Ampliation, existence and quantification

NAA IV ("Existence, Quantification and the Medieval Theory of Ampliation") and SP principle (3).
Reference is not restricted to what exists: a tensed or modal context ampliates the subject to
what was, will be, or can be.  Existence is a predicate (*ens*), distinct from the particular
quantifier (*quidam*).
-/

namespace Thomistica
open Thomistica

variable {ι : Type} (S P : Trm ι)

/-- Truth condition of the past-tensed proposition under the common analysis:
"what is or was S was P". -/
theorem fuit_iff (M : Model ι) (t : M.Time) :
    M.Verum (.fuit S P) t ↔
      ∃ u, (M.TrueOf S t u ∨ ∃ t', M.before t' t ∧ M.TrueOf S t' u) ∧
        ∃ t', M.before t' t ∧ M.TrueOf P t' u := Iff.rfl

/-- "A dinosaur was running" can be true although no dinosaur exists (SP §VI). -/
theorem fuit_sine_existentia (a c : ι) :
    Possibilis (.et (.fuit (.atom a) (.atom c)) (nullus (.atom a) est (.atom a))) :=
  ⟨Model.exExtensione Unit Bool (fun t' t => t' = false ∧ t = true) (fun _ _ => True)
      (fun _ t _ => t = false), true,
    by simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Prp.fuit]⟩

/-- The present-tensed proposition implies existence of an S now; so it does not follow from
the past-tensed one. -/
theorem fuit_non_est (a : ι) :
    ¬ [.fuit (.atom a) (.atom a)] ⊨ quidam (.atom a) est (.atom a) := by
  refine non_sequitur (Model.exExtensione Unit Bool (fun t' t => t' = false ∧ t = true)
    (fun _ _ => True) (fun _ t _ => t = false)) true ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Prp.fuit]

/-! ## Composite and divided sense -/

/-- In the composite sense (de dicto) "It is possible that an S is non-S" is never true. -/
theorem sensus_compositus : ¬ Possibilis (.possibile (quidam S est non-S)) := by
  rintro ⟨M, t, h⟩
  revert h
  scholastice

/-- In the divided sense (de re) "What is S can be non-S" is satisfiable:
*album potest esse nigrum*. -/
theorem sensus_divisus (a : ι) :
    Possibilis (quidam (.atom a) est (.possibile non-(.atom a))) :=
  ⟨Model.exExtensione Unit Bool (fun _ _ => False) (fun _ _ => True)
      (fun _ t _ => t = true), true,
    by simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione]⟩

/-- Hence the passage from the divided to the composite sense is a fallacy
(*fallacia compositionis et divisionis*). -/
theorem fallacia_compositionis (a : ι) :
    ¬ [quidam (.atom a) est (.possibile non-(.atom a))] ⊨
        .possibile (quidam (.atom a) est non-(.atom a)) := by
  intro h
  obtain ⟨M, t, ht⟩ := sensus_divisus a
  exact sensus_compositus (.atom a) ⟨M, t, h M t (by simpa using ht)⟩

/-! ## Existence is not the quantifier -/

/-- A term is non-ampliative at `t` when it supposits only for what is actual at `t`. -/
def Model.NonAmpliativus (M : Model ι) (S : Trm ι) (t : M.Time) : Prop :=
  ∀ u, M.TrueOf S t u → M.actual t u

/-- Metatheorem (EQ) of NAA IV: for a non-ampliative term, "something is S" and "an S exists"
are equivalent. -/
theorem existentia_et_quantificatio (M : Model ι) (t : M.Time) (h : M.NonAmpliativus S t) :
    (∃ u, M.TrueOf S t u) ↔ M.Verum (quidam S est (.ens .rationis)) t := by
  unfold Model.NonAmpliativus at h
  scholastice

/-- For an ampliative term they come apart: "Something was a being" can be true while
"What was a being is a being" is false.  Something does not exist. -/
theorem aliquid_non_est :
    Possibilis (ι := ι) (.et (quidam (.olim (.ens .realis)) est (.olim (.ens .realis)))
      (nullus (.olim (.ens .realis)) est (.ens .rationis))) :=
  ⟨Model.exExtensione Unit Bool (fun t' t => t' = false ∧ t = true) (fun t _ => t = false)
      (fun _ _ _ => True), true,
    by simp [Model.Verum, Model.TrueOf, Model.exExtensione]⟩

/-- A negative existential about what has perished is true, and not self-refuting:
"What was S does not exist" does not imply "What was S exists". -/
theorem negativa_existentialis :
    ¬ ∀ S : Trm ι, [quidam S non est (.ens .rationis)] ⊨ quidam S est (.ens .rationis) := by
  intro h
  refine non_sequitur (Model.exExtensione Unit Bool (fun t' t => t' = false ∧ t = true)
    (fun t _ => t = false) (fun _ _ _ => True)) true ?_ ?_ (h (.olim (.ens .realis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.exExtensione]

/-! ## Necessity and essential predication (NAA IV §6) -/

/-- "P is essential to S": necessarily, if an S exists then an S is P. -/
def Prp.essentialiter (S P : Trm ι) : Prp ι :=
  .necesse (.vel (.neg (quidam S est (.ens .realis))) (quidam S est P))

/-- De dicto, "necessarily, if an S exists it is S" is valid. -/
theorem essentialiter_idem : Valida (.essentialiter S S) := by
  unfold Prp.essentialiter
  scholastice

/-- But "necessarily an S is S" is not valid, since there may be no S. -/
theorem necesse_idem_non_valet (a : ι) : ¬ Valida (.necesse (quidam (.atom a) est (.atom a))) := by
  intro h
  have := h (Model.simplex Unit fun _ _ => False) ()
  revert this
  simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, Prp.necesse]

end Thomistica
