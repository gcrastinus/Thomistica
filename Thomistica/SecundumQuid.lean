import Thomistica.Ens

/-
# Predication *simpliciter* and *secundum quid*

SP §III and §VII, after Aquinas, *De Fallaciis* c. 13.  A determination added to a predicate is
*non-diminishing* when the determined predicate applies only where the bare predicate does, so
that the determination may be dropped ("he runs fast, so he runs").  It is *diminishing* when
the determined predicate applies also where the bare one does not ("white with respect to his
teeth", "being of reason", "dead man").  Dropping a diminishing determination is the fallacy
*secundum quid et simpliciter*.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-- In `M`, `Q` is `P` with a non-diminishing determination: whatever is `Q` is `P`. -/
def Model.NonDeminuens (M : Model ι) (Q P : Trm ι) : Prop :=
  ∀ t u, M.TrueOf Q t u → M.TrueOf P t u

/-- In `M`, `Q` is `P` with a diminishing determination: something is `Q` without being `P`. -/
def Model.Deminuens (M : Model ι) (Q P : Trm ι) : Prop :=
  ∃ t u, M.TrueOf Q t u ∧ ¬ M.TrueOf P t u

theorem Model.deminuens_iff_non (M : Model ι) (Q P : Trm ι) :
    M.Deminuens Q P ↔ ¬ M.NonDeminuens Q P := by
  unfold Model.Deminuens Model.NonDeminuens
  grind

variable (S P Q D : Trm ι)

/-- The inference *a dicto secundum quid ad dictum simpliciter* is good when the determination
is non-diminishing. -/
theorem a_secundum_quid_ad_simpliciter (M : Model ι) (h : M.NonDeminuens Q P) :
    M.Sequitur [quidam S est Q] (quidam S est P) := by
  unfold Model.NonDeminuens at h
  scholastice

theorem a_secundum_quid_ad_simpliciter_universalis (M : Model ι) (h : M.NonDeminuens Q P) :
    M.Sequitur [omnis S est Q] (omnis S est P) := by
  unfold Model.NonDeminuens at h
  scholastice

/-- When the determination is diminishing, the determined predicate is true of something of
which the bare predicate is false: the premise "this is Q" is true and "this is P" false. -/
theorem fallacia_secundum_quid (M : Model ι) (h : M.Deminuens Q P) :
    ∃ t u, M.TrueOf Q t u ∧ ¬ M.TrueOf P t u := h

/-- Restriction by a further term never diminishes: "a white man is a man",
"he runs fast, so he runs".  This is a formal consequence. -/
theorem restrictio_non_deminuit : [quidam S est (.et P D)] ⊨ quidam S est P := by scholastice

theorem restrictio_non_deminuens (M : Model ι) : M.NonDeminuens (.et P D) P := by
  intro t u h; exact h.1

/-- "Real" added to "being" does not diminish: a real being is a being. -/
theorem realis_non_deminuens (M : Model ι) :
    M.NonDeminuens (.ens .realis) (.ens .rationis) := fun _ _ h => M.real_actual h

/-- "Of reason" added to "being" can diminish: a being of reason need not be a real being. -/
theorem rationis_deminuens : ∃ M : Model ι, M.Deminuens (.ens .rationis) (.ens .realis) :=
  ⟨Model.entium Unit (fun _ => True) (fun _ => False) (fun _ => False)
      (fun _ h => h.elim) (fun _ h => h), (), (),
    by simp [Model.TrueOf, Model.entium]⟩

/-- Ampliating determinations ("former", "dead", "possible") can diminish: what was P need not
be P.  "A dead man is a man" is not valid. -/
theorem olim_deminuens (a : ι) : ∃ M : Model ι, M.Deminuens (.olim (.atom a)) (.atom a) :=
  ⟨Model.exExtensione Unit Bool (fun t' t => t' = false ∧ t = true) (fun _ _ => True)
      (fun _ t _ => t = false), true, (),
    by simp [Model.TrueOf, Model.Act, Model.exExtensione]⟩

end Thomistica
