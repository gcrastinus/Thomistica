import Thomistica.Quadratum
import Thomistica.Syllogismus
import Thomistica.Vocabulum

/-
# An outside check: Parsons on empty terms

T. Parsons, *Articulating Medieval Logic*, §1.4 and §2.7.3.  The six sentences of his
"Applications" box (p. 13) are classified here as he classifies them, on his assumptions:
there are now no dodos, Elvis does not exist, Madonna exists and sings.
-/

namespace Thomistica.Parsons
open Thomistica

vocabulum Voc := dodo, animal, madonna, elvis, cantor

variable (M : Model Voc) (t : M.Time)

/-- "Some dodo is an animal": false. -/
example (h : M.Vacuus dodo t) : ¬ M.Verum (quidam dodo est animal) t := by scholastice

/-- "Some dodo isn't an animal": true. -/
example (h : M.Vacuus dodo t) : M.Verum (quidam dodo non est animal) t := by scholastice

/-- "No dodo is an animal": true. -/
example (h : M.Vacuus dodo t) : M.Verum (nullus dodo est animal) t := by scholastice

/-- "Every dodo is a dodo": false. -/
example (h : M.Vacuus dodo t) : ¬ M.Verum (omnis dodo est dodo) t := by scholastice

/-- "Elvis isn't a singer": true, Elvis not existing. -/
example (h : M.Vacuus elvis t) : M.Verum (quidam elvis non est cantor) t := by scholastice

/-- "Madonna is a singer": true, given that Madonna exists and sings. -/
example (u : M.Thing) (h₁ : M.TrueOf madonna t u) (h₂ : M.TrueOf cantor t u) :
    M.Verum (quidam madonna est cantor) t := by scholastice

/-! ## Qualified monotonicity (§2.7.3)

Barbara gives monotonicity of "every" downward on the left only for a non-empty subclass:
"every" relates animals to living things, chimeras are a subclass of animals, yet
"every chimera is a living thing" is false. -/

variable {ι : Type} (X Y Z : Trm ι)

/-- Qualified monotonicity down on the left: `Z ⊆ X`, `Z` non-empty. -/
theorem monotonia_qualificata (𝔐 : Model ι) (s : 𝔐.Time)
    (h : 𝔐.Verum (omnis X est Y) s) (hsub : ∀ u, 𝔐.TrueOf Z s u → 𝔐.TrueOf X s u)
    (hne : ∃ u, 𝔐.TrueOf Z s u) : 𝔐.Verum (omnis Z est Y) s := by scholastice

/-- Without non-emptiness it fails: take for `Z` a term that is true of nothing. -/
theorem monotonia_simpliciter_non_valet :
    ¬ ∀ (𝔐 : Model ι) (s : 𝔐.Time) (X Y Z : Trm ι), 𝔐.Verum (omnis X est Y) s →
        (∀ u, 𝔐.TrueOf Z s u → 𝔐.TrueOf X s u) → 𝔐.Verum (omnis Z est Y) s := by
  intro h
  have := h (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () (.ens .rationis) (.ens .rationis) (.non (.ens .rationis))
  revert this
  simp [Model.Verum, Model.TrueOf, Model.entium]

/-- "Every chimera is no stone", read as the negative "no chimera is a stone", is true when
there are no chimeras (§2.7.3, n. 18). -/
example (𝔐 : Model ι) (s : 𝔐.Time) (h : 𝔐.Vacuus X s) : 𝔐.Verum (nullus X est Y) s := by
  scholastice

end Thomistica.Parsons
