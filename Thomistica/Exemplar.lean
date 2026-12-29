import Thomistica.Basic

/-
# Building small models

`Model.exExtensione` builds a model from extensions, for countermodels.  In it every term
signifies in a thing that very thing (the nominalist option of SP n. 40), so only the
extensions matter.
-/

namespace Thomistica

variable {ι : Type}

open Classical in
/-- The model on things `W` and indices `T` in which the simple term `a` is true of `u` at `t`
iff `ext a t u` holds and `u` exists at `t` (`ex t u`). -/
noncomputable def Model.exExtensione (W T : Type) (before : T → T → Prop)
    (ex : T → W → Prop) (ext : ι → T → W → Prop) : Model ι where
  Thing := W
  Time := T
  before := before
  actual := ex
  real := ex
  subsistent := ex
  real_actual := id
  subsistent_real := id
  sg a u t := if ext a t u then some u else none
  esse u _ := some u
  esse_actual := by intro t u; simp
  mind _ := False
  concept _ _ _ := none
  word _ := none

@[simp] theorem Model.exExtensione_trueOf_atom (W T : Type) (before : T → T → Prop)
    (ex : T → W → Prop) (ext : ι → T → W → Prop) (a : ι) (t : T) (u : W) :
    (Model.exExtensione W T before ex ext).TrueOf (.atom a) t u ↔ ext a t u ∧ ex t u := by
  simp only [Model.TrueOf, Model.Act, Model.exExtensione]
  split <;> simp_all

/-- A one-index model in which everything exists. -/
noncomputable def Model.simplex (W : Type) (ext : ι → W → Prop) : Model ι :=
  Model.exExtensione W Unit (fun _ _ => False) (fun _ _ => True) (fun a _ u => ext a u)

@[simp] theorem Model.simplex_trueOf_atom (W : Type) (ext : ι → W → Prop) (a : ι) (t : Unit)
    (u : W) : (Model.simplex W ext).TrueOf (.atom a) t u ↔ ext a u := by
  simp [Model.simplex]

open Classical in
/-- A one-index model with no simple-term significations, given only by which things are
actual, real and subsistent.  Enough for countermodels built from the terms *ens*. -/
noncomputable def Model.entium (W : Type) (act re sub : W → Prop)
    (h₁ : ∀ u, re u → act u) (h₂ : ∀ u, sub u → re u) : Model ι where
  Thing := W
  Time := Unit
  before _ _ := False
  actual _ := act
  real _ := re
  subsistent _ := sub
  real_actual := h₁ _
  subsistent_real := h₂ _
  sg _ _ _ := none
  esse u _ := if re u then some u else none
  esse_actual := by
    intro t u
    by_cases h : re u <;> simp [h]
    exact h₁ u h
  mind _ := False
  concept _ _ _ := none
  word _ := none

/-- To refute a consequence, give a model and an index where the premises are true and the
conclusion false. -/
theorem non_sequitur {Γ : List (Prp ι)} {φ : Prp ι} (M : Model ι) (t : M.Time)
    (hΓ : ∀ γ ∈ Γ, M.Verum γ t) (hφ : ¬ M.Verum φ t) : ¬ Sequitur Γ φ :=
  fun h => hφ (h M t hΓ)

end Thomistica
