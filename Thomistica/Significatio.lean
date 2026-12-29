import Thomistica.Basic

/-
# Signification and supposition of concrete and abstract terms

Klima's five principles (SP §VI) as theorems of the semantics, with the scheme (EP) of SP §VII
and the remarks of SP nn. 47–48 on when a concrete term is predicable of its abstract.
-/

namespace Thomistica
open Thomistica

variable {ι : Type} (M : Model ι)

/-- **Principle (2)**, the inherence theory: a concrete common term `P` is true of `u` iff the
form signified by `P` in `u` is actual. -/
theorem inhaerentia (a : ι) (t : M.Time) (u : M.Thing) :
    M.TrueOf (.atom a) t u ↔ ∃ f, M.sg a u t = some f ∧ M.actual t f := Iff.rfl

/-- **Principle (3)**: a concrete term supposits for `u` iff the form it signifies in `u`
is actual. -/
theorem suppositio_concreti (a : ι) (t : M.Time) (u : M.Thing) :
    M.Supponit (.atom a) t u ↔ M.Act t (M.sg a u t) := Iff.rfl

/-- **Principle (4)**: the abstract term `[P]` supposits for the significata of `P`,
provided they are actual. -/
theorem suppositio_abstracti (a : ι) (t : M.Time) (f : M.Thing) :
    M.Supponit (.abs a) t f ↔ M.actual t f ∧ ∃ u, M.sg a u t = some f := Iff.rfl

/-- `P` is true of `u` iff what `P` signifies in `u` is one of the supposita of `[P]`. -/
theorem concretum_per_abstractum (a : ι) (t : M.Time) (u : M.Thing) :
    M.TrueOf (.atom a) t u ↔ ∃ f, M.sg a u t = some f ∧ M.Supponit (.abs a) t f := by
  scholastice

/-- **Principle (5)**, particular case. -/
theorem veritas_particularis (S P : Trm ι) (t : M.Time) :
    M.Verum (quidam S est P) t ↔ ∃ u, M.Supponit S t u ∧ M.TrueOf P t u := Iff.rfl

/-- **Principle (5)**, universal case, with existential import. -/
theorem veritas_universalis (S P : Trm ι) (t : M.Time) :
    M.Verum (omnis S est P) t ↔
      (∃ u, M.Supponit S t u) ∧ ∀ u, M.Supponit S t u → M.TrueOf P t u := Iff.rfl

/-- **Scheme (EP)**, SP §VII: "An S is P" iff "An S's [P] is", where the second "is" has the
sense of the copula (*ens ut verum*). -/
theorem EP (S : Trm ι) (a : ι) (t : M.Time) :
    M.Verum (quidam S est (.atom a)) t ↔
      M.Verum (quidam (.absDe a S) est (.ens .rationis)) t := by
  scholastice

/-- (EP) for the unrestricted abstract term: something is `P` iff a `[P]` is. -/
theorem EP_abs (a : ι) (t : M.Time) :
    (∃ u, M.TrueOf (.atom a) t u) ↔ M.Verum (quidam (.abs a) est (.ens .rationis)) t := by
  scholastice

/-! ## Synonymy (NAA V §2) -/

/-- Two simple terms are synonymous iff they have the same signification. -/
def Model.Synonyma (M : Model ι) (a b : ι) : Prop := M.sg a = M.sg b

/-- Two terms are coextensive iff they are always true of the same things. -/
def Model.Coextensiva (M : Model ι) (P Q : Trm ι) : Prop :=
  ∀ t u, M.TrueOf P t u ↔ M.TrueOf Q t u

/-- Synonymous terms are coextensive.  The converse fails: see `Exempla`. -/
theorem Model.Synonyma.coextensiva {M : Model ι} {a b : ι} (h : M.Synonyma a b) :
    M.Coextensiva (.atom a) (.atom b) := by
  intro t u
  simp only [Model.TrueOf, show M.sg a = M.sg b from h]

/-! ## Suppositum and significatum (SP n. 48) -/

/-- "God is deity": if what `P` signifies in `u` is `u` itself, and `u` is `P`, then the
concrete term is truly predicated of the abstract and conversely. -/
theorem concretum_de_abstracto (a : ι) (t : M.Time) (u : M.Thing)
    (hid : M.sg a u t = some u) (hu : M.TrueOf (.atom a) t u) :
    M.Verum (quidam (.atom a) est (.abs a)) t ∧ M.Verum (quidam (.abs a) est (.atom a)) t := by
  scholastice

/-- "No man is a humanity": if no suppositum of `P` is a significate of `P`, the concrete is
truly denied of the abstract. -/
theorem concretum_negatur_de_abstracto (a : ι) (t : M.Time)
    (h : ∀ u u', M.TrueOf (.atom a) t u → M.sg a u' t ≠ some u) :
    M.Verum (nullus (.atom a) est (.abs a)) t := by
  scholastice

/-- A term is singular (discrete) in `M` when it can be true of at most one thing. -/
def Model.Singularis (M : Model ι) (S : Trm ι) : Prop :=
  ∀ t t' u u', M.TrueOf S t u → M.TrueOf S t' u' → u = u'

/-- For a singular subject the particular and the universal affirmative coincide. -/
theorem singularis_universalis (S P : Trm ι) (hS : M.Singularis S) (t : M.Time) :
    M.Verum (quidam S est P) t ↔ M.Verum (omnis S est P) t := by
  unfold Model.Singularis at hS
  scholastice

end Thomistica
