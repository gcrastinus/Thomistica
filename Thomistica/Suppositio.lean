import Thomistica.Significatio
import Thomistica.Exemplar

/-
# Supposition

The division of supposition into material, simple and personal (John of St. Thomas,
*Ars Logica* I, Summulae II c. 10–12), the modes of common personal supposition characterized
by descent to singulars (NAA II §6), and second intentions (SP §IV; NAA VII).

Descents are stated semantically.  The disjunction or conjunction "this S, or that S, and so
on for every S" is a quantification over the supposita of S, as in Klima's expansion formulae.
For descent and ascent through *named* singulars, as actual copulative and disjunctive
propositions, and for induction, see `Thomistica.Inductio`.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-- The three kinds of supposition of a simple term. -/
inductive Suppositio
  /-- For the word itself: *homo est disyllabum*. -/
  | materialis
  /-- For the concept, the nature as it is in the mind: *homo est species*. -/
  | simplex
  /-- For the things that have the form signified: *homo currit*. -/
  | personalis
  deriving DecidableEq, Repr

/-- The simple term `a` taken in a given supposition. -/
def Trm.sumptus (a : ι) : Suppositio → Trm ι
  | .materialis => .materialis a
  | .simplex => .simplex a
  | .personalis => .atom a

variable (M : Model ι) (S P : Trm ι) (t : M.Time)

/-! ## Modes of common personal supposition -/

/-- **Determinate** supposition (subject of a particular affirmative): one may descend
disjunctively, "this S is P, or that S is P, …", and ascend from any one disjunct. -/
theorem suppositio_determinata :
    M.Verum (quidam S est P) t ↔ ∃ u, M.Supponit S t u ∧ M.TrueOf P t u := Iff.rfl

/-- The predicate of a particular affirmative also has determinate supposition:
"some S is this P, or some S is that P, …". -/
theorem suppositio_determinata_praedicati :
    M.Verum (quidam S est P) t ↔ ∃ p, M.Supponit P t p ∧ ∃ s, M.Supponit S t s ∧ s = p := by
  scholastice

/-- **Confused and distributive** supposition (subject of a universal affirmative):
one may descend copulatively, "this S is P, and that S is P, …". -/
theorem suppositio_distributiva :
    M.Verum (omnis S est P) t → ∀ u, M.Supponit S t u → M.TrueOf P t u := fun h => h.2

/-- The ascent needs the *constantia* of the subject. -/
theorem ascensus_copulativus (hS : ∃ u, M.Supponit S t u)
    (h : ∀ u, M.Supponit S t u → M.TrueOf P t u) : M.Verum (omnis S est P) t := ⟨hS, h⟩

/-- **Merely confused** supposition (predicate of a universal affirmative): one may descend
with a disjunct predicate, "every S is this P or that P or …". -/
theorem suppositio_confusa_tantum :
    M.Verum (omnis S est P) t → ∀ s, M.Supponit S t s → ∃ p, M.Supponit P t p ∧ s = p := by
  scholastice

/-- But not disjunctively: "every S is this P, or every S is that P, …" does not follow. -/
theorem confusa_tantum_non_determinata :
    ∃ (M : Model ι) (t : M.Time), M.Verum (omnis (.ens .rationis) est (.ens .rationis)) t ∧
      ¬ ∃ p, M.Supponit (.ens .rationis) t p ∧ ∀ s, M.Supponit (.ens .rationis) t s → s = p :=
  ⟨Model.entium Bool (fun _ => True) (fun _ => True) (fun _ => True) (fun _ h => h)
      (fun _ h => h), (),
    by simp [Model.Verum, Model.TrueOf, Model.Supponit, Model.entium]⟩

/-- Both terms of a universal negative are distributed: no suppositum of S is any
suppositum of P. -/
theorem suppositio_distributiva_negativae :
    M.Verum (nullus S est P) t ↔
      ∀ s, M.Supponit S t s → ∀ p, M.Supponit P t p → s ≠ p := by
  scholastice

/-- The predicate of a particular negative is distributed: "some S is not this P, and some S
is not that P, …" (NAA II §6, descent 3b). -/
theorem suppositio_distributiva_praedicati_O :
    M.Verum (quidam S non est P) t → ∀ p, M.Supponit P t p →
      ¬ ((∃ s, M.Supponit S t s) ∧ ∀ s, M.Supponit S t s → s = p) := by
  scholastice

/-! ## Second intentions -/

/-- `u` is a concept: what some simple term immediately signifies in some mind. -/
def Model.Conceptus (M : Model ι) (u : M.Thing) : Prop :=
  ∃ a m t, M.mind m ∧ M.concept a m t = some u

/-- A term of second intention (*species*, *genus*) is true only of concepts. -/
def Model.SecundaIntentio (M : Model ι) (P : Trm ι) : Prop :=
  ∀ t u, M.TrueOf P t u → M.Conceptus u

/-- A term in simple supposition stands only for concepts. -/
theorem simplex_supponit_pro_conceptu (a : ι) (u : M.Thing) :
    M.Supponit (.simplex a) t u → M.Conceptus u :=
  fun ⟨_, m, hm, hc⟩ => ⟨a, m, t, hm, hc⟩

/-- A second-intention predicate is truly denied of any subject that stands for no concept.
This is why "Socrates is a species" is false, whatever "Man is a species" says of the
concept of man (NAA VII §6). -/
theorem secunda_intentio_negatur (hP : M.SecundaIntentio P)
    (hS : ∀ u, M.Supponit S t u → ¬ M.Conceptus u) : M.Verum (nullus S est P) t := by
  unfold Model.SecundaIntentio at hP
  scholastice

end Thomistica
