import Thomistica.Syllogismus
import Thomistica.Vocabulum

/-
# How to discover the middle

John of St. Thomas, *Outlines of Formal Logic* III.9 (pp. 120–122).

"The term that is taken for the middle ought to be communicated and joined to the extremes or
separated from one of them …  The older logicians called the superior or equal predicate the
*consequent term*, because it followed from another; just as from *man* you infer *animal* …
The inferior predicate they called the *antecedent term* …  And they called the repugnant
predicate an *extraneous term*."

These three relations are defined here for a model at a time, and each of Poinsot's rules is
proved: a middle so related to the extremes yields the conclusion, in the mood he names.  The
proofs are the moods themselves.  It is then shown how far the rules can be turned round, so
that a true conclusion always has such a middle, and what goes wrong with a middle superior to
both extremes.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-- `B` is *consequent* on `A`, and `A` *antecedent* to `B`: every `A` is `B`. -/
def Model.Consequens (M : Model ι) (A B : Trm ι) (t : M.Time) : Prop :=
  M.Verum (omnis A est B) t

/-- `B` is *extraneous*, or repugnant, to `A`: no `A` is `B`. -/
def Model.Extraneus (M : Model ι) (A B : Trm ι) (t : M.Time) : Prop :=
  M.Verum (nullus A est B) t

namespace Inventio

private theorem ex_duabus {φ ψ χ : Prp ι} (h : [φ, ψ] ⊨ χ) (M : Model ι) (t : M.Time)
    (h₁ : M.Verum φ t) (h₂ : M.Verum ψ t) : M.Verum χ t := by
  refine h M t fun γ hγ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl <;> assumption

variable (𝔐 : Model ι) (t : 𝔐.Time) (S M P : Trm ι)

/-! ## The universal affirmative

"Which is only concluded to in *Barbara*: you will take as middle some term consequent on the
subject, but antecedent or inferior to the predicate." -/

theorem universalis_affirmativa (h₁ : 𝔐.Consequens S M t) (h₂ : 𝔐.Consequens M P t) :
    𝔐.Verum (omnis S est P) t := ex_duabus (Barbara S M P) 𝔐 t h₂ h₁

/-! ## The universal negative

"You take as middle that term which follows on the subject and is repugnant to the predicate.
And this holds for *Celarent* and for *Cesare*.  But in *Camestres*, where the minor is
negative, you ought conversely to look for a middle that is repugnant to the subject and
follows on the predicate." -/

theorem universalis_negativa_Celarent (h₁ : 𝔐.Consequens S M t) (h₂ : 𝔐.Extraneus M P t) :
    𝔐.Verum (nullus S est P) t := ex_duabus (Celarent S M P) 𝔐 t h₂ h₁

/-- The same middle, with the repugnance taken from the side of the predicate. -/
theorem universalis_negativa_Cesare (h₁ : 𝔐.Consequens S M t) (h₂ : 𝔐.Extraneus P M t) :
    𝔐.Verum (nullus S est P) t := ex_duabus (Cesare S M P) 𝔐 t h₂ h₁

theorem universalis_negativa_Camestres (h₁ : 𝔐.Extraneus S M t) (h₂ : 𝔐.Consequens P M t) :
    𝔐.Verum (nullus S est P) t := ex_duabus (Camestres S M P) 𝔐 t h₂ h₁

/-! ## The particular affirmative

"In the first figure, as in *Darii*, a fitting middle will be a term that follows on the
subject and antecedes the predicate …  In the third figure (for in the second a particular
affirmative is not inferred), as in *Darapti* or *Disamis*, a term that antecedes, i.e. one
inferior to the predicate and the subject." -/

/-- It is enough for *Darii* that the middle follow on *some* of the subject. -/
theorem particularis_affirmativa_Darii (h₁ : 𝔐.Verum (quidam S est M) t)
    (h₂ : 𝔐.Consequens M P t) : 𝔐.Verum (quidam S est P) t :=
  ex_duabus (Darii S M P) 𝔐 t h₂ h₁

theorem particularis_affirmativa_Darapti (h₁ : 𝔐.Consequens M S t) (h₂ : 𝔐.Consequens M P t) :
    𝔐.Verum (quidam S est P) t := ex_duabus (Darapti S M P) 𝔐 t h₂ h₁

/-! ## The particular negative

"If the inference is in the first figure, take as the middle that term which follows on the
subject and is repugnant to the predicate …  *rational*, which is consequent to *some animal*
and repugnant to *horse*." -/

theorem particularis_negativa_Ferio (h₁ : 𝔐.Verum (quidam S est M) t)
    (h₂ : 𝔐.Extraneus M P t) : 𝔐.Verum (quidam S non est P) t :=
  ex_duabus (Ferio S M P) 𝔐 t h₂ h₁

/-- "In the second figure, in the third mode, which is *Festino*, let the same middle be taken
as in the first figure." -/
theorem particularis_negativa_Festino (h₁ : 𝔐.Verum (quidam S est M) t)
    (h₂ : 𝔐.Extraneus P M t) : 𝔐.Verum (quidam S non est P) t :=
  ex_duabus (Festino S M P) 𝔐 t h₂ h₁

/-- "While in *Baroco* let a middle be taken that is extraneous to the subject and consequent
on the predicate": *insensible*, for *some animal is not a stone*.  It is enough that some of
the subject lack it. -/
theorem particularis_negativa_Baroco (h₁ : 𝔐.Verum (quidam S non est M) t)
    (h₂ : 𝔐.Consequens P M t) : 𝔐.Verum (quidam S non est P) t :=
  ex_duabus (Baroco S M P) 𝔐 t h₂ h₁

/-- "In the third figure, take as middle that term which is the antecedent, i.e. inferior to
the subject and extraneous, or repugnant, to the predicate": *Felapton*. -/
theorem particularis_negativa_Felapton (h₁ : 𝔐.Consequens M S t) (h₂ : 𝔐.Extraneus M P t) :
    𝔐.Verum (quidam S non est P) t := ex_duabus (Felapton S M P) 𝔐 t h₂ h₁

/-! ## That a middle can always be found

The rules say what middle suffices.  Conversely, where the conclusion is true a middle of the
kind described exists.  These witnesses are the trivial ones that logic alone supplies, the
subject itself or the two extremes joined; the art is to find one better known than the
conclusion, and that is not a matter of form. -/

/-- A universal affirmative is true just when some term is consequent on the subject and
antecedent to the predicate. -/
theorem universalis_affirmativa_iff :
    𝔐.Verum (omnis S est P) t ↔ ∃ M, 𝔐.Consequens S M t ∧ 𝔐.Consequens M P t :=
  ⟨fun h => ⟨S, ⟨h.1, fun _ hu => hu⟩, h⟩,
    fun ⟨M, h₁, h₂⟩ => universalis_affirmativa 𝔐 t S M P h₁ h₂⟩

/-- A particular affirmative is true just when some term is antecedent to both extremes. -/
theorem particularis_affirmativa_iff :
    𝔐.Verum (quidam S est P) t ↔ ∃ M, 𝔐.Consequens M S t ∧ 𝔐.Consequens M P t := by
  refine ⟨fun ⟨u, hS, hP⟩ => ⟨.et S P, ⟨⟨u, hS, hP⟩, fun _ h => h.1⟩, ⟨u, hS, hP⟩, fun _ h => h.2⟩,
    fun ⟨M, h₁, h₂⟩ => particularis_affirmativa_Darapti 𝔐 t S M P h₁ h₂⟩

/-- A universal negative whose subject is not empty is true just when some term follows on the
subject and is repugnant to the predicate. -/
theorem universalis_negativa_iff (hS : 𝔐.Verum (quidam S est S) t) :
    𝔐.Verum (nullus S est P) t ↔ ∃ M, 𝔐.Consequens S M t ∧ 𝔐.Extraneus M P t := by
  obtain ⟨u, hu, -⟩ := hS
  exact ⟨fun h => ⟨S, ⟨⟨u, hu⟩, fun _ h => h⟩, h⟩,
    fun ⟨M, h₁, h₂⟩ => universalis_negativa_Celarent 𝔐 t S M P h₁ h₂⟩

/-- A particular negative whose subject is not empty is true just when some term is inferior to
the subject and repugnant to the predicate. -/
theorem particularis_negativa_iff (hS : 𝔐.Verum (quidam S est S) t) :
    𝔐.Verum (quidam S non est P) t ↔ ∃ M, 𝔐.Consequens M S t ∧ 𝔐.Extraneus M P t := by
  refine ⟨fun h => ?_, fun ⟨M, h₁, h₂⟩ => particularis_negativa_Felapton 𝔐 t S M P h₁ h₂⟩
  refine Classical.byContradiction fun hn => h ⟨⟨hS.choose, hS.choose_spec.1⟩, fun u hu => ?_⟩
  refine Classical.byContradiction fun hP => hn ⟨.et S (.aliud P), ⟨⟨u, hu, hP⟩, fun _ h => h.1⟩, ?_⟩
  rintro ⟨v, ⟨-, hv⟩, hv'⟩
  exact hv hv'

/-- With an empty subject the negatives are true and yet no such middle exists, since nothing
follows on, or is inferior to, an empty term. -/
theorem subiecto_vacuo_nullum_medium (h : 𝔐.Vacuus S t) :
    𝔐.Verum (nullus S est P) t ∧ ¬ ∃ M, 𝔐.Consequens S M t ∧ 𝔐.Extraneus M P t :=
  ⟨fun ⟨u, hu, _⟩ => h ⟨u, hu⟩, fun ⟨_, h₁, _⟩ => h h₁.1⟩

/-! ## A middle that will not serve

A term superior to both extremes joins nothing: it is the undistributed middle. -/

theorem medium_superius_utrique :
    ¬ ∀ (𝔐 : Model ι) (t : 𝔐.Time) (S M P : Trm ι),
        𝔐.Consequens S M t → 𝔐.Consequens P M t → 𝔐.Verum (omnis S est P) t := by
  intro h
  refine medium_non_distributum (ι := ι) fun S M P 𝔐 t hΓ => ?_
  exact h 𝔐 t S M P (hΓ _ (by simp)) (hΓ _ (by simp))

/-! ## Poinsot's examples -/

vocabulum Res := homo, animal, risibilis, rationalis, lapis, insensibilis, substantia,
  sensibilis, equus

/-- "*Every risible being is an animal, Every man is risible, Therefore every man is an
animal.*" -/
example : [omnis risibilis est animal, omnis homo est risibilis] ⊨ omnis homo est animal :=
  Barbara _ _ _

/-- "To conclude that no man is a stone, a good middle in *Celarent* and in *Cesare* is
*rational* or *risible*." -/
example : [nullus rationalis est lapis, omnis homo est rationalis] ⊨ nullus homo est lapis :=
  Celarent _ _ _

/-- "But in *Camestres* is *insensible*, which fits *stone* and is repugnant to *man*." -/
example : [omnis lapis est insensibilis, nullus homo est insensibilis] ⊨ nullus homo est lapis :=
  Camestres _ _ _

/-- "To infer that some animal is a substance, a fitting middle is *sensible*." -/
example : [omnis sensibilis est substantia, quidam animal est sensibilis] ⊨
    quidam animal est substantia := Darii _ _ _

/-- "*Man*, when you infer that some animal is a substance because man is an animal and is a
substance." -/
example : [omnis homo est substantia, omnis homo est animal] ⊨ quidam animal est substantia :=
  Darapti _ _ _

/-- "*No man is a stone, Some animal is a man.*" -/
example : [nullus homo est lapis, quidam animal est homo] ⊨ quidam animal non est lapis :=
  Ferio _ _ _

/-- "*No rational thing is a horse, Some animal is rational.*" -/
example : [nullus rationalis est equus, quidam animal est rationalis] ⊨
    quidam animal non est equus := Ferio _ _ _

/-- "Take as the middle *insensible*, which is repugnant to *animal* and follows on *stone*." -/
example : [omnis lapis est insensibilis, quidam animal non est insensibilis] ⊨
    quidam animal non est lapis := Baroco _ _ _

/-- "Take *rational*, which is inferior to *animal* and repugnant to *stone*." -/
example : [nullus rationalis est lapis, omnis rationalis est animal] ⊨
    quidam animal non est lapis := Felapton _ _ _

end Inventio

end Thomistica
