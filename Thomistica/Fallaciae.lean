import Thomistica.Appellatio
import Thomistica.Consequentia
import Thomistica.Modalia
import Thomistica.Relativa
import Thomistica.SecundumQuid

/-
# Fallacies

John of St. Thomas, *Outlines of Formal Logic* III.14 (pp. 134–136).

"Nearly everything that pertains to fallacies was explained by treating the defects of
syllogism; for a fallacy is a defect of consequence.  Wherefore here we shall only indicate how
the fallacies are reduced to those defects."

This file follows that plan.  For each of the thirteen fallacies it gives the defect it is
reduced to, as a theorem here or by pointing to one already proved, with a countermodel where
the fallacy is an invalid form.  Three are not defects of form at all, and that is said of
each: accent and figure of diction, as far as they turn on the sound or grammar of words;
begging the question, which is formally valid; and false cause, which concerns what is taken
as the reason.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Fallacies relative to diction

"All fallacies taking place relative to diction we reduce to equivocation, and there are six
kinds." -/

/-! ### 1. Equivocation

"If I inferred from the term *dog* that what applies to the animal applies to the star."  One
word, two terms: the syllogism has four terms (p. 130: "*Every dog is a barker, Some star is a
dog, Therefore some star is a barker*"). -/

/-- Two simple terms are equivocal when they are one word and do not signify the same. -/
def Model.Aequivoca (M : Model ι) (a b : ι) : Prop :=
  M.word a = M.word b ∧ M.word a ≠ none ∧ ¬ M.Synonyma a b

/-- With the middle taken in two ways there is no syllogism. -/
theorem medium_aequivocum :
    ¬ ∀ S M₁ M₂ P : Trm ι, [omnis M₁ est P, omnis S est M₂] ⊨ omnis S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.ens .realis) (.ens .primarius) (.ens .realis) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- Taken in one way, it is Barbara. -/
theorem medium_univocum (S M P : Trm ι) : [omnis M est P, omnis S est M] ⊨ omnis S est P := by
  scholastice

namespace Fallaciae

vocabulum Canis := canisAnimal, canisSidus, latrabilis, sidus

/-- A dog (`true`) and the dog-star (`false`).  The two terms `canisAnimal` and `canisSidus`
are one word. -/
private def caelumEtTerra : Model Canis where
  Thing := Bool
  Time := Unit
  before _ _ := False
  actual _ _ := True
  real _ _ := True
  subsistent _ _ := True
  real_actual _ := trivial
  subsistent_real _ := trivial
  sg a u _ :=
    match a, u with
    | .canisAnimal, true => some true
    | .latrabilis, true => some true
    | .canisSidus, false => some false
    | .sidus, false => some false
    | _, _ => none
  esse u _ := some u
  esse_actual := by simp
  mind _ := False
  concept _ _ _ := none
  word a :=
    match a with
    | .canisAnimal => some true
    | .canisSidus => some true
    | _ => none

/-- The word is equivocal in this model. -/
theorem canis_aequivocum : caelumEtTerra.Aequivoca .canisAnimal .canisSidus := by
  refine ⟨rfl, by simp [caelumEtTerra], fun h => ?_⟩
  have := congrFun (congrFun h true) ()
  simp [caelumEtTerra] at this

/-- *Omnis canis est latrabilis, quoddam sidus est canis, ergo quoddam sidus est latrabile*:
both premises true, the conclusion false. -/
theorem canis_paralogismus :
    ¬ [omnis canisAnimal est latrabilis, quidam sidus est canisSidus] ⊨
        quidam sidus est latrabilis := by
  refine non_sequitur caelumEtTerra () ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨⟨true, true, rfl, trivial⟩, ?_⟩, false, ⟨false, rfl, trivial⟩, false, rfl, trivial⟩
    rintro u ⟨f, hf, -⟩
    cases u <;> simp [caelumEtTerra] at hf
    exact ⟨true, rfl, trivial⟩
  · rintro ⟨u, ⟨f, hf, -⟩, ⟨g, hg, -⟩⟩
    cases u <;> simp [caelumEtTerra] at hf hg

end Fallaciae

/-! ### 2. Diversity of accent, 3. Form of diction

Accent (*pendĕre*, *pendēre*) is two words mistaken for one, and so is the same defect as
equivocation: `medium_aequivocum`.

Form of diction is "the similarity of word or meaning with another word".  As far as it is a
matter of grammatical form (*alba* said of a man) it lies outside this semantics.  The case
where "a *what* signifying essence is changed into *this thing*" is the change of supposition
from simple to personal: `Exempla.socrates_non_est_species`, and `secunda_intentio_negatur` in
`Thomistica.Suppositio`. -/

/-! ### 4. Amphibology

Amphibology "renders doubtful the acceptance of a sentence".  One sentence, two orders of
resolution: *omnis homo diligit quendam hominem* and *quendam hominem omnis homo diligit*. -/

/-- From the reading with the object determinate, the reading with it confused follows. -/
theorem amphibologia_ab_una_parte (M : Model ι) (V : M.Verbum) (S O : Trm ι) (t : M.Time)
    (hS : ∃ u, M.TrueOf S t u) (h : M.QuendamOmnis V S O t) : M.OmnisQuendam V S O t := by
  obtain ⟨v, hv, hV⟩ := h
  exact ⟨hS, fun u hu => ⟨v, hv, hV u hu⟩⟩

/-- But not the other way: the two readings are not one proposition. -/
theorem amphibologia :
    ∃ (M : Model ι) (V : M.Verbum) (t : M.Time),
      M.OmnisQuendam V (.ens .realis) (.ens .realis) t ∧
        ¬ M.QuendamOmnis V (.ens .realis) (.ens .realis) t := by
  obtain ⟨M, V, t, h, hn⟩ := reciprocum_non_resolvitur_ante_antecedens (ι := ι)
  exact ⟨M, V, t, se_ad_quendam M V _ t h, hn⟩

/-! ### 5. Composition, 6. Division

"When the composite sense is changed into the divided or conversely." -/

/-- The fallacy of composition: true in the divided sense, false in the composite.  *Sedentem
possibile est stare.*  This is `fallacia_compositionis` of `Thomistica.Ampliatio`. -/
theorem fallacia_compositionis' (a : ι) :
    ¬ [quidam (.atom a) est (.possibile non-(.atom a))] ⊨
        .possibile (quidam (.atom a) est non-(.atom a)) := fallacia_compositionis a

/-- The fallacy of division: true in the composite sense, false in the divided.  It is
necessary that whoever sits, sits; it does not follow that the one sitting sits necessarily. -/
theorem fallacia_divisionis (a : ι) :
    ¬ [.necesse (omnis (.atom a) est (.atom a))] ⊨ omnis (.atom a) est (Trm.atom a).necessario :=
  composita_non_infert_divisam a

/-! ## Fallacies relative to the thing signified

"Fallacies not relative to diction but relative to the thing signified are reduced to the
other defects given above.  And there are seven." -/

/-! ### 7. Accident

"The fallacy of accident is just about the same as change of appellation … *I know the one
coming, Peter is the one coming, Therefore I know Peter*." -/

/-- The fallacy of accident, in Poinsot's own example. -/
theorem fallacia_accidentis :
    ¬ [quidam Cognitio.veniens est (.appellans Cognitio.cognitum .veniens),
        omnis Cognitio.veniens est Cognitio.petrus] ⊨
        quidam Cognitio.petrus est (.appellans Cognitio.cognitum .petrus) :=
  Cognitio.cognosco_venientem

/-! ### 8. From the qualified to the unqualified

"Reduced to the one from the undistributed to the distributed, or from the not-broad to the
broad …  *An Ethiopian is white as to teeth, Therefore he is unqualifiedly white*." -/

/-- White in respect of his teeth is not white: the predicate is said of the part signified,
not of the man.  (`a` is "toothed", `b` is "white".) -/
theorem albus_secundum_dentes [DecidableEq ι] (a b : ι) (h : a ≠ b) :
    ¬ [quidam (.atom a) est (.appellans (.atom b) a)] ⊨ quidam (.atom a) est (.atom b) :=
  magnus_logicus_non_magnus a b h

/-- The general form: a diminishing determination does not give the predicate *simpliciter*.
See `Thomistica.SecundumQuid`. -/
theorem a_dicto_secundum_quid :
    ∃ M : Model ι, M.Deminuens (.ens .rationis) (.ens .realis) := rationis_deminuens

/-- Poinsot's first reduction: from the undistributed to the distributed. -/
theorem ab_indistributo_ad_distributum :
    ¬ ∀ S P : Trm ι, [quidam S est P] ⊨ omnis S est P := materialis_non_formalis.2

/-! ### 9. Ignoring the issue

"Reduced to a defect of opposition, because some things appear to be opposed and are not,
since the laws of opposition are not kept.  *The house is closed at night and not closed in the
daytime, Therefore the house is closed and not closed*." -/

/-- A proposition with its contradictory is impossible. -/
theorem contradictio_impossibilis (φ : Prp ι) : ¬ Possibilis (.et φ (.neg φ)) := by
  rintro ⟨M, t, h⟩
  exact h.2 h.1

/-- But affirmation and negation for different times are not opposed: it was so, and is not. -/
theorem ignoratio_elenchi :
    ∃ φ : Prp ι, Possibilis (.et (.olim φ) (.neg φ)) := by
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun t t' => t = false ∧ t' = true
      actual := fun t _ => t = false, real := fun t _ => t = false, subsistent := fun _ _ => False
      real_actual := fun h => h, subsistent_real := fun h => h.elim
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine ⟨quidam (.ens .realis) est (.ens .realis), M, true, ?_⟩
  simp [Model.Verum, Model.TrueOf, M]

/-- So the apparent contradiction is not inferred. -/
theorem ignoratio_elenchi_non_sequitur :
    ¬ ∀ φ : Prp ι, [.olim φ, .neg φ] ⊨ .et φ (.neg φ) := by
  intro h
  obtain ⟨φ, M, t, hM⟩ := ignoratio_elenchi (ι := ι)
  exact contradictio_impossibilis φ ⟨M, t, h φ M t (by
    intro γ hγ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl
    · exact hM.1
    · exact hM.2)⟩

/-! ### 10. Begging the question

"Had when you suppose or assume what you ought to have proved.  If you wished to prove that
Socrates is the father of Plato and assumed as the middle, that Plato is the son of Socrates."

This is not a defect of consequence: the consequence is good.  The defect is in the proof,
whose premise is no better known than its conclusion. -/

/-- Two propositions are equipollent when each follows from the other. -/
def Aequipollentes (φ ψ : Prp ι) : Prop := [φ] ⊨ ψ ∧ [ψ] ⊨ φ

/-- An argument begs the question when one of its premises is equipollent to the conclusion. -/
def PetitioPrincipii (Γ : List (Prp ι)) (φ : Prp ι) : Prop := ∃ γ ∈ Γ, Aequipollentes γ φ

/-- Every such argument is formally valid, so validity is no defence against the charge. -/
theorem petitio_valet {Γ : List (Prp ι)} {φ : Prp ι} (h : PetitioPrincipii Γ φ) : Γ ⊨ φ := by
  obtain ⟨γ, hγ, h₁, -⟩ := h
  exact fun M t hΓ => h₁ M t (by simpa using hΓ γ hγ)

/-- An instance: to prove a universal negative from its simple converse. -/
theorem petitio_per_conversionem (S P : Trm ι) :
    PetitioPrincipii [nullus P est S] (nullus S est P) :=
  ⟨nullus P est S, List.mem_cons_self, by scholastice, by scholastice⟩

/-! ### 11. The consequent

"Arises from the neglect of this rule: *Whatever follows the consequent of a valid consequence,
follows its antecedent*." -/

/-- "*If one is a thief, he roves at night, But you rove at night, Therefore you are a thief*":
positing the consequent.  This is `a_positione_consequentis_non_valet`. -/
theorem fallacia_consequentis :
    ¬ ∀ φ ψ : Prp ι, [.si φ ψ, ψ] ⊨ φ := a_positione_consequentis_non_valet

/-- "Or arguing from the opposite of the consequent" taken the wrong way, by removing the
antecedent. -/
theorem a_destructione_antecedentis_non_valet :
    ¬ ∀ φ ψ : Prp ι, [.si φ ψ, .neg φ] ⊨ .neg ψ := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => False)
    (fun _ h => h) (fun _ h => h.elim)) () ?_ ?_
      (h (quidam (.ens .primarius) est (.ens .primarius))
        (quidam (.ens .realis) est (.ens .realis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- "*Everything generated has a principle, But the soul is not generated, Therefore it does
not have a principle*": the same fallacy in categorical form, with the major term distributed
in the conclusion and not in the premise. -/
theorem fallacia_consequentis_categorica :
    ¬ ∀ G P S : Trm ι, [omnis G est P, nullus S est G] ⊨ nullus S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.ens .primarius) (.ens .realis) (.aliud (.ens .primarius))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-! ### 12. False cause

"Takes place when you take as middle what is not truly a middle nor a cause joining the
predicate to the subject, although it seems to be a cause."

What is or is not truly a cause is a matter of the terms, and Poinsot's example (*death and
life are contraries*; they are privatives) turns on that.  What form can show is the case
Aristotle has in view in the *Elenchi*: in a reduction to the impossible, a premise is blamed
for an impossibility that follows without it. -/

/-- If the other premises are already impossible, then any premise whatever can be "refuted"
by reduction, and so can its contradictory.  The reduction has not shown it to be the cause. -/
theorem non_causa_ut_causa {Γ : List (Prp ι)} (φ : Prp ι) (h : Γ ⊨ .neg .verum) :
    (φ :: Γ) ⊨ .neg .verum ∧ (.neg φ :: Γ) ⊨ .neg .verum :=
  ⟨praemissa_addita φ h, praemissa_addita (.neg φ) h⟩

/-! ### 13. Several questions as one

"*Is not an Ethiopian a white man?*  If you give a single affirmative answer, the inference
against you is: *Therefore he is white*.  If you answer negatively, the inference is:
*Therefore he is not a man*.  And therefore the question ought to be distinguished: that he is
a man but not white." -/

/-- The affirmative answer does commit one to each part. -/
theorem plures_interrogationes_affirmata (S H W : Trm ι) :
    [omnis S est (.et H W)] ⊨ omnis S est W := by scholastice

/-- The negative answer does not deny each part: from "no S is a white man" it does not follow
that no S is a man. -/
theorem plures_interrogationes_negata :
    ¬ ∀ S H W : Trm ι, [nullus S est (.et H W)] ⊨ nullus S est H := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () ?_ ?_
      (h (.ens .realis) (.ens .realis) (.aliud (.ens .rationis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- The distinguished answer is consistent: a man, and not white. -/
theorem plures_interrogationes_distincta :
    ∃ S H W : Trm ι, Possibilis (.et (omnis S est H) (nullus S est W)) :=
  ⟨.ens .realis, .ens .realis, .aliud (.ens .rationis),
    Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True) (fun _ h => h)
      (fun _ h => h), (), by simp [Model.Verum, Model.TrueOf, Model.entium]⟩

end Thomistica
