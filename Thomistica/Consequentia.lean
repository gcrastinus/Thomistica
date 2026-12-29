import Thomistica.Syllogismus
import Thomistica.Exemplar

/-
# The rules of consequence

John of St. Thomas, *Outlines of Formal Logic* III.1 (division of consequence), III.11 (the
principles that found valid consequence), III.12 (the source of invalid consequence), II.23
(arguing from hypotheticals), II.14 and III.13 (ampliation and restriction).

Poinsot's rules are rules *about* consequences, so they are stated here as theorems about the
relation `Γ ⊨ φ` itself, and where it matters also about material consequence in a model
(`M.Sequitur`) and consequence *ut nunc* (`M.SequiturUtNunc`).
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## The division of consequence (III.1, pp. 103–104)

"*Formal* is that which is good in any matter and terms having the same form.  *Material* is
that which is good solely because of some matter."  The three grades are `Sequitur`,
`Model.Sequitur` and `Model.SequiturUtNunc` of `Basic`. -/

/-- "Formal consequence that is good once, is always good": it holds in every matter. -/
theorem formalis_in_omni_materia {Γ : List (Prp ι)} {φ : Prp ι} (h : Γ ⊨ φ) (M : Model ι) :
    M.Sequitur Γ φ := h.materialis M

/-- What is good *simpliciter* in a matter is good as of now. -/
theorem simpliciter_ad_ut_nunc {M : Model ι} {Γ : List (Prp ι)} {φ : Prp ι}
    (h : M.Sequitur Γ φ) (t : M.Time) : M.SequiturUtNunc t Γ φ := h.utNunc t

/-- A consequence can be good in some matter without being formal.  "*Some man is rational,
therefore every man is rational*: this consequence is valid in this matter … but it is not
valid on the strength of form."  Here the matter is a model in which the predicate is
necessary to its subject. -/
theorem materialis_non_formalis :
    (∃ M : Model ι, M.Sequitur [quidam (.ens .realis) est (.ens .rationis)]
        (omnis (.ens .realis) est (.ens .rationis))) ∧
    ¬ ∀ S P : Trm ι, [quidam S est P] ⊨ omnis S est P := by
  constructor
  · refine ⟨Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ h => h) (fun _ h => h), ?_⟩
    intro t
    simp [Model.Verum, Model.TrueOf, Model.entium]
  · intro h
    refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
      (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_ (h (.ens .realis) (.ens .primarius)) <;>
      simp [Model.Verum, Model.TrueOf, Model.entium]

/-! ## The most universal principle (III.11, p. 125)

"There cannot be in valid consequence a true antecedent and a false consequent, but if the
antecedent is true, so also is the consequent." -/

/-- Rule 1: if the antecedent is true, so is the consequent. -/
theorem ex_vero_verum {Γ : List (Prp ι)} {φ : Prp ι} (h : Γ ⊨ φ) (M : Model ι) (t : M.Time)
    (hΓ : ∀ γ ∈ Γ, M.Verum γ t) : M.Verum φ t := h M t hΓ

/-- Rule 1, conversely: if the consequent is false, the antecedent is false too. -/
theorem ex_falso_consequente {Γ : List (Prp ι)} {φ : Prp ι} (h : Γ ⊨ φ) (M : Model ι)
    (t : M.Time) (hφ : ¬ M.Verum φ t) : ∃ γ ∈ Γ, ¬ M.Verum γ t := by
  apply Classical.byContradiction
  intro hn
  exact hφ (h M t fun γ hγ => Classical.byContradiction fun hc => hn ⟨γ, hγ, hc⟩)

/-- The single source of invalid consequence (III.12, p. 127): "Whenever the antecedent can be
true and the consequent false, the consequence is invalid."  This is how every countermodel in
the library is used; and conversely an invalid consequence always has such a case. -/
theorem consequentia_mala_iff (Γ : List (Prp ι)) (φ : Prp ι) :
    ¬ Γ ⊨ φ ↔ ∃ (M : Model ι) (t : M.Time), (∀ γ ∈ Γ, M.Verum γ t) ∧ ¬ M.Verum φ t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun M t hΓ => Classical.byContradiction fun hc => hn ⟨M, t, hΓ, hc⟩
  · rintro ⟨M, t, hΓ, hφ⟩
    exact non_sequitur M t hΓ hφ

/-! ## Rules 2 and 3: the modes follow the consequence (p. 126) -/

/-- Rule 2: "If the antecedent is possible, the consequent also is possible." -/
theorem ex_possibili_possibile {φ ψ : Prp ι} (h : [φ] ⊨ ψ) :
    [.possibile φ] ⊨ .possibile ψ := by
  intro M t hΓ
  obtain ⟨t', ht'⟩ : M.Verum (.possibile φ) t := hΓ _ (by simp)
  exact ⟨t', h M t' (by simpa using ht')⟩

/-- Rule 2, contrariwise: "if the consequent is impossible, the antecedent is also." -/
theorem ex_impossibili_consequente {φ ψ : Prp ι} (h : [φ] ⊨ ψ) :
    [.neg (.possibile ψ)] ⊨ .neg (.possibile φ) := by
  intro M t hΓ
  have hψ : M.Verum (.neg (.possibile ψ)) t := hΓ _ (by simp)
  rintro ⟨t', ht'⟩
  exact hψ ⟨t', h M t' (by simpa using ht')⟩

/-- Rule 3: "If the antecedent is necessary, the consequent also is necessary." -/
theorem ex_necessario_necessarium {φ ψ : Prp ι} (h : [φ] ⊨ ψ) :
    [.necesse φ] ⊨ .necesse ψ := by
  intro M t hΓ
  have hφ : M.Verum (.necesse φ) t := hΓ _ (by simp)
  simp only [Prp.necesse, Model.Verum, not_exists, Classical.not_not] at hφ ⊢
  exact fun t' => h M t' (by simpa using hφ t')

/-- Rule 3, on the contrary: "if the consequent is contingent, so is the antecedent": what can
fail to be true does not follow from what cannot. -/
theorem ex_contingenti_consequente {φ ψ : Prp ι} (h : [φ] ⊨ ψ) :
    [.neg (.necesse ψ)] ⊨ .neg (.necesse φ) := by
  intro M t hΓ
  have hψ : M.Verum (.neg (.necesse ψ)) t := hΓ _ (by simp)
  intro hφ
  exact hψ (ex_necessario_necessarium h M t (by simpa using hφ))

/-- Rules 2 and 3 hold of material consequence *simpliciter* as well. -/
theorem Model.Sequitur.possibile {M : Model ι} {φ ψ : Prp ι} (h : M.Sequitur [φ] ψ) :
    M.Sequitur [.possibile φ] (.possibile ψ) := by
  intro t hΓ
  obtain ⟨t', ht'⟩ : M.Verum (.possibile φ) t := hΓ _ (by simp)
  exact ⟨t', h t' (by simpa using ht')⟩

/-- But they fail of consequence *ut nunc*, which is why that grade is the weakest: as of now
"what exists is subsistent" may hold, where it is possible for something to exist and yet
impossible, in that matter, for it to subsist. -/
theorem ut_nunc_non_servat_modum :
    ∃ (M : Model ι) (t : M.Time) (φ ψ : Prp ι),
      M.SequiturUtNunc t [φ] ψ ∧ ¬ M.SequiturUtNunc t [.possibile φ] (.possibile ψ) := by
  -- Two indices.  At `true` nothing exists; at `false` something exists and nothing subsists.
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun _ _ => False
      actual := fun t _ => t = false, real := fun t _ => t = false, subsistent := fun _ _ => False
      real_actual := fun h => h, subsistent_real := fun h => h.elim
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine ⟨M, true, quidam (.ens .realis) est (.ens .realis),
    quidam (.ens .primarius) est (.ens .primarius), ?_, ?_⟩ <;>
    simp [Model.SequiturUtNunc, Model.Verum, Model.TrueOf, M]

/-! ## Two other helpful rules (pp. 126–127) -/

/-- "Whatever follows the consequent by valid consequence, follows from its antecedent …
consequence is valid from first to last" (*a primo ad ultimum*). -/
theorem a_primo_ad_ultimum {Γ : List (Prp ι)} {φ ψ : Prp ι} (h₁ : Γ ⊨ φ) (h₂ : [φ] ⊨ ψ) :
    Γ ⊨ ψ := fun M t hΓ => h₂ M t (by simpa using h₁ M t hΓ)

/-- The same with further premises standing: a conclusion once drawn may be used as a premise. -/
theorem a_primo_ad_ultimum' {Γ : List (Prp ι)} {φ ψ : Prp ι} (h₁ : Γ ⊨ φ) (h₂ : (φ :: Γ) ⊨ ψ) :
    Γ ⊨ ψ := fun M t hΓ => h₂ M t (by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact h₁ M t hΓ
      · exact hΓ γ hγ)

/-- "Whatever is repugnant to the consequent by valid consequence, is repugnant to the
antecedent too … if the consequent follows from the antecedent, the opposite of the antecedent
follows from the opposite of the consequent." -/
theorem ex_opposito_consequentis {φ ψ : Prp ι} (h : [φ] ⊨ ψ) : [.neg ψ] ⊨ .neg φ := by
  intro M t hΓ
  have hψ : M.Verum (.neg ψ) t := hΓ _ (by simp)
  exact fun hφ => hψ (h M t (by simpa using hφ))

/-- The same rule with the other premises kept.  "We use this rule in the reduction *per
impossibile* of syllogisms": from the contradictory of the conclusion with one premise, the
contradictory of the other premise. -/
theorem per_impossibile {Γ : List (Prp ι)} {φ ψ : Prp ι} (h : (φ :: Γ) ⊨ ψ) :
    (.neg ψ :: Γ) ⊨ .neg φ := by
  intro M t hΓ
  have hψ : M.Verum (.neg ψ) t := hΓ _ (by simp)
  refine fun hφ => hψ (h M t ?_)
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | hγ
  · exact hφ
  · exact hΓ γ (List.mem_cons_of_mem _ hγ)

/-- The particular negative is the contradictory of the universal affirmative, so the two may
be exchanged in a consequence. -/
theorem O_iff_neg_A (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (quidam S non est P) t ↔ M.Verum (.neg (omnis S est P)) t := Iff.rfl

/-- Baroco reduced *per impossibile* to Barbara, by the rule alone.  If *omnis P est M* and
*quidam S non est M*, then *quidam S non est P*: for were every S a P, by Barbara every S
would be an M. -/
theorem Baroco_per_impossibile (S M P : Trm ι) :
    [quidam S non est M, omnis P est M] ⊨ quidam S non est P := by
  have barbara : [omnis S est P, omnis P est M] ⊨ omnis S est M := by
    intro N t h
    exact Barbara S P M N t (by
      intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl <;> exact h _ (by simp))
  intro N t h
  refine per_impossibile barbara N t ?_
  intro γ hγ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl
  · exact h (quidam S non est M) (by simp)
  · exact h _ (by simp)

/-! ## Other common rules

These are not stated in the chapters cited but are received among the scholastics and follow
from the principle above. -/

/-- Adding a premise does not spoil a consequence. -/
theorem praemissa_addita {Γ : List (Prp ι)} {φ : Prp ι} (γ : Prp ι) (h : Γ ⊨ φ) :
    (γ :: Γ) ⊨ φ := fun M t hΓ => h M t fun δ hδ => hΓ δ (List.mem_cons_of_mem _ hδ)

/-- *Ex contradictoriis quodlibet*: from a proposition with its contradictory anything follows,
since the antecedent cannot be true. -/
theorem ex_contradictoriis_quodlibet (φ ψ : Prp ι) : [φ, .neg φ] ⊨ ψ := by scholastice

/-- *Necessarium ad quodlibet sequitur*: what is formally valid follows from anything. -/
theorem necessarium_ad_quodlibet {φ : Prp ι} (h : Valida φ) (Γ : List (Prp ι)) : Γ ⊨ φ :=
  fun M t _ => h M t

/-! ## Arguing from hypotheticals (II.23, pp. 96–98)

The conditional of `Basic` is the "inferential conditional" Poinsot takes as the strict sense:
`si φ ψ` is true when ψ is true at every index at which φ is. -/

/-- "A valid consequence is sufficient" for the truth of a conditional. -/
theorem consequentia_ad_condicionalem {φ ψ : Prp ι} (h : [φ] ⊨ ψ) : Valida (.si φ ψ) :=
  fun M _ t' ht' => h M t' (by simpa using ht')

/-- "Every true conditional is necessary." -/
theorem condicionalis_necessaria (φ ψ : Prp ι) : [.si φ ψ] ⊨ .necesse (.si φ ψ) := by
  scholastice

/-- "Every false conditional is impossible." -/
theorem condicionalis_falsa_impossibilis (φ ψ : Prp ι) :
    [.neg (.si φ ψ)] ⊨ .neg (.possibile (.si φ ψ)) := by scholastice

/-- Conditional rule 1: "from the full conditional plus the denial of the consequent there is
good consequence to denying the antecedent". -/
theorem a_destructione_consequentis (φ ψ : Prp ι) : [.si φ ψ, .neg ψ] ⊨ .neg φ := by
  scholastice

/-- Conditional rule 2: "from the full conditional plus positing the antecedent there is good
consequence to positing the consequent". -/
theorem a_positione_antecedentis (φ ψ : Prp ι) : [.si φ ψ, φ] ⊨ ψ := by scholastice

/-- Conditional rule 3: "from the conditional to a disjunctive made up of the consequent and
the contradictory of the antecedent". -/
theorem condicionalis_ad_disiunctivam (φ ψ : Prp ι) : [.si φ ψ] ⊨ .vel ψ (.neg φ) := by
  scholastice

/-- Positing the consequent proves nothing. -/
theorem a_positione_consequentis_non_valet :
    ¬ ∀ φ ψ : Prp ι, [.si φ ψ, ψ] ⊨ φ := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => False)
    (fun _ h => h) (fun _ h => h.elim)) () ?_ ?_
      (h (quidam (.ens .primarius) est (.ens .primarius))
        (quidam (.ens .realis) est (.ens .realis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- Copulatives: "there is formal consequence from the affirmative copulative to any part". -/
theorem a_copulativa_ad_partem (φ ψ : Prp ι) : [.et φ ψ] ⊨ φ := by scholastice

theorem a_copulativa_ad_alteram_partem (φ ψ : Prp ι) : [.et φ ψ] ⊨ ψ := by scholastice

/-- "But there is no formal consequence the other way around: *Peter argues, therefore Peter
runs and argues*." -/
theorem a_parte_ad_copulativam_non_valet :
    ¬ ∀ φ ψ : Prp ι, [φ] ⊨ .et φ ψ := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => False)
    (fun _ h => h) (fun _ h => h.elim)) () ?_ ?_
      (h (quidam (.ens .realis) est (.ens .realis))
        (quidam (.ens .primarius) est (.ens .primarius))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- "In negative copulatives there is no consequence from the whole to a part: *Peter does not
argue and run, therefore Peter does not run*." -/
theorem a_copulativa_negata_non_valet :
    ¬ ∀ φ ψ : Prp ι, [.neg (.et φ ψ)] ⊨ .neg ψ := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => False)
    (fun _ h => h) (fun _ h => h.elim)) () ?_ ?_
      (h (quidam (.ens .primarius) est (.ens .primarius))
        (quidam (.ens .realis) est (.ens .realis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- What the negative copulative does give is the disjunction of the denials. -/
theorem copulativa_negata (φ ψ : Prp ι) : [.neg (.et φ ψ)] ⊨ .vel (.neg φ) (.neg ψ) := by
  scholastice

/-- Disjunctives, rule 1: "from a part of the disjunctive to the whole". -/
theorem a_parte_ad_disiunctivam (φ ψ : Prp ι) : [φ] ⊨ .vel φ ψ := by scholastice

/-- Disjunctives, rule 2: "from the full disjunctive plus denying one part there is good
consequence to positing the other part". -/
theorem a_disiunctiva_cum_destructione (φ ψ : Prp ι) : [.vel φ ψ, .neg φ] ⊨ ψ := by
  scholastice

/-- "The copulative always follows its weaker part": it is possible only if each part is. -/
theorem copulativa_possibilis (φ ψ : Prp ι) :
    [.possibile (.et φ ψ)] ⊨ .et (.possibile φ) (.possibile ψ) := by scholastice

/-- The parts must be possible together, not each alone. -/
theorem compossibilitas_requiritur :
    ¬ ∀ φ ψ : Prp ι, [.et (.possibile φ) (.possibile ψ)] ⊨ .possibile (.et φ ψ) := by
  intro h
  -- Something exists at one index and nothing at the other.
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun _ _ => False
      actual := fun t _ => t = false, real := fun t _ => t = false, subsistent := fun _ _ => False
      real_actual := fun h => h, subsistent_real := fun h => h.elim
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine non_sequitur M true ?_ ?_
      (h (quidam (.ens .realis) est (.ens .realis))
        (.neg (quidam (.ens .realis) est (.ens .realis)))) <;>
    simp [Model.Verum, Model.TrueOf, M]

/-- A copulative is necessary exactly when each part is. -/
theorem copulativa_necessaria (M : Model ι) (φ ψ : Prp ι) (t : M.Time) :
    M.Verum (.necesse (.et φ ψ)) t ↔ M.Verum (.necesse φ) t ∧ M.Verum (.necesse ψ) t := by
  simp only [Prp.necesse, Model.Verum]
  grind

/-- "The disjunctive follows its stronger part": it suffices that one part be necessary. -/
theorem disiunctiva_necessaria (φ ψ : Prp ι) : [.necesse φ] ⊨ .necesse (.vel φ ψ) := by
  scholastice

/-- A disjunctive is possible exactly when some part is. -/
theorem disiunctiva_possibilis (M : Model ι) (φ ψ : Prp ι) (t : M.Time) :
    M.Verum (.possibile (.vel φ ψ)) t ↔ M.Verum (.possibile φ) t ∨ M.Verum (.possibile ψ) t := by
  simp only [Model.Verum]
  grind

/-! ## Ampliation and restriction (II.14, p. 75; III.13, p. 132)

The broad term is the ampliated one, `S vel olim S` ("what is or was S"); the not-broad is
`S` restricted to what now is. -/

/-- Rule 1, affirmatives: from the broad to the not-broad "if you proceed with universality of
the broad term, and co-existence of the not-broad term is given". -/
theorem ab_amplo_ad_non_amplum (S P : Trm ι) :
    [omnis (.vel S (.olim S)) est P, quidam S est S] ⊨ omnis S est P := by scholastice

/-- "It is a defect if we proceed affirmatively from the broad to the not-broad … without
co-existence": *omnis homo est albus, ergo Petrus est albus* fails should Peter not exist. -/
theorem ab_amplo_sine_constantia_non_valet :
    ¬ ∀ S P : Trm ι, [omnis (.vel S (.olim S)) est P] ⊨ omnis S est P := by
  intro h
  -- Index `false` is earlier.  A thing was subsistent then and is not now.
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun t t' => t = false ∧ t' = true
      actual := fun _ _ => True, real := fun _ _ => True, subsistent := fun t _ => t = false
      real_actual := fun _ => trivial, subsistent_real := fun _ => trivial
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine non_sequitur M true ?_ ?_ (h (.ens .primarius) (.ens .realis)) <;>
    simp [Model.Verum, Model.TrueOf, M]

/-- Rule 1, negatives: "even without the co-existence of the not-broad term". -/
theorem ab_amplo_ad_non_amplum_negative (S P : Trm ι) :
    [nullus (.vel S (.olim S)) est P] ⊨ nullus S est P := by scholastice

/-- Rule 2, affirmatives: from the not-broad to the broad, without universality of the broad:
*Petrus disputat, ergo homo disputat*. -/
theorem a_non_amplo_ad_amplum (S P : Trm ι) :
    [quidam S est P] ⊨ quidam (.vel S (.olim S)) est P := by scholastice

/-- Rule 2, negatives: with co-existence. -/
theorem a_non_amplo_ad_amplum_negative (S P : Trm ι) :
    [quidam S non est P, quidam S est S] ⊨ quidam (.vel S (.olim S)) non est P := by
  scholastice

/-- "To reason with universality of the broad term is never legitimate": from the not-broad to
the broad distributed is the passage from the undistributed to the distributed. -/
theorem a_non_amplo_ad_amplum_distributum_non_valet :
    ¬ ∀ S P : Trm ι, [omnis S est P] ⊨ omnis (.vel S (.olim S)) est P := by
  intro h
  -- Index `false` is earlier.  Two things; only one of them still subsists.
  let M : Model ι :=
    { Thing := Bool, Time := Bool, before := fun t t' => t = false ∧ t' = true
      actual := fun _ _ => True, real := fun _ _ => True
      subsistent := fun t u => t = false ∨ u = true
      real_actual := fun _ => trivial, subsistent_real := fun _ => trivial
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine non_sequitur M true ?_ ?_ (h (.ens .primarius) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, M]

/-- The modes distribute or not as the signs do (p. 132): *impossibile* and *necesse* distribute,
so "*Man impossibly is white, therefore Peter is not white*" holds. -/
theorem ab_impossibili_ad_negativam (S P : Trm ι) :
    [.neg (.possibile (quidam S est P))] ⊨ nullus S est P := by scholastice

/-- But *possibile* does not: "*Man possibly is white … therefore Peter is white*" argues "from
potency to act". -/
theorem a_posse_ad_esse_non_valet :
    ¬ ∀ φ : Prp ι, [.possibile φ] ⊨ φ := by
  intro h
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun _ _ => False
      actual := fun t _ => t = false, real := fun t _ => t = false, subsistent := fun _ _ => False
      real_actual := fun h => h, subsistent_real := fun h => h.elim
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine non_sequitur M true ?_ ?_ (h (quidam (.ens .realis) est (.ens .realis))) <;>
    simp [Model.Verum, Model.TrueOf, M]

/-- From act to potency the consequence is good. -/
theorem ab_esse_ad_posse (φ : Prp ι) : [φ] ⊨ .possibile φ := by scholastice

/-- And from necessity to act. -/
theorem a_necesse_ad_esse (φ : Prp ι) : [.necesse φ] ⊨ φ := by scholastice

end Thomistica
