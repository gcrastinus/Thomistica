import Thomistica.Inductio

/-
# Relatives

John of St. Thomas, *Outlines of Formal Logic* II.13 (pp. 70–72) and III.3 (p. 107).

"We deal with the grammatical relative, as *who*, *another*, etc., and not with the logical
relative which pertains to the predicament of relation.  The grammatical relative is defined as
what is recollective of a thing given before."

The relative of identity is the term `S.qui R`, "the S which is R" (in `Basic`).  The second
rule is the reason for this rendering: the relative "brings back restrictively its antecedent",
that is, "for that supposit of which it is verified".  A relative in a second proposition, *et
ille est P*, is the same term standing as subject there, with whatever sign it has of its own
(rule 4).

Reciprocal relatives (*se*) need a verb with two terms.  The term language has only one-place
predicates, so for these the verb is a relation given alongside the model and the truth
conditions are stated directly; see the last section and the README on limits.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Rule 1: the resolution of the relative (p. 71)

"The relative *who* in one proposition is resolved, or expounded, by means of one copulative
proposition signified by the term *and he*." -/

/-- *Petrus qui est doctus disputat* is resolved: *Petrus est doctus et ille disputat*.  With a
singular antecedent the resolution is immediate. -/
theorem qui_resolvitur_singularis (M : Model ι) (S R P : Trm ι) (hS : M.Singularis S)
    (t : M.Time) :
    M.Verum (omnis (S.qui R) est P) t ↔ M.Verum (.et (omnis S est R) (omnis S est P)) t := by
  unfold Model.Singularis at hS
  scholastice

/-- With a particular antecedent too: *quoddam animal quod est rationale est risibile* is
*quoddam animal est rationale et illud est risibile*, where *illud* is the animal which is
rational. -/
theorem qui_resolvitur_particularis (M : Model ι) (S R P : Trm ι) (t : M.Time) :
    M.Verum (quidam (S.qui R) est P) t ↔
      M.Verum (.et (quidam S est R) (quidam (S.qui R) est P)) t := by
  scholastice

/-- "If you said, *Every animal which is rational is risible*, it is impossible to resolve
*which* immediately, for the meaning would be: *Every animal is rational and it is risible*,
where the first half of the copulative proposition is false." -/
theorem qui_non_resolvitur_sub_distributione :
    ¬ ∀ S R P : Trm ι, [omnis (S.qui R) est P] ⊨ omnis S est R := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.ens .realis) (.ens .primarius) (.ens .realis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Trm.qui]

/-- "It is necessary first of all to descend below that distribution, and at that point the
relative is resolved": under each singular of the antecedent the resolution of
`qui_resolvitur_singularis` applies. -/
theorem qui_resolvitur_post_descensum (M : Model ι) (S R P : Trm ι) (s : Trm ι)
    (hs : M.Singularis s) (t : M.Time) (hsub : ∀ u, M.TrueOf s t u → M.TrueOf S t u)
    (hsR : M.Verum (omnis s est R) t) (h : M.Verum (omnis (S.qui R) est P) t) :
    M.Verum (.et (omnis s est R) (omnis s est P)) t := by
  unfold Model.Singularis at hs
  scholastice

/-- The contradictory, *nullum animal quod est rationale est risibile*, "ought to be resolved
by a disjunctive proposition": no animal is rational, or the one that is, is not risible. -/
theorem qui_contradictoria_disiunctive (M : Model ι) (S R P : Trm ι) (t : M.Time) :
    M.Verum (nullus (S.qui R) est P) t ↔
      M.Verum (.vel (nullus S est R) (nullus (S.qui R) est P)) t := by
  scholastice

/-- "This latter proposition cannot be resolved by a copulative proposition, as its affirmative
can": it does not say that no animal is rational. -/
theorem qui_contradictoria_non_copulative :
    ¬ ∀ S R P : Trm ι, [nullus (S.qui R) est P] ⊨ nullus S est R := by
  intro h
  refine non_sequitur (Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ h => h) (fun _ h => h)) () ?_ ?_
      (h (.ens .realis) (.ens .realis) (.aliud (.ens .rationis))) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Trm.qui]

/-! ## Rule 2: the restriction of relatives (pp. 71–72)

"In *Animal is rational and it is risible*, *it* brings back *animal* restrictively, namely,
that animal which is rational." -/

/-- What the relative brings back is among the supposita of its antecedent. -/
theorem relativum_refert_antecedens (S R P : Trm ι) :
    [quidam (S.qui R) est P] ⊨ quidam S est P := by scholastice

/-- And only those of which the first proposition is verified. -/
theorem relativum_restringit (S R P : Trm ι) :
    [quidam (S.qui R) est P] ⊨ quidam R est P := by scholastice

/-- "*Every man is an animal and he is risible*, *he* does not mean every man": from the
copulative it does not follow that every man is risible. -/
theorem relativum_non_refert_omnem :
    ¬ ∀ S R P : Trm ι, [omnis S est R, quidam (S.qui R) est P] ⊨ omnis S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.ens .realis) (.ens .rationis) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Trm.qui]

/-! ## Rule 4: the supposition of the non-reciprocal relative (p. 72)

"This relative does not suppose with its antecedent's supposition, but according to the nature
of the signs that modify it, just as other terms do." -/

/-- "*Every man argues and he speaks learnedly*, *he* does not suppose distributively, but
determinately": with a sufficient enumeration of the men who argue, one may descend
disjunctively under the relative. -/
theorem relativum_determinate (M : Model ι) (S R P : Trm ι) (ss : List (Trm ι)) (t : M.Time)
    (hsuf : M.Sufficiens ss (S.qui R) t) (h : M.Verum (quidam (S.qui R) est P) t) :
    M.Verum (.disiunctio (ss.map fun s => quidam s est P)) t :=
  descensus_disiunctivus M (S.qui R) P ss t hsuf h

/-- "*Some animal is rational and every man is that*, *that* supposes confusedly": the relative
is the predicate of a universal affirmative, so the descent under it is alternated. -/
theorem relativum_confuse (M : Model ι) (H S R : Trm ι) (pp : List (Trm ι)) (t : M.Time)
    (hsuf : M.Sufficiens pp (S.qui R) t) (h : M.Verum (omnis H est (S.qui R)) t) :
    M.Verum (omnis H est (.disiunctus pp)) t :=
  descensus_alternatus M H (S.qui R) pp t hsuf h

/-- And from that proposition every man is an animal, and rational. -/
theorem relativum_in_praedicato (H S R : Trm ι) :
    [omnis H est (S.qui R)] ⊨ .et (omnis H est S) (omnis H est R) := by scholastice

/-! ## Relatives of diversity and of accident (p. 70)

The relative of diversity, *alius*, "is accepted for something other than its antecedent": it
is the term `.aliud S`.  The relatives of accident, *talis* and *aliter*, bring back the
predicate "in the manner of a denominative": they are the predicate term itself and its
`.aliud`. -/

/-- *Petrus disputat et alius loquitur*: so not everyone who talks is Peter. -/
theorem alius_non_est_antecedens (S P : Trm ι) :
    [quidam (.aliud S) est P] ⊨ quidam P non est S := by scholastice

/-- *Nix est alba et talis est cygnus*: then something white is a swan, given a swan. -/
theorem talis (N C A : Trm ι) : [omnis N est A, omnis C est A] ⊨ quidam A est C := by
  scholastice

/-- *Nix est alba et corvus est aliter*: then no raven is snow. -/
theorem aliter (N C A : Trm ι) : [omnis N est A, omnis C est (.aliud A)] ⊨ nullus C est N := by
  scholastice

/-! ## Rule 3: the reciprocal relative (p. 72; III.3, p. 107)

"The reciprocal relative supposes through the supposition of its antecedent, so that by
descending or ascending from the antecedent the descent from the reciprocal relative takes
place.  And some call this *imaged supposition*."

A verb with two terms is a relation among things at an index. -/

/-- A transitive verb: `V t u v` says that at `t`, `u` does it to `v`. -/
abbrev Model.Verbum (M : Model ι) : Type := M.Time → M.Thing → M.Thing → Prop

section Reciprocum

variable (M : Model ι) (V : M.Verbum) (S O : Trm ι) (t : M.Time)

/-- *Omnis S V se*: every man loves himself. -/
def Model.OmnisSe : Prop := (∃ u, M.TrueOf S t u) ∧ ∀ u, M.TrueOf S t u → V t u u
/-- *Quidam S V se*. -/
def Model.QuidamSe : Prop := ∃ u, M.TrueOf S t u ∧ V t u u
/-- *Omnis S V quendam O*: the object after the verb, merely confused. -/
def Model.OmnisQuendam : Prop :=
  (∃ u, M.TrueOf S t u) ∧ ∀ u, M.TrueOf S t u → ∃ v, M.TrueOf O t v ∧ V t u v
/-- *Quidam S V quendam O*. -/
def Model.QuidamQuendam : Prop := ∃ u, M.TrueOf S t u ∧ ∃ v, M.TrueOf O t v ∧ V t u v
/-- *Quendam O omnis S V*: the object first, determinate. -/
def Model.QuendamOmnis : Prop := ∃ v, M.TrueOf O t v ∧ ∀ u, M.TrueOf S t u → V t u v

/-- "In *Man loves himself*, *himself* supposes determinately just as *man* does": descent
under the antecedent carries the reciprocal with it. -/
theorem suppositio_imaginata_determinata :
    M.QuidamSe V S t ↔ ∃ u, M.Supponit S t u ∧ V t u u := Iff.rfl

/-- Under a distributed antecedent the reciprocal is distributed with it: this man loves
himself, and that man loves himself. -/
theorem suppositio_imaginata_distributiva (h : M.OmnisSe V S t) :
    ∀ u, M.Supponit S t u → V t u u := h.2

/-- The reciprocal gives the non-reciprocal: who loves himself loves a man. -/
theorem se_ad_quendam (h : M.OmnisSe V S t) : M.OmnisQuendam V S S t :=
  ⟨h.1, fun u hu => ⟨u, hu, h.2 u hu⟩⟩

theorem quidam_se_ad_quendam (h : M.QuidamSe V S t) : M.QuidamQuendam V S S t := by
  obtain ⟨u, hu, hV⟩ := h
  exact ⟨u, hu, u, hu, hV⟩

end Reciprocum

/-- But not conversely: one who loves a man need not love himself. -/
theorem quendam_non_ad_se :
    ∃ (M : Model ι) (V : M.Verbum) (t : M.Time),
      M.OmnisQuendam V (.ens .realis) (.ens .realis) t ∧ ¬ M.QuidamSe V (.ens .realis) t := by
  refine ⟨Model.entium Bool (fun _ => True) (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ h => h), fun _ u v => u ≠ v, (), ?_, ?_⟩
  · refine ⟨⟨true, trivial⟩, fun u _ => ⟨!u, trivial, ?_⟩⟩
    cases u <;> exact Bool.noConfusion
  · rintro ⟨u, -, h⟩
    exact h rfl

/-- The first rule of III.3: "in reciprocal relatives it is not licit to make resolution of
ascent and descent before resolving under the antecedent".  To resolve *se* first, as if it
were a determinate term of its own, would give "there is a man whom every man loves", which
does not follow from "every man loves himself". -/
theorem reciprocum_non_resolvitur_ante_antecedens :
    ∃ (M : Model ι) (V : M.Verbum) (t : M.Time),
      M.OmnisSe V (.ens .realis) t ∧ ¬ M.QuendamOmnis V (.ens .realis) (.ens .realis) t := by
  refine ⟨Model.entium Bool (fun _ => True) (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ h => h), fun _ u v => u = v, (), ⟨⟨true, trivial⟩, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨v, -, h⟩
  have h₁ : true = v := h true trivial
  have h₂ : false = v := h false trivial
  exact Bool.noConfusion (h₁.trans h₂.symm)

/-- The second rule of III.3: the non-reciprocal relative "does not have in its resolution a
necessary dependence on its antecedent".  *Omnis homo est animal, et illud est rationale*: one
may ascend under *illud* from any animal that a man is, without first resolving *omnis homo*. -/
theorem non_reciprocum_resolvitur_per_se (M : Model ι) (S R P : Trm ι) (t : M.Time)
    (u : M.Thing) (hu : M.TrueOf (S.qui R) t u) (hP : M.TrueOf P t u) :
    M.Verum (quidam (S.qui R) est P) t := ⟨u, hu, hP⟩

/-! ## Tense and mode in the reciprocal

The verb is ampliated as a predicate is: *amavit* is true of a pair now if *amat* was true of
it at some earlier index.  A tensed proposition then follows the common analysis used for
`Prp.fuit` in `Basic` (JST II.14, II.22; NAA IV §6): the subject is ampliated to "what is or
was S", and the reciprocal still supposes through its antecedent. -/

section Tempus

variable {M : Model ι}

/-- *V-it*, past: at some earlier index `u` did it to `v`. -/
def Model.Verbum.olim (V : M.Verbum) : M.Verbum := fun t u v => ∃ t', M.before t' t ∧ V t' u v
/-- Future. -/
def Model.Verbum.futurum (V : M.Verbum) : M.Verbum := fun t u v => ∃ t', M.before t t' ∧ V t' u v
/-- *Potest V-re*: at some index. -/
def Model.Verbum.possibile (V : M.Verbum) : M.Verbum := fun _ u v => ∃ t', V t' u v
/-- *Necessario V-t*: at every index. -/
def Model.Verbum.necessario (V : M.Verbum) : M.Verbum := fun _ u v => ∀ t', V t' u v

variable (M) (V : M.Verbum) (S O : Trm ι) (t : M.Time)

/-- *Quidam S V-it se*: what is or was an S did it to himself. -/
def Model.QuidamSeFuit : Prop := M.QuidamSe V.olim (.vel S (.olim S)) t
/-- *Omnis S V-it se*. -/
def Model.OmnisSeFuit : Prop := M.OmnisSe V.olim (.vel S (.olim S)) t
/-- *Quidam S V-bit se*. -/
def Model.QuidamSeErit : Prop := M.QuidamSe V.futurum (.vel S (.futurum S)) t
/-- *Quidam S potest V-re se*. -/
def Model.QuidamSePotest : Prop := M.QuidamSe V.possibile (.vel S (.possibile S)) t

/-- The reciprocal keeps its imaged supposition under the past tense: the one who did it and
the one to whom it was done are the same suppositum of the ampliated antecedent. -/
theorem se_fuit_iff :
    M.QuidamSeFuit V S t ↔
      ∃ u, (M.TrueOf S t u ∨ ∃ t', M.before t' t ∧ M.TrueOf S t' u) ∧
        ∃ t', M.before t' t ∧ V t' u u := Iff.rfl

/-- If at some past time an S then did it to himself, then an S did it to himself. -/
theorem olim_se_ad_fuit (h : ∃ t', M.before t' t ∧ M.QuidamSe V S t') : M.QuidamSeFuit V S t := by
  obtain ⟨t', hb, u, hu, hV⟩ := h
  exact ⟨u, .inr ⟨t', hb, hu⟩, t', hb, hV⟩

/-- The tensed reciprocal gives the tensed non-reciprocal: who loved himself loved one who is
or was an S. -/
theorem se_fuit_ad_quendam (h : M.QuidamSeFuit V S t) :
    M.QuidamQuendam V.olim (.vel S (.olim S)) (.vel S (.olim S)) t :=
  quidam_se_ad_quendam M V.olim _ t h

/-- Descent under the ampliated antecedent of a universal carries the reciprocal. -/
theorem omnis_se_fuit_descensus (h : M.OmnisSeFuit V S t) (u : M.Thing)
    (hu : M.TrueOf S t u) : ∃ t', M.before t' t ∧ V t' u u := h.2 u (.inl hu)

/-- From act to potency: who does it to himself can do it to himself. -/
theorem se_ab_esse_ad_posse (h : M.QuidamSe V S t) : M.QuidamSePotest V S t := by
  obtain ⟨u, hu, hV⟩ := h
  exact ⟨u, .inl hu, t, hV⟩

/-- From necessity to act. -/
theorem se_a_necesse_ad_esse (h : M.OmnisSe V.necessario S t) : M.OmnisSe V S t :=
  ⟨h.1, fun u hu => h.2 u hu t⟩

/-- The modes of the verb are opposed as the modes of a predicate are: what necessarily does
it to itself is not something that cannot. -/
theorem se_necessario_possibile (h : M.OmnisSe V.necessario S t) :
    M.OmnisSe V.possibile S t := ⟨h.1, fun u hu => ⟨t, h.2 u hu t⟩⟩

end Tempus

/-- A two-index model, `false` before `true`, with one thing that always exists. -/
private def mundusTemporis : Model ι where
  Thing := Unit
  Time := Bool
  before t t' := t = false ∧ t' = true
  actual _ _ := True
  real _ _ := True
  subsistent t _ := t = false
  real_actual _ := trivial
  subsistent_real _ := trivial
  sg _ _ _ := none
  esse u _ := some u
  esse_actual := by simp
  mind _ := False
  concept _ _ _ := none
  word _ := none

/-- From the past to the present nothing follows: he loved himself, and does not. -/
theorem se_fuit_non_est :
    ∃ (M : Model ι) (V : M.Verbum) (t : M.Time),
      M.QuidamSeFuit V (.ens .realis) t ∧ ¬ M.QuidamSe V (.ens .realis) t := by
  refine ⟨mundusTemporis, fun t _ _ => t = false, true,
    ⟨(), .inl trivial, false, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, _, h⟩
  exact Bool.noConfusion h

/-- The divided sense does not give the composite: what can be an S can do it to itself, and
yet in no case does something that is then an S do it to itself.  The two potencies are
realized at different indices. -/
theorem se_potest_sensus_divisus :
    ∃ (M : Model ι) (V : M.Verbum) (S : Trm ι) (t : M.Time),
      M.QuidamSePotest V S t ∧ ¬ ∃ t', M.QuidamSe V S t' := by
  -- The thing is subsistent at `false` only, and does it to itself at `true` only.
  refine ⟨mundusTemporis, fun t _ _ => t = true, .ens .primarius, true,
    ⟨(), .inr ⟨false, rfl⟩, true, rfl⟩, ?_⟩
  rintro ⟨t', _, hS, hV⟩
  have h₁ : t' = false := hS
  have h₂ : t' = true := hV
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-! ## The derivative reciprocal: *mater diligit filium suum* (p. 72)

"In *A mother loves her son*, *her* is a reciprocal of a derivative type and, for the
connotation which it includes, supposes just as its antecedent does.  For *her* connotes
mother indirectly, that is, the son of the mother."

*Suum* restricts the object to what belongs to the very suppositum of the antecedent of which
the verb is verified.  The belonging is a second relation, `H t v u`: at `t`, `v` is `u`'s. -/

section Suum

variable (M : Model ι) (V H : M.Verbum) (S O : Trm ι) (t : M.Time)

/-- *Quidam S V O suum*: some mother loves a son of hers. -/
def Model.QuidamSuum : Prop :=
  ∃ u, M.TrueOf S t u ∧ ∃ v, M.TrueOf O t v ∧ H t v u ∧ V t u v
/-- *Omnis S V O suum*: every mother loves a son of hers. -/
def Model.OmnisSuum : Prop :=
  (∃ u, M.TrueOf S t u) ∧ ∀ u, M.TrueOf S t u → ∃ v, M.TrueOf O t v ∧ H t v u ∧ V t u v
/-- *Quidam S V O alicuius S*: the possessive without reciprocation, "a son of some mother". -/
def Model.QuidamAlicuius : Prop :=
  ∃ u, M.TrueOf S t u ∧ ∃ v, M.TrueOf O t v ∧ (∃ w, M.TrueOf S t w ∧ H t v w) ∧ V t u v

/-- *Suum* "supposes just as its antecedent does": to descend under the mother is to fix
whose son is meant. -/
theorem suum_supponit_per_antecedens (h : M.OmnisSuum V H S O t) (u : M.Thing)
    (hu : M.Supponit S t u) : ∃ v, M.TrueOf O t v ∧ H t v u ∧ V t u v := h.2 u hu

/-- The derivative reciprocal gives the plain object: she loves a son. -/
theorem suum_ad_quendam (h : M.QuidamSuum V H S O t) : M.QuidamQuendam V S O t := by
  obtain ⟨u, hu, v, hv, -, hV⟩ := h
  exact ⟨u, hu, v, hv, hV⟩

theorem omnis_suum_ad_quendam (h : M.OmnisSuum V H S O t) : M.OmnisQuendam V S O t :=
  ⟨h.1, fun u hu => let ⟨v, hv, _, hV⟩ := h.2 u hu; ⟨v, hv, hV⟩⟩

/-- And the non-reciprocal possessive: she loves a son of some mother. -/
theorem suum_ad_alicuius (h : M.QuidamSuum V H S O t) : M.QuidamAlicuius V H S O t := by
  obtain ⟨u, hu, v, hv, hH, hV⟩ := h
  exact ⟨u, hu, v, hv, ⟨u, hu, hH⟩, hV⟩

/-- The simple reciprocal is the limiting case, where what is one's own is oneself. -/
theorem se_ut_suum :
    M.QuidamSuum V (fun _ v u => v = u) S S t ↔ M.QuidamSe V S t := by
  constructor
  · rintro ⟨u, hu, v, -, rfl, hV⟩
    exact ⟨v, hu, hV⟩
  · rintro ⟨u, hu, hV⟩
    exact ⟨u, hu, u, hu, rfl, hV⟩

/-- Tense and mode pass to the derivative reciprocal through the verb: who loves her son can
love him. -/
theorem suum_ab_esse_ad_posse (h : M.QuidamSuum V H S O t) :
    M.QuidamSuum V.possibile H S O t := by
  obtain ⟨u, hu, v, hv, hH, hV⟩ := h
  exact ⟨u, hu, v, hv, hH, t, hV⟩

end Suum

/-- Two mothers and their two sons.  A thing is a pair: the first component says whether it is
a mother, the second which family it belongs to.  Mothers are the subsistent things. -/
private noncomputable def familiae : Model ι :=
  Model.entium (Bool × Bool) (fun _ => True) (fun _ => True) (fun u => u.1 = true)
    (fun _ h => h) (fun _ _ => trivial)

/-- `v` is `u`'s son. -/
private def filius : (familiae (ι := ι)).Verbum :=
  fun _ v u => v.1 = false ∧ u.1 = true ∧ v.2 = u.2

/-- From the plain object, or from "a son of some mother", *suum* does not follow: each mother
may love only the other's son. -/
theorem alicuius_non_ad_suum :
    ∃ (M : Model ι) (V H : M.Verbum) (S O : Trm ι) (t : M.Time),
      M.QuidamAlicuius V H S O t ∧ ¬ M.QuidamSuum V H S O t := by
  refine ⟨familiae, fun _ u v => u.1 = true ∧ v.1 = false ∧ u.2 ≠ v.2, filius,
    .ens .primarius, .aliud (.ens .primarius), (), ?_, ?_⟩
  · exact ⟨(true, true), rfl, (false, false), by simp [Model.TrueOf, familiae, Model.entium],
      ⟨(true, false), rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩
  · rintro ⟨u, -, v, -, ⟨-, -, h⟩, -, -, h'⟩
    exact h' h.symm

/-- The rule of III.3 holds here too: *suum* is not to be resolved before its antecedent.
"Every mother loves her son" does not give "there is a son whom every mother loves". -/
theorem suum_non_resolvitur_ante_antecedens :
    ∃ (M : Model ι) (V H : M.Verbum) (S O : Trm ι) (t : M.Time),
      M.OmnisSuum V H S O t ∧ ¬ M.QuendamOmnis V S O t := by
  refine ⟨familiae, fun _ u v => filius () v u, filius,
    .ens .primarius, .aliud (.ens .primarius), (), ⟨⟨(true, true), rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ (hu : a = true)
    subst hu
    exact ⟨(false, b), by simp [Model.TrueOf, familiae, Model.entium], ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨v, -, h⟩
    have h₁ := (h (true, true) rfl).2.2
    have h₂ := (h (true, false) rfl).2.2
    exact Bool.noConfusion (h₁.symm.trans h₂)

end Thomistica
