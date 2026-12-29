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

end Thomistica
