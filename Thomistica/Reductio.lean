import Thomistica.Consequentia
import Thomistica.Quadratum

/-
# The reduction of imperfect syllogisms to the perfect

John of St. Thomas, *Outlines of Formal Logic* III.7 (pp. 115–119).

`Thomistica.Syllogismus` checks each mood directly against the semantics.  Here the imperfect
moods are *derived* from the four perfect ones, *Barbara, Celarent, Darii, Ferio*, by the
means Poinsot allows and no others:

* conversion of a premise, simple (the letter S) or *per accidens* (P);
* interchanging the premises (M);
* drawing a further conclusion from the one inferred ("the property of giving several
  conclusions");
* reduction *per impossibile* (C).

No proof in this file appeals to the semantics of a mood.  Each is a term built from the four
perfect moods, the conversions and subalternations of `Thomistica.Quadratum`, and the rules
below, so the derivations can be read off the mnemonic names.

The indirect moods of the first figure bear Poinsot's names (*Baralipton, Celantes, Dabitis,
Fapesmo, Frisesomorum*); the fourth-figure names used in `Syllogismus` are the same moods with
the premises interchanged.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

namespace Reductio

/-! ## The rules of reduction -/

private theorem duae {φ ψ : Prp ι} {M : Model ι} {t : M.Time} (h₁ : M.Verum φ t)
    (h₂ : M.Verum ψ t) : ∀ γ ∈ [φ, ψ], M.Verum γ t := by
  intro γ hγ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  rcases hγ with rfl | rfl <;> assumption

private theorem una {φ : Prp ι} {M : Model ι} {t : M.Time} (h : M.Verum φ t) :
    ∀ γ ∈ [φ], M.Verum γ t := by
  intro γ hγ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
  exact hγ ▸ h

variable {φ φ' ψ ψ' χ χ' : Prp ι}

/-- Convert the major: if the major yields `φ'`, a syllogism from `φ'` serves. -/
theorem mutare_maiorem (c : [φ] ⊨ φ') (h : [φ', ψ] ⊨ χ) : [φ, ψ] ⊨ χ :=
  fun M t hΓ => h M t (duae (c M t (una (hΓ φ (by simp)))) (hΓ ψ (by simp)))

/-- Convert the minor. -/
theorem mutare_minorem (c : [ψ] ⊨ ψ') (h : [φ, ψ'] ⊨ χ) : [φ, ψ] ⊨ χ :=
  fun M t hΓ => h M t (duae (hΓ φ (by simp)) (c M t (una (hΓ ψ (by simp)))))

/-- Interchange the premises (the letter M). -/
theorem transponere (h : [ψ, φ] ⊨ χ) : [φ, ψ] ⊨ χ :=
  fun M t hΓ => h M t (duae (hΓ ψ (by simp)) (hΓ φ (by simp)))

/-- "From the very fact that one concludes to some consequent, one can also conclude to what
follows from such a consequent." -/
theorem mutare_conclusionem (h : [φ, ψ] ⊨ χ) (c : [χ] ⊨ χ') : [φ, ψ] ⊨ χ' :=
  a_primo_ad_ultimum h c

/-- Reduction *per impossibile* through the minor: "assume the contradictory of the denied
proposition, add one conceded proposition, then infer the contradictory of the other".  Keep
the major, put the opposite of the conclusion for the minor, and infer what is repugnant to
the conceded minor. -/
theorem per_impossibile_minorem
    (hχ : ∀ (M : Model ι) (t : M.Time), M.Verum χ t ∨ M.Verum χ' t)
    (hψ : ∀ (M : Model ι) (t : M.Time), ¬ (M.Verum ψ t ∧ M.Verum ψ' t))
    (h : [φ, χ'] ⊨ ψ') : [φ, ψ] ⊨ χ := by
  intro M t hΓ
  rcases hχ M t with hc | hc
  · exact hc
  · exact absurd ⟨hΓ ψ (by simp), h M t (duae (hΓ φ (by simp)) hc)⟩ (hψ M t)

/-- Reduction *per impossibile* through the major: keep the minor, put the opposite of the
conclusion for the major, and infer what is repugnant to the conceded major. -/
theorem per_impossibile_maiorem
    (hχ : ∀ (M : Model ι) (t : M.Time), M.Verum χ t ∨ M.Verum χ' t)
    (hφ : ∀ (M : Model ι) (t : M.Time), ¬ (M.Verum φ t ∧ M.Verum φ' t))
    (h : [χ', ψ] ⊨ φ') : [φ, ψ] ⊨ χ := by
  intro M t hΓ
  rcases hχ M t with hc | hc
  · exact hc
  · exact absurd ⟨hΓ φ (by simp), h M t (duae hc (hΓ ψ (by simp)))⟩ (hφ M t)

/-! ### Opposition, as the reduction uses it

One of two contradictories must be conceded; two contradictories, or two contraries, cannot
be. -/

variable (S M P : Trm ι)

theorem alterutra_OA (N : Model ι) (t : N.Time) :
    N.Verum (quidam S non est P) t ∨ N.Verum (omnis S est P) t :=
  (Classical.em (N.Verum (omnis S est P) t)).symm

theorem alterutra_EI (N : Model ι) (t : N.Time) :
    N.Verum (nullus S est P) t ∨ N.Verum (quidam S est P) t :=
  (Classical.em (N.Verum (quidam S est P) t)).symm

theorem alterutra_IE (N : Model ι) (t : N.Time) :
    N.Verum (quidam S est P) t ∨ N.Verum (nullus S est P) t :=
  Classical.em (N.Verum (quidam S est P) t)

theorem repugnant_OA (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (quidam S non est P) t ∧ N.Verum (omnis S est P) t) := fun h => h.1 h.2

theorem repugnant_AO (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (omnis S est P) t ∧ N.Verum (quidam S non est P) t) := fun h => h.2 h.1

theorem repugnant_EI (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (nullus S est P) t ∧ N.Verum (quidam S est P) t) := fun h => h.1 h.2

theorem repugnant_IE (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (quidam S est P) t ∧ N.Verum (nullus S est P) t) := fun h => h.2 h.1

/-- Contraries. -/
theorem repugnant_EA (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (nullus S est P) t ∧ N.Verum (omnis S est P) t) :=
  fun ⟨hE, hA⟩ => let ⟨u, hu⟩ := hA.1; hE ⟨u, hu, hA.2 u hu⟩

/-- Contraries. -/
theorem repugnant_AE (N : Model ι) (t : N.Time) :
    ¬ (N.Verum (omnis S est P) t ∧ N.Verum (nullus S est P) t) :=
  fun ⟨hA, hE⟩ => let ⟨u, hu⟩ := hA.1; hE ⟨u, hu, hA.2 u hu⟩

/-! ## The first figure: the indirect moods

"*Baralipton* is not reduced by converting or transposing it into *Barbara*; but by deducing
*Baralipton* from *Barbara* through conversion-by-accident of the conclusion." -/

theorem Baralipton : [omnis M est P, omnis S est M] ⊨ quidam P est S :=
  mutare_conclusionem (Barbara S M P) (conversio_per_accidens_A S P)

theorem Celantes : [nullus M est P, omnis S est M] ⊨ nullus P est S :=
  mutare_conclusionem (Celarent S M P) (conversio_simplex_E S P)

theorem Dabitis : [omnis M est P, quidam S est M] ⊨ quidam P est S :=
  mutare_conclusionem (Darii S M P) (conversio_simplex_I S P)

/-- "*Every body has size, No soul is a body, Therefore something having size is not a soul*.
I reduce it to *Ferio* by interchanging the premises; and I convert the affirmative proposition
accidentally and the negative proposition simply." -/
theorem Fapesmo : [omnis M est P, nullus S est M] ⊨ quidam P non est S :=
  transponere (mutare_maiorem (conversio_simplex_E S M)
    (mutare_minorem (conversio_per_accidens_A M P) (Ferio P M S)))

theorem Frisesomorum : [quidam M est P, nullus S est M] ⊨ quidam P non est S :=
  transponere (mutare_maiorem (conversio_simplex_E S M)
    (mutare_minorem (conversio_simplex_I M P) (Ferio P M S)))

/-! ## The second figure -/

/-- Ce**s**are: convert the major simply; then *Celarent*. -/
theorem Cesare : [nullus P est M, omnis S est M] ⊨ nullus S est P :=
  mutare_maiorem (conversio_simplex_E P M) (Celarent S M P)

/-- Ca**m**e**s**tre**s**: convert the minor simply, interchange, *Celarent*, and convert the
conclusion simply. -/
theorem Camestres : [omnis P est M, nullus S est M] ⊨ nullus S est P :=
  transponere (mutare_maiorem (conversio_simplex_E S M)
    (mutare_conclusionem (Celarent P M S) (conversio_simplex_E P S)))

/-- Fe**s**tino: convert the major simply; then *Ferio*. -/
theorem Festino : [nullus P est M, quidam S est M] ⊨ quidam S non est P :=
  mutare_maiorem (conversio_simplex_E P M) (Ferio S M P)

/-- Baro**c**o, *per impossibile* to *Barbara*.  "*Every animal is sensible, Some stone is not
sensible, Therefore some stone is not an animal*.  If you deny the consequence, I say that
therefore the contradictory is true, *Every stone is an animal*.  This granted, I take the
former syllogism's major, and this contradictory for the minor, and infer the contradictory of
the conceded minor." -/
theorem Baroco : [omnis P est M, quidam S non est M] ⊨ quidam S non est P :=
  per_impossibile_minorem (alterutra_OA S P) (repugnant_OA S M) (Barbara S P M)

/-! ## The third figure -/

/-- Dara**p**ti: "I reduce this to *Darii* by converting the minor accidentally." -/
theorem Darapti : [omnis M est P, omnis M est S] ⊨ quidam S est P :=
  mutare_minorem (conversio_per_accidens_A M S) (Darii S M P)

/-- Di**s**a**m**i**s**: convert the major simply, interchange, *Darii*, and convert the
conclusion simply. -/
theorem Disamis : [quidam M est P, omnis M est S] ⊨ quidam S est P :=
  transponere (mutare_minorem (conversio_simplex_I M P)
    (mutare_conclusionem (Darii P M S) (conversio_simplex_I P S)))

/-- Dati**s**i: convert the minor simply; then *Darii*. -/
theorem Datisi : [omnis M est P, quidam M est S] ⊨ quidam S est P :=
  mutare_minorem (conversio_simplex_I M S) (Darii S M P)

/-- Fela**p**ton: convert the minor accidentally; then *Ferio*. -/
theorem Felapton : [nullus M est P, omnis M est S] ⊨ quidam S non est P :=
  mutare_minorem (conversio_per_accidens_A M S) (Ferio S M P)

/-- Bo**c**ardo, *per impossibile* to *Barbara*.  "*Some virtue is not natural, Every virtue is
a habit, Therefore some habit is not natural* … I take the contradictory of the denied
proposition, *Every habit is natural*, for the major, keep the conceded minor, and form a
syllogism in *Barbara* inferring the contradictory of the major." -/
theorem Bocardo : [quidam M non est P, omnis M est S] ⊨ quidam S non est P :=
  per_impossibile_maiorem (alterutra_OA S P) (repugnant_OA M P) (Barbara M S P)

/-- Feri**s**on: convert the minor simply; then *Ferio*. -/
theorem Ferison : [nullus M est P, quidam M est S] ⊨ quidam S non est P :=
  mutare_minorem (conversio_simplex_I M S) (Ferio S M P)

/-! ## The property of giving several conclusions

"If a universal affirmative or negative is concluded, the particular contained under it can
also be concluded."  These are the five subaltern moods. -/

theorem Barbari : [omnis M est P, omnis S est M] ⊨ quidam S est P :=
  mutare_conclusionem (Barbara S M P) (subalternatio_AI S P)

theorem Celaront : [nullus M est P, omnis S est M] ⊨ quidam S non est P :=
  mutare_conclusionem (Celarent S M P) (subalternatio_EO S P)

theorem Cesaro : [nullus P est M, omnis S est M] ⊨ quidam S non est P :=
  mutare_conclusionem (Cesare S M P) (subalternatio_EO S P)

theorem Camestrop : [omnis P est M, nullus S est M] ⊨ quidam S non est P :=
  mutare_conclusionem (Camestres S M P) (subalternatio_EO S P)

/-! ## The fourth-figure names

The indirect moods of the first figure with the premises interchanged. -/

theorem Bramantip : [omnis P est M, omnis M est S] ⊨ quidam S est P :=
  transponere (Baralipton P M S)

theorem Camenes : [omnis P est M, nullus M est S] ⊨ nullus S est P :=
  transponere (Celantes P M S)

theorem Dimaris : [quidam P est M, omnis M est S] ⊨ quidam S est P :=
  transponere (Dabitis P M S)

theorem Fesapo : [nullus P est M, omnis M est S] ⊨ quidam S non est P :=
  transponere (Fapesmo P M S)

theorem Fresison : [nullus P est M, quidam M est S] ⊨ quidam S non est P :=
  transponere (Frisesomorum P M S)

theorem Camenop : [omnis P est M, nullus M est S] ⊨ quidam S non est P :=
  mutare_conclusionem (Camenes S M P) (subalternatio_EO S P)

/-! ## Every mood *per impossibile*

"All imperfect syllogisms can be reduced *per impossibile* to the first four modes", by the
verse

  *Febiferaxis obit terras spheramque quotannis*,

whose vowels name the perfect mood for each in order: A *Barbara*, E *Celarent*, I *Darii*,
O *Ferio*.  The opposite inferred is "the contradictory or the contrary of the other conceded
premise".  Where the perfect mood yields it with the terms transposed, the conclusion is
converted first, by the property of giving several conclusions. -/

/-! ### *Febiferaxis*: the five indirect moods of the first figure

"Take the contradictory of the conclusion and put it in place of the major, and put the
conceded major in place of the minor; and infer the contrary of the conceded minor.  However,
make an exception for *Celantes*." -/

/-- F**e**biferaxis: *Baralipton* to *Celarent*.  The contrary of the minor is inferred. -/
theorem Baralipton_per_impossibile : [omnis M est P, omnis S est M] ⊨ quidam P est S :=
  per_impossibile_minorem (alterutra_IE P S) (repugnant_AE S M)
    (transponere (mutare_conclusionem (Celarent M P S) (conversio_simplex_E M S)))

/-- Feb**i**feraxis: *Celantes* to *Darii*.  The exception: "the conclusion's contradictory,
since it is particular, ought to be put in place of the minor, and the minor of *Celantes* be
put for the major and thus infer in *Darii* the contradictory of the conceded major." -/
theorem Celantes_per_impossibile : [nullus M est P, omnis S est M] ⊨ nullus P est S :=
  per_impossibile_maiorem (alterutra_EI P S) (repugnant_EI M P)
    (transponere (mutare_conclusionem (Darii P S M) (conversio_simplex_I P M)))

/-- Febif**e**raxis: *Dabitis* to *Celarent*. -/
theorem Dabitis_per_impossibile : [omnis M est P, quidam S est M] ⊨ quidam P est S :=
  per_impossibile_minorem (alterutra_IE P S) (repugnant_IE S M)
    (transponere (mutare_conclusionem (Celarent M P S) (conversio_simplex_E M S)))

/-- Febifer**a**xis: *Fapesmo* to *Barbara*. -/
theorem Fapesmo_per_impossibile : [omnis M est P, nullus S est M] ⊨ quidam P non est S :=
  per_impossibile_minorem (alterutra_OA P S) (repugnant_EI S M)
    (transponere (mutare_conclusionem (Barbara M P S) (conversio_per_accidens_A M S)))

/-- Febiferax**i**s: *Frisesomorum* to *Darii*. -/
theorem Frisesomorum_per_impossibile : [quidam M est P, nullus S est M] ⊨ quidam P non est S :=
  per_impossibile_minorem (alterutra_OA P S) (repugnant_EI S M)
    (transponere (mutare_conclusionem (Darii M P S) (conversio_simplex_I M S)))

/-! ### *Obit terras*: the four moods of the second figure

"Take the contradictory of the conclusion and put it in place of the minor; together with the
major of the syllogism infer the contrary or contradictory of the conceded minor." -/

/-- **O**bit: *Cesare* to *Ferio*. -/
theorem Cesare_per_impossibile : [nullus P est M, omnis S est M] ⊨ nullus S est P :=
  per_impossibile_minorem (alterutra_EI S P) (repugnant_AO S M) (Ferio S P M)

/-- Ob**i**t: *Camestres* to *Darii*. -/
theorem Camestres_per_impossibile : [omnis P est M, nullus S est M] ⊨ nullus S est P :=
  per_impossibile_minorem (alterutra_EI S P) (repugnant_EI S M) (Darii S P M)

/-- T**e**rras: *Festino* to *Celarent*. -/
theorem Festino_per_impossibile : [nullus P est M, quidam S est M] ⊨ quidam S non est P :=
  per_impossibile_minorem (alterutra_OA S P) (repugnant_IE S M) (Celarent S P M)

/-- Terr**a**s: *Baroco* to *Barbara*.  This is its only reduction, given above. -/
theorem Baroco_per_impossibile : [omnis P est M, quidam S non est M] ⊨ quidam S non est P :=
  Baroco S M P

/-! ### *Spheramque quotannis*: the six moods of the third figure

"Take the contradictory of the conclusion and put it in place of the major; and with the same
minor infer the contradictory or the contrary of the conceded major."  The verse takes the
moods in the order *Darapti, Felapton, Disamis, Datisi, Bocardo, Ferison*. -/

/-- Sph**e**ramque: *Darapti* to *Celarent*, by a contrary. -/
theorem Darapti_per_impossibile : [omnis M est P, omnis M est S] ⊨ quidam S est P :=
  per_impossibile_maiorem (alterutra_IE S P) (repugnant_AE M P) (Celarent M S P)

/-- Spher**a**mque: *Felapton* to *Barbara*, by a contrary. -/
theorem Felapton_per_impossibile : [nullus M est P, omnis M est S] ⊨ quidam S non est P :=
  per_impossibile_maiorem (alterutra_OA S P) (repugnant_EA M P) (Barbara M S P)

/-- Spheramqu**e**: *Disamis* to *Celarent*. -/
theorem Disamis_per_impossibile : [quidam M est P, omnis M est S] ⊨ quidam S est P :=
  per_impossibile_maiorem (alterutra_IE S P) (repugnant_IE M P) (Celarent M S P)

/-- Qu**o**tannis: *Datisi* to *Ferio*. -/
theorem Datisi_per_impossibile : [omnis M est P, quidam M est S] ⊨ quidam S est P :=
  per_impossibile_maiorem (alterutra_IE S P) (repugnant_AO M P) (Ferio M S P)

/-- Quot**a**nnis: *Bocardo* to *Barbara*.  This is its only reduction, given above. -/
theorem Bocardo_per_impossibile : [quidam M non est P, omnis M est S] ⊨ quidam S non est P :=
  Bocardo S M P

/-- Quotann**i**s: *Ferison* to *Darii*. -/
theorem Ferison_per_impossibile : [nullus M est P, quidam M est S] ⊨ quidam S non est P :=
  per_impossibile_maiorem (alterutra_OA S P) (repugnant_EI M P) (Darii M S P)

end Reductio

end Thomistica
