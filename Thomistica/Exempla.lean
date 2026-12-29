import Thomistica.Syllogismus
import Thomistica.SecundumQuid
import Thomistica.Ampliatio
import Thomistica.Suppositio
import Thomistica.Vocabulum
import Thomistica.Appellatio
import Thomistica.Exponibilia
import Thomistica.Consequentia

/-
# Worked examples

How to use the system.  There are three kinds of check.

1. **Formal validity.**  State `[premises] ⊨ conclusion` and prove it with `scholastice`, or
   cite a named mood.  This holds for every interpretation of the terms.
2. **Material consequence.**  Add hypotheses about what the terms signify in a model `M`
   (a predication is *per se*, a term is singular, a term is privative) and prove
   `M.Sequitur [premises] conclusion`.
3. **Invalidity.**  Build a small model in which the premises are true and the conclusion
   false, and apply `non_sequitur`.
-/

namespace Thomistica.Exempla
open Thomistica

/-! ## 1. Formal validity -/

vocabulum Voc := homo, animal, lapis, albus, socrates, species

example : [omnis animal est (.ens .primarius), omnis homo est animal] ⊨
    omnis homo est (.ens .primarius) := Barbara _ _ _

example : [nullus lapis est animal, omnis homo est animal] ⊨ nullus homo est lapis := by
  scholastice

/-- A sorites: the tactic is not limited to the named moods. -/
example : [omnis homo est animal, omnis animal est (.ens .realis), quidam albus est homo] ⊨
    quidam albus est (.ens .realis) := by scholastice

/-- A compound proposition. -/
example : [.vel (nullus homo est albus) (omnis homo est animal), quidam homo est albus] ⊨
    quidam animal est albus := by scholastice

/-! ## 2. Material consequence

NAA VII, inference (II): "Socrates is a man, man is an animal, so Socrates is an animal" is not
formally valid, the major being indefinite; but it is good where "man is an animal" is a
*per se* predication, true of every man at every index. -/

/-- Not formally valid. -/
theorem II_non_formalis :
    ¬ [quidam socrates est homo, quidam homo est animal] ⊨ quidam socrates est animal := by
  refine non_sequitur (Model.simplex Bool fun a u =>
    match a with
    | .socrates => u = true
    | .homo => True
    | .animal => u = false
    | _ => False) () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione]

/-- Good by the meaning of the terms, given the *per se* predication. -/
theorem II_materialis (M : Model Voc) (perSe : ∀ t u, M.TrueOf homo t u → M.TrueOf animal t u) :
    M.Sequitur [quidam socrates est homo, quidam homo est animal]
      (quidam socrates est animal) := by
  simp only [Model.TrueOf] at perSe
  scholastice

/-! ## 3. *Socrates est species* (NAA VII)

"Socrates is a man; man is a species; so Socrates is a species."  In the second premise *homo*
stands in simple supposition, for the concept; so there are four terms. -/

/-- The things of a small model: Socrates, a mind, and that mind's concept of man. -/
inductive Res | socrates | mens | conceptusHominis
  deriving DecidableEq

/-- Socrates is a man; the mind has a concept of man; that concept is a species. -/
def mundusLogicus : Model Voc where
  Thing := Res
  Time := Unit
  before _ _ := False
  actual _ _ := True
  real _ _ := True
  subsistent _ u := u = .socrates
  real_actual _ := trivial
  subsistent_real _ := trivial
  sg a u _ :=
    match a, u with
    | .socrates, .socrates => some .socrates
    | .homo, .socrates => some .socrates
    | .animal, .socrates => some .socrates
    | .species, .conceptusHominis => some .conceptusHominis
    | _, _ => none
  esse u _ := some u
  esse_actual := by simp
  mind u := u = .mens
  concept a m _ :=
    match a, m with
    | .homo, .mens => some .conceptusHominis
    | _, _ => none
  word _ := none

/-- The paralogism is invalid: both premises are true and the conclusion false. -/
theorem socrates_non_est_species :
    ¬ [quidam socrates est homo, quidam (.simplex .homo) est species] ⊨
        quidam socrates est species := by
  refine non_sequitur mundusLogicus () ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨.socrates, ⟨.socrates, rfl, trivial⟩, ⟨.socrates, rfl, trivial⟩⟩,
      ⟨.conceptusHominis, ⟨trivial, .mens, rfl, rfl⟩, ⟨.conceptusHominis, rfl, trivial⟩⟩⟩
  · rintro ⟨u, ⟨f, hf, -⟩, ⟨g, hg, -⟩⟩
    cases u <;> simp [mundusLogicus] at hf hg

/-- With *homo* in personal supposition and a universal major, the form is Darii. -/
example : [omnis homo est animal, quidam socrates est homo] ⊨ quidam socrates est animal :=
  Darii _ _ _

/-! ## 4. Blindness: privation, being of reason, substance and accident (SP §VII)

A model with Homer (blind) and Plato (sighted).  Humanities and acts of being are entities
distinct from the men, as in Aquinas's own metaphysics; Homer's sight is signifiable but not
actual; Homer's blindness is actual but not real. -/

vocabulum V := vir, videns, caecus, homerus

inductive Ens
  | homerus | plato
  | humanitasHomeri | humanitasPlatonis
  | esseHomeri | essePlatonis
  | visusPlatonis | visusHomeri
  | caecitasHomeri
  deriving DecidableEq

open Ens in
def mundus : Model V where
  Thing := Ens
  Time := Unit
  before _ _ := False
  actual _ u := u ≠ visusHomeri
  real _ u := u ≠ visusHomeri ∧ u ≠ caecitasHomeri
  subsistent _ u := u = .homerus ∨ u = plato
  real_actual h := h.1
  subsistent_real h := by rcases h with h | h <;> subst h <;> simp
  sg a u _ :=
    match a, u with
    | .vir, .homerus => some humanitasHomeri
    | .vir, .plato => some humanitasPlatonis
    | .videns, .plato => some visusPlatonis
    | .videns, .homerus => some visusHomeri
    | .caecus, .homerus => some caecitasHomeri
    | .homerus, .homerus => some .homerus
    | _, _ => none
  esse u _ :=
    match u with
    | .homerus | humanitasHomeri | esseHomeri => some esseHomeri
    | plato | humanitasPlatonis | essePlatonis => some essePlatonis
    | visusPlatonis => some visusPlatonis
    | _ => none
  esse_actual := by intro t u; cases u <;> simp
  mind _ := False
  concept _ _ _ := none
  word _ := none

/-- "Blind" is the privative opposite of "sighted" in this model. -/
theorem caecus_privatio : mundus.Privatio .caecus .videns where
  inest := by intro t u; cases u <;> simp [mundus, Model.TrueOf, Model.Act]
  non_realis := by
    intro t u f h
    cases u <;> simp [mundus] at h <;> cases h <;> simp [mundus]

/-- *Homerus est caecus.* -/
theorem homerus_est_caecus : mundus.Verum (quidam homerus est caecus) () :=
  ⟨.homerus, ⟨.homerus, rfl, by simp [mundus]⟩, ⟨.caecitasHomeri, rfl, by simp [mundus]⟩⟩

/-- So Homer's blindness *is*, in the sense of the copula. -/
theorem caecitas_homeri_est :
    mundus.Verum (quidam (.absDe .caecus homerus) est (.ens .rationis)) () :=
  (caecus_privatio.est homerus ()).mp homerus_est_caecus

/-- But it is not a real being: the step from *ens rationis* to *ens reale* fails. -/
theorem caecitas_homeri_non_est_realis :
    ¬ mundus.Verum (quidam (.absDe .caecus homerus) est (.ens .realis)) () :=
  caecus_privatio.non_ens_reale homerus ()

/-- And Homer himself is a real being ("an animal is blind, so an animal is"). -/
theorem homerus_est : mundus.Verum (quidam homerus est (.ens .realis)) () :=
  caecus_privatio.subiectum_est homerus () (by simpa using homerus_est_caecus)

/-- A sight is a real being, but not a being in the primary sense: it is that *by which*
something is sighted, not that *which* is. -/
theorem visus_est_realis_non_subsistens :
    mundus.Verum (quidam (.abs .videns) est (.ens .realis)) () ∧
      mundus.Verum (nullus (.abs .videns) est (.ens .primarius)) () := by
  refine ⟨⟨.visusPlatonis, ⟨by simp [mundus], .plato, rfl⟩, by simp [mundus, Model.TrueOf]⟩, ?_⟩
  rintro ⟨f, ⟨-, u, hu⟩, hf⟩
  cases u <;> simp [mundus] at hu <;> cases hu <;> simp [mundus, Model.TrueOf] at hf

/-- "Man" is substantial to Homer: his humanity is by his own act of being. -/
theorem vir_substantiale : mundus.Substantiale .vir .homerus :=
  fun _ _ => ⟨.humanitasHomeri, rfl, rfl⟩

/-- "Sighted" is accidental to Plato: his sight has an act of being other than his. -/
theorem videns_accidentale : mundus.Accidentale .videns .plato := by
  intro h
  obtain ⟨f, hf, he⟩ := h () (by simp [mundus])
  simp [mundus] at hf
  cases hf
  simp [mundus] at he

/-- Essence and existence are really distinct in Homer. -/
theorem distinctio_in_homero : mundus.DistinctioRealis .vir .homerus := by
  intro t _; simp [mundus]

/-- *Nullus homo est humanitas*: here what "man" supposits for is never what it signifies. -/
theorem nullus_vir_est_humanitas : mundus.Verum (nullus vir est (.abs .vir)) () := by
  apply concretum_negatur_de_abstracto
  intro u u' hu
  cases u <;> cases u' <;> simp_all [mundus, Model.TrueOf, Model.Act]

/-! ## 5. Coextensive but not synonymous (NAA V §2: "trilateral", "triangular") -/

open Classical in
/-- Two distinct simple terms may be true of exactly the same things and yet signify
different forms in them. -/
theorem coextensiva_non_synonyma {ι : Type} (a c : ι) (h : a ≠ c) :
    ∃ M : Model ι, M.Coextensiva (.atom a) (.atom c) ∧ ¬ M.Synonyma a c := by
  refine ⟨{ Thing := Bool, Time := Unit, before := fun _ _ => False, actual := fun _ _ => True,
            real := fun _ _ => True, subsistent := fun _ _ => True,
            real_actual := id, subsistent_real := id,
            sg := fun x _ _ => if x = a then some true else some false,
            esse := fun u _ => some u, esse_actual := by simp,
            mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }, ?_, ?_⟩
  · intro t u; simp [Model.TrueOf, Model.Act, Ne.symm h]
  · intro hs
    have := congrFun (congrFun hs true) ()
    simp [Ne.symm h] at this

/-! ## 6. John of St. Thomas: exponibles, appellation, consequence -/

vocabulum Summulae := vivens, rationalis, risibilis, irrationalis, logicus, magnus, creatura

/-- *Tantum rationale est risibile, ergo omne risibile est rationale* (JST II.24). -/
example : [tantum rationalis est risibilis] ⊨ omnis risibilis est rationalis := by scholastice

/-- An exclusive as the minor of a syllogism: only the rational is risible, every risible
thing is a living thing; so some living thing is rational. -/
example : [tantum rationalis est risibilis, omnis risibilis est vivens] ⊨
    quidam vivens est rationalis := by scholastice

/-- *Omne vivens praeter rationale est irrationale, ergo quoddam vivens non est irrationale*. -/
example : [omnis vivens praeter rationalis est irrationalis] ⊨
    quidam vivens non est irrationalis := by scholastice

/-- A reduplicative with its exponents: what is risible inasmuch as rational is risible, and
is so necessarily for as long as it is rational. -/
example : [omnis vivens inquantum rationalis est risibilis] ⊨
    .et (omnis vivens est risibilis) (.necesse (.quia rationalis risibilis)) := by scholastice

/-- *Est magnus logicus, ergo est logicus*: good.  That he is therefore *magnus* is refuted in
`magnus_logicus_non_magnus`. -/
example : [omnis vivens est (.appellans magnus .logicus)] ⊨ omnis vivens est logicus := by
  scholastice

example : ¬ [quidam logicus est (.appellans magnus .logicus)] ⊨ quidam logicus est magnus :=
  magnus_logicus_non_magnus _ _ (by decide)

/-- A chain of consequences closed by the rule *a primo ad ultimum* (JST III.11). -/
example : [tantum rationalis est risibilis] ⊨ quidam rationalis est risibilis :=
  a_primo_ad_ultimum (tantum_convertitur _ _) (conversio_per_accidens_A _ _)

end Thomistica.Exempla
