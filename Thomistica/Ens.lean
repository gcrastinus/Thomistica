import Thomistica.Significatio
import Thomistica.Exemplar

/-
# Being: its senses, privations, substantial predication

SP §§III, VII, VIII and NAA VI.  The semantics fixes what the claims mean.  It does not decide
them: the unity of substantial form, the real distinction of essence and existence, and the
existence of subsistent forms are stated here as *definitions* of conditions on a model, so
that both they and their denials can be assumed and reasoned from (Klima's "aloofness").
-/

namespace Thomistica
open Thomistica

variable {ι : Type} (S : Trm ι)

/-! ## The senses of being -/

/-- What is a being in the primary sense is a real being. -/
theorem ens_primarium_reale : [quidam S est (.ens .primarius)] ⊨ quidam S est (.ens .realis) := by
  intro M t h
  simp only [List.mem_singleton, forall_eq, Model.Verum, Model.TrueOf] at *
  exact h.imp fun u hu => ⟨hu.1, M.subsistent_real hu.2⟩

/-- "Whatever is a being in the first sense is a being also in the second sense"
(2SN d. 34, q. 1, a. 1, quoted SP §III). -/
theorem ens_reale_rationis : [quidam S est (.ens .realis)] ⊨ quidam S est (.ens .rationis) := by
  intro M t h
  simp only [List.mem_singleton, forall_eq, Model.Verum, Model.TrueOf] at *
  exact h.imp fun u hu => ⟨hu.1, M.real_actual hu.2⟩

/-- "But not everything which is a being in the second sense is a being also in the first":
it is consistent that something is, in the sense of the copula, and is not a real being. -/
theorem ens_rationis_non_reale :
    Possibilis (ι := ι) (quidam (.ens .rationis) est non-(.ens .realis)) :=
  ⟨Model.entium Unit (fun _ => True) (fun _ => False) (fun _ => False)
      (fun _ h => h.elim) (fun _ h => h), (),
    by simp [Model.Verum, Model.TrueOf, Model.entium]⟩

/-- Likewise a real being need not subsist: accidents and inherent forms are *quo aliquid est*. -/
theorem ens_reale_non_primarium :
    Possibilis (ι := ι) (quidam (.ens .realis) est non-(.ens .primarius)) :=
  ⟨Model.entium Unit (fun _ => True) (fun _ => True) (fun _ => False)
      (fun _ h => h) (fun _ h => h.elim), (),
    by simp [Model.Verum, Model.TrueOf, Model.entium]⟩

/-- A real being has an actual act of being, and conversely (NAA VI). -/
theorem esse_entis_realis (M : Model ι) (t : M.Time) (u : M.Thing) :
    M.real t u ↔ M.Act t (M.esse u t) := (M.esse_actual t u).symm

/-! ## Privations (SP §§IV, VII and n. 72) -/

/-- `b` is the privative opposite of `s` ("blind" of "sighted"): `b` is true of a real subject
for which `s` is interpreted but in which the significate of `s` is not actual, and what `b`
signifies is never a real being. -/
structure Model.Privatio (M : Model ι) (b s : ι) : Prop where
  inest : ∀ t u, M.TrueOf (.atom b) t u ↔
    M.real t u ∧ M.sg s u t ≠ none ∧ ¬ M.TrueOf (.atom s) t u
  non_realis : ∀ t u f, M.sg b u t = some f → ¬ M.real t f

variable {M : Model ι} {b s : ι}

/-- SP (11): "A man is blind iff the blindness of a man is", in the sense of the copula. -/
theorem Model.Privatio.est (_ : M.Privatio b s) (t : M.Time) :
    M.Verum (quidam S est (.atom b)) t ↔
      M.Verum (quidam (.absDe b S) est (.ens .rationis)) t := EP M S b t

/-- No blindness is a real being: "blindness does not have being in things". -/
theorem Model.Privatio.nulla_realis (h : M.Privatio b s) (t : M.Time) :
    M.Verum (nullus (.abs b) est (.ens .realis)) t := by
  have := h.non_realis
  scholastice

/-- So the inference from "the blindness of an S is" to "the blindness of an S is a real being"
fails for every subject: the premise is true whenever an S is blind, the conclusion never. -/
theorem Model.Privatio.non_ens_reale (h : M.Privatio b s) (t : M.Time) :
    ¬ M.Verum (quidam (.absDe b S) est (.ens .realis)) t := by
  have := h.non_realis
  scholastice

/-- What is blind is not sighted. -/
theorem Model.Privatio.oppositio (h : M.Privatio b s) :
    M.Sequitur [quidam S est (.atom b)] (quidam S est non-(.atom s)) := by
  have h1 := h.inest
  have h2 := @Model.real_actual _ M
  simp only [Model.TrueOf, Model.Act] at h1
  scholastice

/-- The inference *secundum quid ad simpliciter* that is good by its matter (SP §VII):
"An animal is blind, so an animal is", because a privation is a lack in a determinate,
existing subject. -/
theorem Model.Privatio.subiectum_est (h : M.Privatio b s) :
    M.Sequitur [quidam S est (.atom b)] (quidam S est (.ens .realis)) := by
  have h1 := h.inest
  simp only [Model.TrueOf, Model.Act] at h1
  scholastice

/-! ## Substantial and accidental predication (NAA VI; SP nn. 95, 98) -/

/-- `P` is substantial to `u`: whenever `u` is a real being, the act of being of the form `P`
signifies in `u` is the very act of being of `u`. -/
def Model.Substantiale (M : Model ι) (a : ι) (u : M.Thing) : Prop :=
  ∀ t, M.real t u → ∃ f, M.sg a u t = some f ∧ M.esse f t = M.esse u t

/-- Otherwise `P` is accidental to `u`. -/
def Model.Accidentale (M : Model ι) (a : ι) (u : M.Thing) : Prop := ¬ M.Substantiale a u

/-- "If P is essential to u, then it is necessary that if u exists, then it is P" (NAA VI). -/
theorem Model.Substantiale.necessario {a : ι} {u : M.Thing} (h : M.Substantiale a u)
    (t : M.Time) (hu : M.real t u) : M.TrueOf (.atom a) t u := by
  obtain ⟨f, hf, he⟩ := h t hu
  obtain ⟨e, he', hact⟩ := (M.esse_actual t u).mpr hu
  have : M.real t f := (M.esse_actual t f).mp ⟨e, by rw [he, he'], hact⟩
  exact ⟨f, hf, M.real_actual this⟩

/-- **(EP\*)**, SP §VIII: for a substantial predicate, the form it signifies in a real `u` is
itself a real being, whose being is the being of `u`. -/
theorem Model.Substantiale.forma_realis {a : ι} {u : M.Thing} (h : M.Substantiale a u)
    (t : M.Time) (hu : M.real t u) : ∃ f, M.sg a u t = some f ∧ M.real t f ∧
      M.esse f t = M.esse u t := by
  obtain ⟨f, hf, he⟩ := h t hu
  obtain ⟨e, he', hact⟩ := (M.esse_actual t u).mpr hu
  exact ⟨f, hf, (M.esse_actual t f).mp ⟨e, by rw [he, he'], hact⟩, he⟩

/-- A substantial predicate is true of a thing at every index at which the thing is real:
in particular "S is P, so S was P whenever S was". -/
theorem Model.Substantiale.semper {a : ι} {u : M.Thing} (h : M.Substantiale a u) :
    ∀ t, M.TrueOf (.ens .realis) t u → M.TrueOf (.atom a) t u := fun t hu => h.necessario t hu

/-! ### Metaphysical theses, statable but not decided by the semantics -/

/-- The thesis of the unity of substantial form (NAA VI): all substantial predicates of a thing
signify the same form in it. -/
def Model.UnitasFormae (M : Model ι) : Prop :=
  ∀ a c u t, M.Substantiale a u → M.Substantiale c u → M.real t u → M.sg a u t = M.sg c u t

/-- The real distinction of essence and existence in `u`, with respect to the term `a`:
what `a` signifies in `u` is never its act of being. -/
def Model.DistinctioRealis (M : Model ι) (a : ι) (u : M.Thing) : Prop :=
  ∀ t, M.real t u → M.sg a u t ≠ M.esse u t

/-- `u` is simple with respect to `a`: what `a` signifies in `u`, the act of being of `u`, and
`u` itself are the same (SP §VIII and n. 100: *ipsum esse subsistens*). -/
def Model.Simplex (M : Model ι) (a : ι) (u : M.Thing) : Prop :=
  ∀ t, M.sg a u t = some u ∧ M.esse u t = some u

/-- In a simple being the nature is substantial. -/
theorem Model.Simplex.substantiale {a : ι} {u : M.Thing} (h : M.Simplex a u) :
    M.Substantiale a u := fun t _ => ⟨u, (h t).1, rfl⟩

/-- In a simple being essence and existence are not really distinct. -/
theorem Model.Simplex.non_distinctio {a : ι} {u : M.Thing} (h : M.Simplex a u)
    (t : M.Time) (hu : M.real t u) : ¬ M.DistinctioRealis a u :=
  fun hd => hd t hu ((h t).1.trans (h t).2.symm)

/-- "God is deity, and deity is God" (SP n. 48): in a simple being the concrete and the abstract
term are truly predicated of each other. -/
theorem Model.Simplex.deus_est_deitas {a : ι} {u : M.Thing} (h : M.Simplex a u)
    (t : M.Time) (hu : M.real t u) :
    M.Verum (quidam (.atom a) est (.abs a)) t ∧ M.Verum (quidam (.abs a) est (.atom a)) t :=
  concretum_de_abstracto M a t u (h t).1 (h.substantiale.necessario t hu)

/-- **(E₁P)**, SP §VII: if the form signified is subsistent, then "S's [P] is" is true in the
primary sense of being, the form being *quod est* and not only *quo aliquid est*. -/
theorem forma_subsistens (M : Model ι) (a : ι) (t : M.Time) (u f : M.Thing)
    (hS : M.TrueOf S t u) (hf : M.sg a u t = some f) (hsub : M.subsistent t f) :
    M.Verum (quidam (.absDe a S) est (.ens .primarius)) t :=
  ⟨f, ⟨M.real_actual (M.subsistent_real hsub), u, hS, hf⟩, hsub⟩

/-- **(E₍₁₎P)**: if no form signified by `a` subsists, "S's [P] is" is never true in the
primary sense, though it is true in the sense of the copula whenever an S is P. -/
theorem forma_inhaerens (M : Model ι) (a : ι) (t : M.Time)
    (h : ∀ u f, M.sg a u t = some f → ¬ M.subsistent t f) :
    M.Verum (nullus (.absDe a S) est (.ens .primarius)) t := by
  scholastice

/-! ## Essential and simple terms

The two conditions above are about one thing.  As assumptions on a *term* they say: whatever the
term is ever true of, at any time or in any situation, it is substantial to, or is simple with
respect to.  These are the assumptions the web page lets one tick. -/

/-- The term `a` is essential to whatever it is ever true of. -/
def Model.Essentialis (M : Model ι) (a : ι) : Prop :=
  ∀ u, (∃ t, M.TrueOf (.atom a) t u) → M.Substantiale a u

/-- Whatever the term `a` is ever true of is simple with respect to it. -/
def Model.TerminusSimplex (M : Model ι) (a : ι) : Prop :=
  ∀ u, (∃ t, M.TrueOf (.atom a) t u) → M.Simplex a u

/-- What an essential term comes to in the language of terms: a thing it is ever true of is,
whenever it is a real being, such that the form the term signifies in it is a real being too. -/
theorem Model.Essentialis.consequens {a : ι} (h : M.Essentialis a) (u : M.Thing) (t t' : M.Time)
    (hu : M.TrueOf (.atom a) t' u) (hr : M.real t u) : ∃ f, M.sg a u t = some f ∧ M.real t f := by
  obtain ⟨f, hf, hre, _⟩ := (h u ⟨t', hu⟩).forma_realis t hr
  exact ⟨f, hf, hre⟩

/-- What a simple term comes to: in a thing it is ever true of it signifies that very thing,
which is a real being exactly when it is at all. -/
theorem Model.TerminusSimplex.consequens {a : ι} (h : M.TerminusSimplex a) (u : M.Thing)
    (t t' : M.Time) (hu : M.TrueOf (.atom a) t' u) :
    M.sg a u t = some u ∧ (M.real t u ↔ M.actual t u) := by
  have hs := h u ⟨t', hu⟩ t
  refine ⟨hs.1, ?_⟩
  rw [← M.esse_actual t u, hs.2]
  exact ⟨fun ⟨e, he, ha⟩ => by cases he; exact ha, fun ha => ⟨u, rfl, ha⟩⟩

/-- A simple term is essential. -/
theorem Model.TerminusSimplex.essentialis {a : ι} (h : M.TerminusSimplex a) : M.Essentialis a :=
  fun u hu => (h u hu).substantiale

end Thomistica
