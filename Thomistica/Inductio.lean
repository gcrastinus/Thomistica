import Thomistica.Suppositio
import Thomistica.Vocabulum

/-
# Induction: ascent and descent

John of St. Thomas, *Outlines of Formal Logic* III.2–3 (pp. 104–107) and III.13 (pp. 128–129).

Induction is "advance from sufficiently enumerated singulars to the universal", and descent
its opposite.  `Thomistica.Suppositio` characterizes the modes of supposition by quantifying
over supposita.  Here the singulars are *named*: an enumeration is a list of terms, "this S,
that S, …", and ascent and descent are consequences between a proposition with the common term
and a copulative or disjunctive proposition, or a proposition with a disjunct term, built from
the list.

Three of Poinsot's four kinds are treated: copulative, disjunctive and alternated.  *Collected*
ascent ("that one, and that one, etc. are twelve") needs collective predication and is left out.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Copulatives, disjunctives and disjunct terms of any length -/

/-! The definitions `Prp.verum`, `Prp.coniunctio`, `Prp.disiunctio` and `Trm.disiunctus` are in
`Basic`, so that `scholastice` can unfold them on a concrete list. -/

@[simp] theorem verum_coniunctio (M : Model ι) (l : List (Prp ι)) (t : M.Time) :
    M.Verum (.coniunctio l) t ↔ ∀ φ ∈ l, M.Verum φ t := by
  induction l with
  | nil => simp [Prp.coniunctio, Prp.verum, Model.Verum]
  | cons φ l ih => simp [Prp.coniunctio, Model.Verum, ih]

@[simp] theorem verum_disiunctio (M : Model ι) (l : List (Prp ι)) (t : M.Time) :
    M.Verum (.disiunctio l) t ↔ ∃ φ ∈ l, M.Verum φ t := by
  induction l with
  | nil => simp [Prp.disiunctio, Prp.verum, Model.Verum]
  | cons φ l ih => simp [Prp.disiunctio, Model.Verum, ih]

@[simp] theorem trueOf_disiunctus (M : Model ι) (l : List (Trm ι)) (t : M.Time) (u : M.Thing) :
    M.TrueOf (.disiunctus l) t u ↔ ∃ s ∈ l, M.TrueOf s t u := by
  induction l with
  | nil => simp [Trm.disiunctus, Model.TrueOf]
  | cons s l ih => simp [Trm.disiunctus, Model.TrueOf, ih]

theorem verum_disiunctio_map (M : Model ι) (f : Trm ι → Prp ι) (ss : List (Trm ι))
    (t : M.Time) : M.Verum (.disiunctio (ss.map f)) t ↔ ∃ s ∈ ss, M.Verum (f s) t := by
  rw [verum_disiunctio]
  constructor
  · rintro ⟨φ, hφ, hv⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hφ
    exact ⟨s, hs, hv⟩
  · rintro ⟨s, hs, hv⟩
    exact ⟨f s, List.mem_map.mpr ⟨s, hs, rfl⟩, hv⟩

/-! ## Enumerations -/

/-- The terms of `ss` are *under* `S` at `t`: each stands only for things `S` stands for.
"This man, that man" under "man". -/
def Model.Sub (M : Model ι) (ss : List (Trm ι)) (S : Trm ι) (t : M.Time) : Prop :=
  ∀ s ∈ ss, ∀ u, M.TrueOf s t u → M.TrueOf S t u

/-- The enumeration is *sufficient*: every suppositum of `S` is named. -/
def Model.Sufficiens (M : Model ι) (ss : List (Trm ι)) (S : Trm ι) (t : M.Time) : Prop :=
  ∀ u, M.TrueOf S t u → ∃ s ∈ ss, M.TrueOf s t u

/-- *Constantia*, or co-existence: each named singular is given. -/
def Model.Constantia (M : Model ι) (ss : List (Trm ι)) (t : M.Time) : Prop :=
  ∀ s ∈ ss, ∃ u, M.TrueOf s t u

/-- Sufficiency is what the proposition "every S is this or that or …" says. -/
theorem sufficiens_iff (M : Model ι) (ss : List (Trm ι)) (S : Trm ι) (t : M.Time)
    (hS : ∃ u, M.TrueOf S t u) :
    M.Sufficiens ss S t ↔ M.Verum (omnis S est (.disiunctus ss)) t := by
  simp [Model.Sufficiens, Model.Verum, hS]

variable (M : Model ι) (S P : Trm ι) (ss pp : List (Trm ι)) (t : M.Time)

/-! ## Copulative ascent and descent: distributive supposition (rule 1, p. 106)

"To a term that supposes distributively, the ascent and descent due is copulative":
*omnis homo est animal, ergo iste homo est animal, et ille homo est animal*. -/

/-- Copulative descent under the subject of a universal affirmative.  It needs co-existence:
"affirmative copulative descent without co-existence indicating the individuals it descends
to, is not formal consequence" (p. 128). -/
theorem descensus_copulativus (hsub : M.Sub ss S t) (hc : M.Constantia ss t)
    (h : M.Verum (omnis S est P) t) :
    M.Verum (.coniunctio (ss.map fun s => omnis s est P)) t := by
  simp only [verum_coniunctio, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun s hs => ⟨hc s hs, fun u hu => h.2 u (hsub s hs u hu)⟩

/-- Under a negative no co-existence is needed. -/
theorem descensus_copulativus_negativae (hsub : M.Sub ss S t)
    (h : M.Verum (nullus S est P) t) :
    M.Verum (.coniunctio (ss.map fun s => nullus s est P)) t := by
  simp only [verum_coniunctio, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun s hs ⟨u, hu, hP⟩ => h ⟨u, hsub s hs u hu, hP⟩

/-- **Induction.**  Copulative ascent from sufficiently enumerated singulars to the universal:
*hic ignis calefacit, et ille, et ille; ergo omnis ignis calefacit*. -/
theorem inductio (hsuf : M.Sufficiens ss S t) (hS : ∃ u, M.TrueOf S t u)
    (h : M.Verum (.coniunctio (ss.map fun s => omnis s est P)) t) :
    M.Verum (omnis S est P) t := by
  simp only [verum_coniunctio, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  refine ⟨hS, fun u hu => ?_⟩
  obtain ⟨s, hs, hsu⟩ := hsuf u hu
  exact (h s hs).2 u hsu

/-- Induction to a universal negative. -/
theorem inductio_negativa (hsuf : M.Sufficiens ss S t)
    (h : M.Verum (.coniunctio (ss.map fun s => nullus s est P)) t) :
    M.Verum (nullus S est P) t := by
  simp only [verum_coniunctio, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  rintro ⟨u, hu, hP⟩
  obtain ⟨s, hs, hsu⟩ := hsuf u hu
  exact h s hs ⟨u, hsu, hP⟩

/-- Induction is a *formal* consequence once the sufficiency of the enumeration is itself a
premise: "every S is this or that or …; this is P, and that is P, …; therefore every S is P".
Without that premise it is good only where "the matter is necessary" (p. 128). -/
theorem inductio_formalis (S P : Trm ι) (ss : List (Trm ι)) :
    [omnis S est (.disiunctus ss), .coniunctio (ss.map fun s => omnis s est P)] ⊨
      omnis S est P := by
  intro M t h
  have h₁ : M.Verum (omnis S est (.disiunctus ss)) t := h _ (by simp)
  have h₂ : M.Verum (.coniunctio (ss.map fun s => omnis s est P)) t := h _ (by simp)
  exact inductio M S P ss t (fun u hu => by simpa using h₁.2 u hu) h₁.1 h₂

/-! ## Disjunctive ascent and descent: determinate supposition (rule 2)

"To a term that supposes determinately, the ascent and descent due is disjunctive":
*quidam homo est albus, ergo iste homo est albus, vel ille homo est albus*. -/

/-- Disjunctive descent under the subject of a particular affirmative. -/
theorem descensus_disiunctivus (hsuf : M.Sufficiens ss S t)
    (h : M.Verum (quidam S est P) t) :
    M.Verum (.disiunctio (ss.map fun s => quidam s est P)) t := by
  obtain ⟨u, hu, hP⟩ := h
  obtain ⟨s, hs, hsu⟩ := hsuf u hu
  rw [verum_disiunctio_map]
  exact ⟨s, hs, u, hsu, hP⟩

/-- Disjunctive ascent: from any one singular. -/
theorem ascensus_disiunctivus (hsub : M.Sub ss S t)
    (h : M.Verum (.disiunctio (ss.map fun s => quidam s est P)) t) :
    M.Verum (quidam S est P) t := by
  rw [verum_disiunctio_map] at h
  obtain ⟨s, hs, u, hsu, hP⟩ := h
  exact ⟨u, hsub s hs u hsu, hP⟩

/-- The predicate of a particular affirmative is determinate too: *quidam homo est hoc album,
vel quidam homo est illud album*. -/
theorem descensus_disiunctivus_praedicati (hsuf : M.Sufficiens pp P t)
    (h : M.Verum (quidam S est P) t) :
    M.Verum (.disiunctio (pp.map fun p => quidam S est p)) t := by
  obtain ⟨u, hu, hP⟩ := h
  obtain ⟨p, hp, hpu⟩ := hsuf u hP
  rw [verum_disiunctio_map]
  exact ⟨p, hp, u, hu, hpu⟩

/-! ## Alternated ascent and descent: merely confused supposition (rule 3)

"*Every man is an animal*, the predicate *animal* is resolved alternately in this way: *Every
man is this or that or that animal*, so that the whole disjunction is the predicate." -/

/-- Alternated descent under the predicate of a universal affirmative. -/
theorem descensus_alternatus (hsuf : M.Sufficiens pp P t) (h : M.Verum (omnis S est P) t) :
    M.Verum (omnis S est (.disiunctus pp)) t :=
  ⟨h.1, fun u hu => by simpa using hsuf u (h.2 u hu)⟩

/-- Alternated ascent. -/
theorem ascensus_alternatus (hsub : M.Sub pp P t)
    (h : M.Verum (omnis S est (.disiunctus pp)) t) : M.Verum (omnis S est P) t := by
  refine ⟨h.1, fun u hu => ?_⟩
  obtain ⟨p, hp, hpu⟩ := (trueOf_disiunctus M pp t u).mp (h.2 u hu)
  exact hsub p hp u hpu

/-- Under the merely confused predicate "ascent is quite valid": *omnis homo est hoc animal,
vel omnis homo est illud animal; ergo omnis homo est animal* (p. 107). -/
theorem ascensus_disiunctivus_sub_confuso (hsub : M.Sub pp P t)
    (h : M.Verum (.disiunctio (pp.map fun p => omnis S est p)) t) :
    M.Verum (omnis S est P) t := by
  rw [verum_disiunctio_map] at h
  obtain ⟨p, hp, hS, hA⟩ := h
  exact ⟨hS, fun u hu => hsub p hp u (hA u hu)⟩

/-! ## The order of resolution (III.3, pp. 106–107)

"One ought first to descend under a term supposing determinately … before descending under the
distributed term.  Yet it is possible to descend immediately under the distributed." -/

/-- Descent under the distributed predicate of a particular negative is immediate:
*quidam homo non est albus, ergo quidam homo non est hoc album, et … non est illud album*. -/
theorem descensus_sub_praedicato_O (hsub : M.Sub pp P t)
    (h : M.Verum (quidam S non est P) t) :
    M.Verum (.coniunctio (pp.map fun p => quidam S non est p)) t := by
  simp only [verum_coniunctio, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun p hp hA => h ⟨hA.1, fun u hu => hsub p hp u (hA.2 u hu)⟩

/-- The subject of the particular negative is determinate, and its ascent is good:
*iste homo non est albus, ergo quidam homo non est albus*, given that he exists. -/
theorem ascensus_sub_subiecto_O (hsub : M.Sub ss S t)
    (h : M.Verum (.disiunctio (ss.map fun s => .et (quidam s est s) (nullus s est P))) t) :
    M.Verum (quidam S non est P) t := by
  rw [verum_disiunctio_map] at h
  obtain ⟨s, hs, ⟨u, hu, -⟩, hE⟩ := h
  exact fun hA => hE ⟨u, hu, hA.2 u (hsub s hs u hu)⟩

/-! ## The defects proper to induction (III.13, pp. 128–129) -/

namespace Inductio

vocabulum Res := homo, albus, petrus, paulus

/-- Two men, Peter (`true`) and Paul (`false`).  `omnesAlbi` says whether Paul is white as
well as Peter; `paulusEst` whether the name *paulus* stands for anything. -/
private noncomputable def mundus (omnesAlbi paulusEst : Bool) : Model Res :=
  Model.simplex Bool fun a u =>
    match a with
    | .homo => True
    | .albus => omnesAlbi = true ∨ u = true
    | .petrus => u = true
    | .paulus => paulusEst = true ∧ u = false

/-- Defect 1: "if affirmative copulative ascent takes place without sufficient singulars, the
consequence is not formal.  For it is possible that the instances that are not considered
block it."  Peter is white; not every man is. -/
theorem sine_sufficienti_enumeratione :
    ¬ [.coniunctio ([petrus].map fun s => omnis s est albus)] ⊨ omnis homo est albus := by
  refine non_sequitur (mundus false true) () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, mundus,
      albus, petrus]

/-- Defect 2: descent "without co-existence".  Every man is white, and yet *Paulus est albus*
is false where there is no Paul. -/
theorem sine_constantia :
    ¬ [omnis homo est albus] ⊨ .coniunctio ([petrus, paulus].map fun s => omnis s est albus) := by
  refine non_sequitur (mundus true false) () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, mundus,
      homo, albus, petrus, paulus]

/-- With co-existence added the descent is good. -/
theorem cum_constantia :
    [omnis homo est albus, omnis paulus est homo] ⊨ omnis paulus est albus := by scholastice

/-- Defect 5: "*Every man is an animal, therefore every man is this animal* … arguing from a
simple distribution to several determinates": disjunctive descent under a merely confused
term.  Here every man is white, and not every man is Peter, nor every man Paul. -/
theorem a_confusa_ad_determinatam :
    ¬ [omnis homo est albus] ⊨ .disiunctio ([petrus, paulus].map fun p => omnis homo est p) := by
  refine non_sequitur (mundus true true) () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, mundus,
      homo, albus, petrus, paulus]

/-- Defect 4: "arguing from several determinates to a single distribution" (p. 106: "*Some man
is not this white thing, nor this white thing, therefore some man is not white*").  Ascending
under the distributed predicate before the determinate subject. -/
theorem a_pluribus_determinatis :
    ¬ [.coniunctio ([petrus, paulus].map fun p => quidam homo non est p)] ⊨
        quidam homo non est albus := by
  refine non_sequitur (mundus true true) () ?_ ?_ <;>
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, mundus,
      homo, petrus, paulus]

end Inductio

end Thomistica
