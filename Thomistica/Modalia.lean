import Thomistica.Ampliatio
import Thomistica.Exemplar

/-
# Modal propositions: opposition, equipollence, reduction

John of St. Thomas, *Outlines of Formal Logic* II.20–22 (pp. 87–95).

The four modes are *possibile*, *contingens*, *impossibile*, *necesse*.  "Here contingent is
taken to mean the same as possible … it is taken for what can be sometimes, prescinding from
defectibility" (p. 89).  *Necesse* and *impossibile* are universal, "because what fits
necessarily, fits every one of them and always"; *possibile* and *contingens* are particular.
In the semantics this is literal: the modes quantify over the indices of the model.

A modal is *composite* when the mode is predicated of the whole dictum (`Prp.possibile φ`), and
*divided* when it bears on the copula (`omnis S est (.possibile P)`).  The difference of the
composite and the divided sense is proved in `Thomistica.Ampliatio` (`sensus_compositus`,
`sensus_divisus`, `fallacia_compositionis`).
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Quality: the four vowels (p. 90)

*E dictum negat, Ique modum, nihil A, sed U totum.* -/

/-- The four modes. -/
inductive Modus | possibile | contingens | impossibile | necesse
  deriving DecidableEq, Repr

/-- The four combinations of affirmation and negation in mode and dictum. -/
inductive Vocalis
  /-- Affirmative in mode and dictum. -/
  | A
  /-- Negative in dictum, affirmative in mode. -/
  | E
  /-- Negative in mode, affirmative in dictum. -/
  | I
  /-- Negative in both. -/
  | U
  deriving DecidableEq, Repr

/-- The mode applied affirmatively to a dictum. -/
def Modus.applica : Modus → Prp ι → Prp ι
  | .possibile, φ => .possibile φ
  | .contingens, φ => .possibile φ
  | .impossibile, φ => .neg (.possibile φ)
  | .necesse, φ => .necesse φ

/-- The composite modal with mode `m`, quality `v` and dictum `φ`.  `modalis .necesse .E φ` is
"it is necessary for Peter not to run"; `modalis .necesse .I φ` is "it is not necessary for
Peter to run". -/
def Prp.modalis (m : Modus) : Vocalis → Prp ι → Prp ι
  | .A, φ => m.applica φ
  | .E, φ => m.applica (.neg φ)
  | .I, φ => .neg (m.applica φ)
  | .U, φ => .neg (m.applica (.neg φ))

/-! ## The four words (pp. 91–92)

*Amabimus, edentuli, illiace, purpurea*: the vowels of each word give, in order, the quality
for *possibile*, *contingens*, *impossibile*, *necesse*. -/

def amabimus : Modus → Vocalis
  | .possibile => .A | .contingens => .A | .impossibile => .I | .necesse => .U
def edentuli : Modus → Vocalis
  | .possibile => .E | .contingens => .E | .impossibile => .U | .necesse => .I
def illiace : Modus → Vocalis
  | .possibile => .I | .contingens => .I | .impossibile => .A | .necesse => .E
def purpurea : Modus → Vocalis
  | .possibile => .U | .contingens => .U | .impossibile => .E | .necesse => .A

/-- Every line of *amabimus* says that the dictum is possible. -/
theorem amabimus_iff (M : Model ι) (m : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (amabimus m) φ) t ↔ M.Verum (.possibile φ) t := by
  cases m <;> simp [Prp.modalis, Modus.applica, amabimus, Prp.necesse, Model.Verum]

/-- Every line of *edentuli* says that the dictum can fail. -/
theorem edentuli_iff (M : Model ι) (m : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (edentuli m) φ) t ↔ M.Verum (.possibile (.neg φ)) t := by
  cases m <;> simp [Prp.modalis, Modus.applica, edentuli, Prp.necesse, Model.Verum]

/-- Every line of *illiace* says that the dictum is impossible. -/
theorem illiace_iff (M : Model ι) (m : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (illiace m) φ) t ↔ M.Verum (.neg (.possibile φ)) t := by
  cases m <;> simp [Prp.modalis, Modus.applica, illiace, Prp.necesse, Model.Verum]

/-- Every line of *purpurea* says that the dictum is necessary. -/
theorem purpurea_iff (M : Model ι) (m : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (purpurea m) φ) t ↔ M.Verum (.necesse φ) t := by
  cases m <;> simp [Prp.modalis, Modus.applica, purpurea, Prp.necesse, Model.Verum]

/-! ## Equipollence

"The four in any one schema are equipollent among themselves." -/

theorem aequipollentia_amabimus (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (amabimus m) φ) t ↔ M.Verum (.modalis m' (amabimus m') φ) t := by
  rw [amabimus_iff, amabimus_iff]

theorem aequipollentia_edentuli (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (edentuli m) φ) t ↔ M.Verum (.modalis m' (edentuli m') φ) t := by
  rw [edentuli_iff, edentuli_iff]

theorem aequipollentia_illiace (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (illiace m) φ) t ↔ M.Verum (.modalis m' (illiace m') φ) t := by
  rw [illiace_iff, illiace_iff]

theorem aequipollentia_purpurea (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (purpurea m) φ) t ↔ M.Verum (.modalis m' (purpurea m') φ) t := by
  rw [purpurea_iff, purpurea_iff]

/-- The example of p. 91: "*For Peter to run is impossible, It is not possible for Peter to run,
It is necessary for Peter not to run*" are equipollent. -/
example (M : Model ι) (φ : Prp ι) (t : M.Time) :
    (M.Verum (.neg (.possibile φ)) t ↔ M.Verum (.necesse (.neg φ)) t) :=
  aequipollentia_illiace M .possibile .necesse φ t

/-! ## Opposition

"There is contrariety between *purpurea* and *illiace*; subcontrariety between *amabimus* and
*edentuli*; contradiction between *purpurea* and *edentuli*, and between *amabimus* and
*illiace*."  The laws hold of any line of one word against any line of the other. -/

/-- *Purpurea* and *illiace* are contraries: never true together. -/
theorem contrariae_modales (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    ¬ (M.Verum (.modalis m (purpurea m) φ) t ∧ M.Verum (.modalis m' (illiace m') φ) t) := by
  rw [purpurea_iff, illiace_iff]
  simp only [Prp.necesse, Model.Verum]
  rintro ⟨h₁, h₂⟩
  exact h₁ ⟨t, fun h => h₂ ⟨t, h⟩⟩

/-- But they can be false together, in contingent matter. -/
theorem contrariae_modales_simul_falsae :
    ∃ (M : Model ι) (t : M.Time) (φ : Prp ι),
      ¬ M.Verum (.necesse φ) t ∧ ¬ M.Verum (.neg (.possibile φ)) t := by
  let M : Model ι :=
    { Thing := Unit, Time := Bool, before := fun _ _ => False
      actual := fun t _ => t = false, real := fun t _ => t = false, subsistent := fun _ _ => False
      real_actual := fun h => h, subsistent_real := fun h => h.elim
      sg := fun _ _ _ => none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine ⟨M, true, quidam (.ens .realis) est (.ens .realis), ?_, ?_⟩ <;>
    simp [Model.Verum, Model.TrueOf, Prp.necesse, M]

/-- *Amabimus* and *edentuli* are subcontraries: never false together. -/
theorem subcontrariae_modales (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time) :
    M.Verum (.modalis m (amabimus m) φ) t ∨ M.Verum (.modalis m' (edentuli m') φ) t := by
  rw [amabimus_iff, edentuli_iff]
  simp only [Model.Verum]
  by_cases h : M.Verum φ t
  · exact .inl ⟨t, h⟩
  · exact .inr ⟨t, h⟩

/-- *Purpurea* and *edentuli* are contradictories. -/
theorem contradictoriae_purpurea_edentuli (M : Model ι) (m m' : Modus) (φ : Prp ι)
    (t : M.Time) :
    M.Verum (.modalis m (purpurea m) φ) t ↔ ¬ M.Verum (.modalis m' (edentuli m') φ) t := by
  rw [purpurea_iff, edentuli_iff]
  simp only [Prp.necesse, Model.Verum]

/-- *Amabimus* and *illiace* are contradictories. -/
theorem contradictoriae_amabimus_illiace (M : Model ι) (m m' : Modus) (φ : Prp ι)
    (t : M.Time) :
    M.Verum (.modalis m (amabimus m) φ) t ↔ ¬ M.Verum (.modalis m' (illiace m') φ) t := by
  rw [amabimus_iff, illiace_iff]
  simp only [Model.Verum, Classical.not_not]

/-- *Amabimus* is subaltern to *purpurea*: what is necessary is possible. -/
theorem subalternatio_purpurea_amabimus (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time)
    (h : M.Verum (.modalis m (purpurea m) φ) t) : M.Verum (.modalis m' (amabimus m') φ) t := by
  rw [purpurea_iff] at h
  rw [amabimus_iff]
  simp only [Prp.necesse, Model.Verum] at h ⊢
  exact ⟨t, Classical.byContradiction fun hn => h ⟨t, hn⟩⟩

/-- *Edentuli* is subaltern to *illiace*: what is impossible can fail to be. -/
theorem subalternatio_illiace_edentuli (M : Model ι) (m m' : Modus) (φ : Prp ι) (t : M.Time)
    (h : M.Verum (.modalis m (illiace m) φ) t) : M.Verum (.modalis m' (edentuli m') φ) t := by
  rw [illiace_iff] at h
  rw [edentuli_iff]
  simp only [Model.Verum] at h ⊢
  exact ⟨t, fun hφ => h ⟨t, hφ⟩⟩

/-! ## Divided modals with a common term (pp. 92–94)

Here "two quantities come together, one from the dictum and the other from the mode".  The
predicates are `P.necessario`, `.possibile P`, `P.impossibiliter` of `Basic`.

The negative forms are read as the library reads all negatives: as contradictories of
affirmatives, so true when the subject is empty.  "*Every man impossibly argues*" is thus
*nullus homo est possibiliter disputans*, and "*Some man possibly does not argue*" is
*quidam homo non est necessario disputans*. -/

/-- What is necessarily P is possibly P: the present index is one of the cases. -/
theorem necessario_possibile (M : Model ι) (P : Trm ι) (t : M.Time) (u : M.Thing)
    (h : M.TrueOf P.necessario t u) : M.TrueOf (.possibile P) t u := by scholastice

/-- Schema 1: universal in dictum and mode.  The two are "contraries without qualification":
never true together. -/
theorem divisae_contrariae (M : Model ι) (S P : Trm ι) (t : M.Time) :
    ¬ (M.Verum (omnis S est P.necessario) t ∧ M.Verum (nullus S est (.possibile P)) t) := by scholastice

/-- Schema 1: the particulars in dictum and mode are "subcontraries without qualification":
they are not false together. -/
theorem divisae_subcontrariae (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (quidam S est (.possibile P)) t ∨ M.Verum (quidam S non est P.necessario) t := by scholastice

/-- Schema 1: "along the transverse they are contradictories without qualification". -/
theorem divisae_contradictoriae_necessario (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (omnis S est P.necessario) t ↔ ¬ M.Verum (quidam S non est P.necessario) t := by
  simp only [Model.Verum, Classical.not_not]

theorem divisae_contradictoriae_impossibiliter (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (nullus S est (.possibile P)) t ↔ ¬ M.Verum (quidam S est (.possibile P)) t := by
  simp only [Model.Verum]

/-- Schema 1: the lower two "are without qualification subalterns to the first two". -/
theorem divisae_subalternatio (S P : Trm ι) :
    [omnis S est P.necessario] ⊨ quidam S est (.possibile P) := by scholastice

theorem divisae_subalternatio_negativa (S P : Trm ι) :
    [nullus S est (.possibile P)] ⊨ quidam S non est P.necessario := by scholastice

/-- "Every man impossibly argues" is equipollent to the affirmative with the mode in the
predicate, given that there are men. -/
theorem impossibiliter_cum_constantia (S P : Trm ι) :
    [nullus S est (.possibile P), quidam S est S] ⊨ omnis S est P.impossibiliter := by
  scholastice

/-- Schema 2: universals in dictum and not in mode.  "*Every man possibly argues, Every man
possibly does not argue* … are not contraries among themselves; contrariety is blocked by the
particular mode *possibly*": both can be true. -/
theorem possibiliter_non_contrariae [DecidableEq ι] (s p : ι) (h : s ≠ p) :
    Possibilis (.et (omnis (.atom s) est (.possibile (.atom p)))
      (omnis (.atom s) est (.possibile (.aliud (.atom p))))) := by
  -- One thing, always s; p at one index and not at the other.
  refine ⟨Model.exExtensione Unit Bool (fun _ _ => False) (fun _ _ => True)
    (fun c t _ => c = s ∨ t = true), true, ?_⟩
  simp only [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione]
  refine ⟨⟨⟨(), by simp⟩, fun _ _ => ⟨true, by simp⟩⟩, ⟨(), by simp⟩, fun _ _ => ⟨false, ?_⟩⟩
  simp [Ne.symm h]

/-- Schema 3: universal in mode, particular in dictum.  "*Some man necessarily argues, Some man
impossibly argues* are disparate": both can be true, of different men. -/
theorem particulares_disparatae [DecidableEq ι] (s p : ι) (h : s ≠ p) :
    Possibilis (.et (quidam (.atom s) est (Trm.atom p).necessario)
      (quidam (.atom s) est (Trm.atom p).impossibiliter)) := by
  refine ⟨Model.exExtensione Bool Unit (fun _ _ => False) (fun _ _ => True)
    (fun c _ u => c = s ∨ u = true), (), ?_⟩
  simp only [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Trm.necessario,
    Trm.impossibiliter]
  refine ⟨⟨true, by simp, ?_⟩, ⟨false, by simp, ?_⟩⟩ <;> simp [Ne.symm h]

/-- Schema 3: "considered transversely they are contradictories": *quidam homo necessario
disputat* against "every man possibly does not argue", given that there are men. -/
theorem transversae_necessario (S P : Trm ι) :
    [quidam S est S, .neg (quidam S est P.necessario)] ⊨
      omnis S est (.possibile (.aliud P)) := by scholastice

theorem transversae_necessario' (S P : Trm ι) :
    [omnis S est (.possibile (.aliud P))] ⊨ .neg (quidam S est P.necessario) := by scholastice

/-- And *quidam homo impossibiliter disputat* against *omnis homo possibiliter disputat*. -/
theorem transversae_impossibiliter (S P : Trm ι) :
    [quidam S est S, .neg (quidam S est P.impossibiliter)] ⊨ omnis S est (.possibile P) := by
  scholastice

theorem transversae_impossibiliter' (S P : Trm ι) :
    [omnis S est (.possibile P)] ⊨ .neg (quidam S est P.impossibiliter) := by scholastice

/-- "These are contraries according to mode: *Every man necessarily argues, Some man impossibly
argues*." -/
theorem contrariae_secundum_modum (S P : Trm ι) :
    [omnis S est P.necessario] ⊨ .neg (quidam S est P.impossibiliter) := by scholastice

/-- "And these are contrary according to dictum: *Every man possibly argues, Every man
impossibly argues*." -/
theorem contrariae_secundum_dictum (S P : Trm ι) :
    [omnis S est (.possibile P)] ⊨ .neg (omnis S est P.impossibiliter) := by scholastice

/-! ## Reduction to the *de inesse* (II.22, pp. 94–95)

"For the truth of a modal proposition or one of extrinsic time that is immediately reducible to
its *de inesse*, it is sufficient and necessary that the mode in question or the difference in
time fit and be true of its *de inesse*." -/

/-- *Petrus possibiliter disputat* is true iff its *de inesse* is true in some case. -/
theorem reductio_possibilis (M : Model ι) (φ : Prp ι) (t : M.Time) :
    M.Verum (.possibile φ) t ↔ ∃ t', M.Verum φ t' := Iff.rfl

/-- *Petrus necessario est homo* is true iff its *de inesse* is true in every case. -/
theorem reductio_necessarii (M : Model ι) (φ : Prp ι) (t : M.Time) :
    M.Verum (.necesse φ) t ↔ ∀ t', M.Verum φ t' := by
  simp [Prp.necesse, Model.Verum]

/-- *Adam fuit*: "it suffices that at some time this was true, *Adam is*". -/
theorem reductio_praeteriti (M : Model ι) (φ : Prp ι) (t : M.Time) :
    M.Verum (.olim φ) t ↔ ∃ t', M.before t' t ∧ M.Verum φ t' := Iff.rfl

/-- "Every modal, if it is true, is a necessary proposition and has eternal truth." -/
theorem modalis_vera_necessaria (m : Modus) (v : Vocalis) (φ : Prp ι) :
    [.modalis m v φ] ⊨ .necesse (.modalis m v φ) := by
  cases m <;> cases v <;> simp only [Prp.modalis, Modus.applica] <;> scholastice

/-- So contingency itself is necessary: "*For Peter to run is contingent* is a necessary
proposition itself, since contingency necessarily fits Peter's running." -/
example (φ : Prp ι) : [.et (.possibile φ) (.possibile (.neg φ))] ⊨
    .necesse (.et (.possibile φ) (.possibile (.neg φ))) := by scholastice

/-- Propositions not immediately reducible: "*A white thing was black* is not immediately
verified by this, that at some time this was true, *A white thing is black*", but by resolving
the ampliated subject.  See `fuit_iff` and `fuit_sine_existentia` in `Thomistica.Ampliatio`. -/
example (S P : Trm ι) : [.olim (quidam S est P)] ⊨ Prp.fuit S P := by scholastice

/-- Poinsot directs that a composite modal be reduced "to its divided modal of which it is the
equipollent: *It is necessary for man to run, A man necessarily runs*".  In this semantics the
two are not equipollent when the dictum has a common term: the composite says that in every
case whoever is then a man runs, the divided that those who are now men run in every case. -/
theorem composita_non_infert_divisam (a : ι) :
    ¬ [.necesse (omnis (.atom a) est (.atom a))] ⊨ omnis (.atom a) est (Trm.atom a).necessario := by
  -- Two things and two indices; each thing is `a` at its own index only.
  refine non_sequitur (Model.exExtensione Bool Bool (fun _ _ => False) (fun _ _ => True)
    (fun _ t u => t = u)) true ?_ ?_
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Prp.necesse]
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Trm.necessario]

end Thomistica
