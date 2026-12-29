import Thomistica.Suppositio
import Thomistica.Vocabulum

/-
# Appellation

John of St. Thomas, *Outlines of Formal Logic* II.15 (pp. 76–79) and III.13 (pp. 132–133).

Appellation is "the application of the thing formally signified by one term to the thing
formally signified by another".  In *Petrus est magnus logicus*, *magnus* does not fit Peter
absolutely but under the formality of logic.

In the inherence semantics this has a direct reading.  The term `a` signifies in `u` a form,
`SGT(a)(u)(t)`.  The appellating term `d` is then said of that form, not of `u`:

  `appellans d a` is true of `u` at `t`  iff  the `a`-form of `u` is actual at `t`
                                               and `d` is true of it.

So *magnus logicus* is true of Peter when Peter's logic is great.  Simple predication, where
"the subject stands materially, the predicate formally", is the ordinary copula of `Basic`.

The single rule of consequence for appellation (p. 79, p. 132) is that where the appellation is
varied the consequence is not valid.  The theorems below give the cases Poinsot lists, each
with its countermodel, and the consequences that do hold.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Truth condition -/

/-- The truth condition of an appellating term: `d` is true of the form that `a` signifies
in the thing. -/
theorem appellatio_iff (M : Model ι) (d : Trm ι) (a : ι) (t : M.Time) (u : M.Thing) :
    M.TrueOf (.appellans d a) t u ↔
      ∃ f, M.sg a u t = some f ∧ M.actual t f ∧ M.TrueOf d t f := Iff.rfl

/-- What is a great logician is a logician: the substantive is kept. -/
theorem appellans_est_substantivum (S d : Trm ι) (a : ι) :
    [omnis S est (.appellans d a)] ⊨ omnis S est (.atom a) := by scholastice

/-- The appellating term is true of the form signified, taken abstractly:
if someone is a great logician, some logic is great. -/
theorem appellatio_per_abstractum (S d : Trm ι) (a : ι) :
    [quidam S est (.appellans d a)] ⊨ quidam (.abs a) est d := by scholastice

/-- And conversely: if some logic is great, some logician is a great logician. -/
theorem abstractum_ad_appellationem (d : Trm ι) (a : ι) :
    [quidam (.abs a) est d] ⊨ quidam (.atom a) est (.appellans d a) := by scholastice

/-! ## Real appellation: rules 1 and 2 (pp. 76–78) -/

/-- A two-thing model: Peter and his logic.  `a` (logician) signifies the logic in Peter;
`b` (great) is in the logic alone. -/
private def mundusAppellationis (a b : ι) [DecidableEq ι] : Model ι where
  Thing := Bool          -- `true` is Peter, `false` his logic
  Time := Unit
  before _ _ := False
  actual _ _ := True
  real _ _ := True
  subsistent _ u := u = true
  real_actual _ := trivial
  subsistent_real _ := trivial
  sg c u _ :=
    if c = b then (if u = false then some false else none)
    else if c = a then (if u = true then some false else none)
    else none
  esse u _ := some u
  esse_actual := by simp
  mind _ := False
  concept _ _ _ := none
  word _ := none

/-- *Petrus est magnus logicus, ergo Petrus est magnus* is not valid (p. 133: "Peter is a big
logician, therefore Peter is big").  The appellation is dropped in the consequent. -/
theorem magnus_logicus_non_magnus [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    ¬ [quidam (.atom a) est (.appellans (.atom b) a)] ⊨ quidam (.atom a) est (.atom b) := by
  refine non_sequitur (mundusAppellationis a b) () ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    refine ⟨true, ⟨false, ?_, trivial⟩, false, ?_, trivial, false, ?_, trivial⟩ <;>
      simp [mundusAppellationis, hab]
  · rintro ⟨u, ⟨f, hf, -⟩, ⟨g, hg, -⟩⟩
    cases u <;> simp [mundusAppellationis, hab] at hf hg

/-- Nor conversely, where the predicates are applied "simply and absolutely" (p. 76: "Peter is
a guitar player and good"): from *est logicus et magnus* it does not follow that he *est magnus
logicus*.  Here the appellation is added in the consequent. -/
theorem logicus_et_magnus_non_magnus_logicus [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    ¬ [quidam (.atom a) est (.et (.atom a) (.atom b))] ⊨
        quidam (.atom a) est (.appellans (.atom b) a) := by
  -- Peter is a logician and is himself great; his logic is not.
  let M : Model ι :=
    { Thing := Bool, Time := Unit, before := fun _ _ => False
      actual := fun _ _ => True, real := fun _ _ => True, subsistent := fun _ u => u = true
      real_actual := fun _ => trivial, subsistent_real := fun _ => trivial
      sg := fun c u _ =>
        if c = a then (if u = true then some false else none)
        else if c = b then (if u = true then some true else none)
        else none
      esse := fun u _ => some u, esse_actual := by simp
      mind := fun _ => False, concept := fun _ _ _ => none, word := fun _ => none }
  refine non_sequitur M () ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    refine ⟨true, ⟨false, ?_, trivial⟩, ⟨false, ?_, trivial⟩, ⟨true, ?_, trivial⟩⟩ <;>
      simp [M, Ne.symm hab]
  · rintro ⟨u, ⟨f, hf, -⟩, g, hg, -, ⟨k, hk, -⟩⟩
    cases u <;> cases g <;> simp [M, Ne.symm hab] at hf hg hk

/-- Rule 1: with the adjective alone in the predicate "there is no appellation to what the
substantive formally signifies; the application is to its supposit" (p. 76).  So *medicus est
magnus* and *medicus est musicus* yield nothing about a *magnus musicus*; but two simple
predications of one supposit do compose into a conjunctive predicate. -/
theorem praedicatio_simplex_componitur (S P Q : Trm ι) :
    [omnis S est P, omnis S est Q] ⊨ omnis S est (.et P Q) := by scholastice

/-! ## Acts of the soul: rule 4 (pp. 78–79, 133)

"A term that signifies an internal act of the soul has appellation upon the object, and is
directed towards it under the proper formality of such an act."  *Cognosco venientem*: I know
him as the one approaching.  When the object is put before the verb there is no appellation:
*venientem cognosco* is verified if he is known under any formality whatever.

`appellans cognitum veniens` is "known as approaching"; `subAliquo cognitum` is "known under
some aspect or other". -/

/-- From the formal to the material the consequence holds (p. 133): what is known as approaching
is known. -/
theorem a_formali_ad_materiale (S d : Trm ι) (a : ι) :
    [quidam S est (.appellans d a)] ⊨ quidam S est (.subAliquo d) := by scholastice

/-- Without appellation the expository syllogism goes through:
*venientem cognosco, veniens est Petrus, ergo Petrum cognosco*. -/
theorem venientem_cognosco (V P d : Trm ι) :
    [quidam V est (.subAliquo d), omnis V est P] ⊨ quidam P est (.subAliquo d) := by scholastice

namespace Cognitio

vocabulum Cogn := veniens, petrus, cognitum

/-- Peter, his approaching (which is known), and his being Peter (which is not). -/
private inductive ResCogn | petrus | adventus | petreitas
  deriving DecidableEq

private def mundusCognitionis : Model Cogn where
  Thing := ResCogn
  Time := Unit
  before _ _ := False
  actual _ _ := True
  real _ _ := True
  subsistent _ u := u = .petrus
  real_actual _ := trivial
  subsistent_real _ := trivial
  sg a u _ :=
    match a, u with
    | .veniens, .petrus => some .adventus
    | .petrus, .petrus => some .petreitas
    | .cognitum, .adventus => some .adventus
    | _, _ => none
  esse u _ := some u
  esse_actual := by simp
  mind _ := False
  concept _ _ _ := none
  word _ := none

/-- *Cognosco venientem, veniens est Petrus, ergo cognosco Petrum* is not valid (p. 79): "I can
know him under the concept of one approaching, and not under that of Peter."  The appellation
is varied from the antecedent to the consequent. -/
theorem cognosco_venientem :
    ¬ [quidam veniens est (.appellans cognitum .veniens), omnis veniens est petrus] ⊨
        quidam petrus est (.appellans cognitum .petrus) := by
  refine non_sequitur mundusCognitionis () ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨.petrus, ⟨.adventus, rfl, trivial⟩, .adventus, rfl, trivial, .adventus, rfl,
      trivial⟩, ⟨.petrus, .adventus, rfl, trivial⟩, ?_⟩
    rintro u ⟨f, hf, -⟩
    cases u <;> simp [mundusCognitionis] at hf
    exact ⟨.petreitas, rfl, trivial⟩
  · rintro ⟨u, -, f, hf, -, g, hg, -⟩
    cases u <;> simp [mundusCognitionis] at hf
    cases hf
    simp [mundusCognitionis] at hg

end Cognitio

/-! ## Appellation and time: *Papam vidi, vidi Papam* (p. 78)

"*I saw the Pope* means that I saw him when he was Pope; *the Pope I saw* does not require
this; it is sufficient to have seen a man who is or was Pope."  The first has appellation, the
second ampliation. -/

/-- *Vidi Papam*: at some past time he was Pope and was seen. -/
def Trm.visusUt (visus papa : Trm ι) : Trm ι := .olim (.et papa visus)
/-- *Papam vidi*: he is or was Pope, and at some past time was seen. -/
def Trm.ampliatusVisus (visus papa : Trm ι) : Trm ι := .et (.vel papa (.olim papa)) (.olim visus)

/-- From *vidi Papam* to *Papam vidi* the consequence is good. -/
theorem vidi_papam_ergo_papam_vidi (S visus papa : Trm ι) :
    [quidam S est (Trm.visusUt visus papa)] ⊨ quidam S est (Trm.ampliatusVisus visus papa) := by
  unfold Trm.visusUt Trm.ampliatusVisus
  scholastice

/-- But not conversely (p. 133): "The Pope I saw, therefore I saw the Pope" is not valid.  He
may have been seen only before he was Pope. -/
theorem papam_vidi_non_vidi_papam [DecidableEq ι] (visus papa : ι) (h : visus ≠ papa) :
    ¬ [quidam (.ens .rationis) est (Trm.ampliatusVisus (.atom visus) (.atom papa))] ⊨
        quidam (.ens .rationis) est (Trm.visusUt (.atom visus) (.atom papa)) := by
  -- Two times: at `false` (earlier) he is seen and not Pope; at `true` (now) Pope and not seen.
  refine non_sequitur (Model.exExtensione Unit Bool (fun t t' => t = false ∧ t' = true)
    (fun _ _ => True)
    (fun c t _ => (c = visus ∧ t = false) ∨ (c = papa ∧ t = true))) true ?_ ?_
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Trm.ampliatusVisus, h]
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Trm.visusUt, h, Ne.symm h]

/-! ## Appellation of reason: rule 3

A predicate of second intention "makes the noun suppose with simple supposition", so that
*homo est species* is true of man as abstractly conceived and of no man.  This is treated with
supposition: see `simplex_supponit_pro_conceptu` and `secunda_intentio_negatur` in
`Thomistica.Suppositio`, and the paralogism `socrates_non_est_species` in `Thomistica.Exempla`. -/

end Thomistica
