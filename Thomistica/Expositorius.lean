import Thomistica.Syllogismus
import Thomistica.Significatio
import Thomistica.Exemplar
import Thomistica.Vocabulum

/-
# The expository syllogism

John of St. Thomas, *Outlines of Formal Logic* III.8 (pp. 119–120).

"We call that syllogism expository that has a singular term for the middle … because there is
a certain sensible resolution, which as it were exhibits the thing to the senses.  *Peter is
white, Peter is one running, Therefore one running is white*."

A singular proposition is written here as a particular with a singular subject; for such a
subject particular and universal coincide (`singularis_universalis`).  The expository
syllogism is therefore a material consequence: it holds in every model in which the middle is
singular (`Model.Singularis`), and the three cautions Poinsot gives are the three ways that
condition, or the rules of the figure, can fail.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## The third figure

"Nearly all expository syllogisms are in the third figure, because there the middle is subject
in each premise, and a singular term is more fittingly subject than predicate." -/

/-- *Petrus est albus, Petrus est currens, ergo currens est albus.*  This is
`syllogismus_expositorius`. -/
theorem expositorius_tertiae (𝔐 : Model ι) (S M P : Trm ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M est P, quidam M est S] (quidam S est P) :=
  syllogismus_expositorius S M P 𝔐 hM

/-- "*Peter is not Paul, Peter is a man, Therefore some man is not Paul.*  And it is in
*Ferison*."  This is `syllogismus_expositorius_negativus`. -/
theorem expositorius_tertiae_negativus (𝔐 : Model ι) (S M P : Trm ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M non est P, quidam M est S] (quidam S non est P) :=
  syllogismus_expositorius_negativus S M P 𝔐 hM

/-! ## The other figures

"However, it can also be in the other figures.  But because the other extremities are common
terms and not singulars, in those figures you ought to keep all the conditions that are kept
in other syllogisms." -/

/-- First figure: *Petrus est albus, quoddam currens est Petrus, ergo quoddam currens est
album.*  With a common middle this is two particulars, from which nothing follows
(`ex_particularibus_nihil`). -/
theorem expositorius_primae (𝔐 : Model ι) (S M P : Trm ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M est P, quidam S est M] (quidam S est P) := by
  unfold Model.Singularis at hM
  scholastice

theorem expositorius_primae_negativus (𝔐 : Model ι) (S M P : Trm ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam M non est P, quidam S est M] (quidam S non est P) := by
  unfold Model.Singularis at hM
  scholastice

/-- Second figure, even affirmatively: *quoddam album est Petrus, quoddam currens est Petrus,
ergo quoddam currens est album.*  With a common middle this is the undistributed middle
(`medium_non_distributum`); a singular middle "cannot be distributed nor universalized, but
rather ought to be perfectly singularized", and that serves in place of distribution. -/
theorem expositorius_secundae (𝔐 : Model ι) (S M P : Trm ι) (hM : 𝔐.Singularis M) :
    𝔐.Sequitur [quidam P est M, quidam S est M] (quidam S est P) := by
  unfold Model.Singularis at hM
  scholastice

/-- Second figure, negatively.  The negative premise, whose subject is a common term, must be
universal as in any syllogism; then it is *Festino*, and the middle need not be singular. -/
theorem expositorius_secundae_negativus (S M P : Trm ι) :
    [nullus P est M, quidam S est M] ⊨ quidam S non est P := Festino S M P

/-! ## First caution: the middle must be perfectly singular

"If it is not perfectly and completely singularized, there will be a defective syllogism.  This
is especially to be watched for in divine terms …  *This God is Father, This God is Son,
Therefore the Son is the Father*.  The middle is not perfectly singularized.  Hence it must be
used as a common term, and consequently if placed for the middle, it ought to be
distributed." -/

/-- Without a singular middle the expository form does not hold. -/
theorem medium_non_singulare :
    ¬ ∀ S M P : Trm ι, [quidam M est P, quidam M est S] ⊨ quidam S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.aliud (.ens .primarius)) (.ens .realis) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium]

/-- Distributed, the middle does conclude: "*Everything that is God, is the Father; Everything
that is God, is the Son*.  But these are false premises."  This is *Darapti*. -/
theorem medium_commune_distributum (S M P : Trm ι) :
    [omnis M est P, omnis M est S] ⊨ quidam S est P := Darapti S M P

namespace Expositorius

vocabulum Res := hocPrimum, hocSecundum, petrus, paulus, homo, equus

/-! ## Second caution: the middle must stand for the same individual

"Otherwise you commit an equivocation of the middle or different acceptance; or you argue with
four terms.  *This animal is a horse (pointing to a horse), This animal is a man (pointing to
Peter), Therefore a man is a horse*." -/

/-- A horse (`false`) and Peter (`true`), each pointed to. -/
private noncomputable def stabulum : Model Res :=
  Model.simplex Bool fun a u =>
    match a with
    | .hocPrimum => u = false
    | .hocSecundum => u = true
    | .equus => u = false
    | .homo => u = true
    | .petrus => u = true
    | .paulus => False

/-- Each demonstrative is singular, and still nothing follows, since they point to
different things. -/
theorem medium_pro_diversis :
    ∃ 𝔐 : Model Res, 𝔐.Singularis hocPrimum ∧ 𝔐.Singularis hocSecundum ∧
      ¬ 𝔐.Sequitur [quidam hocPrimum est equus, quidam hocSecundum est homo]
          (quidam homo est equus) := by
  refine ⟨stabulum, ?_, ?_, fun h => ?_⟩
  · intro t t' u u' h h'
    have h₁ : u = false := (Model.simplex_trueOf_atom Bool _ _ t u).mp h
    have h₂ : u' = false := (Model.simplex_trueOf_atom Bool _ _ t' u').mp h'
    exact h₁.trans h₂.symm
  · intro t t' u u' h h'
    have h₁ : u = true := (Model.simplex_trueOf_atom Bool _ _ t u).mp h
    have h₂ : u' = true := (Model.simplex_trueOf_atom Bool _ _ t' u').mp h'
    exact h₁.trans h₂.symm
  · have := h () (by
      simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, stabulum,
        hocPrimum, hocSecundum, homo, equus])
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, stabulum] at this

/-! ## Third caution: the minor must not be negative

"Since expository syllogisms take place in the third figure, you must be on your guard lest the
minor be negative, according to the rules of the third figure.  For this reason it is not
valid: *Peter is a man, Peter is not Paul, Therefore Paul is not a man*." -/

/-- Peter (`true`) and Paul (`false`), both men. -/
private noncomputable def duoHomines : Model Res :=
  Model.simplex Bool fun a u =>
    match a with
    | .petrus => u = true
    | .paulus => u = false
    | .homo => True
    | _ => False

/-- The middle is singular, and the consequence fails by the negative minor. -/
theorem minor_negativa :
    ∃ 𝔐 : Model Res, 𝔐.Singularis petrus ∧
      ¬ 𝔐.Sequitur [quidam petrus est homo, quidam petrus non est paulus]
          (quidam paulus non est homo) := by
  refine ⟨duoHomines, ?_, fun h => ?_⟩
  · intro t t' u u' h h'
    have h₁ : u = true := (Model.simplex_trueOf_atom Bool _ _ t u).mp h
    have h₂ : u' = true := (Model.simplex_trueOf_atom Bool _ _ t' u').mp h'
    exact h₁.trans h₂.symm
  · have := h () (by
      simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, duoHomines,
        petrus, paulus, homo])
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, duoHomines] at this

/-- "But on the contrary this is valid: *Peter is not Paul, Peter is a man, Therefore some man
is not Paul*." -/
theorem maior_negativa (𝔐 : Model Res) (h : 𝔐.Singularis petrus) :
    𝔐.Sequitur [quidam petrus non est paulus, quidam petrus est homo]
      (quidam homo non est paulus) :=
  expositorius_tertiae_negativus 𝔐 homo petrus paulus h

end Expositorius

end Thomistica
