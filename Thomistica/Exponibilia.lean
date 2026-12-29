import Thomistica.Quadratum
import Thomistica.Vocabulum

/-
# Exponible propositions

John of St. Thomas, *Outlines of Formal Logic* II.24 (pp. 99–102) and III.13 (p. 134).

Exponibles are propositions "which need to be broken down, or made clear, because of some term
carrying a meaning that is unfolded by several propositions".  They are categorical in form and
"virtually hypothetical".  Here each exponible is *defined* as the copulative of its exponents,
(the definitions are in `Basic`, so that `scholastice` can unfold them),
so the first rule of arguing ("from the exponible to the exponents, and conversely") holds by
definition and the other two are theorems.

Three kinds belong to dialectic: the exclusive (*tantum*), the exceptive (*praeter*) and the
reduplicative (*inquantum*).  *Incipit* is added with the exposition Poinsot gives in passing.
-/

namespace Thomistica
open Thomistica

variable {ι : Type}

/-! ## Exclusives (pp. 99–100)

"*Only man is risible* is resolved in this way: *Man is risible and nothing besides man is
risible*." -/

@[inherit_doc] scoped notation:60 "tantum " S:max " est " P:max => Prp.tantum S P

/-- Rule 1: the exclusive and its two exponents are equivalent. -/
theorem tantum_exponitur (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (tantum S est P) t ↔
      M.Verum (quidam S est P) t ∧ M.Verum (nullus (.aliud S) est P) t := Iff.rfl

/-- Rule 2: from the exclusive to its fundamental exponent. -/
theorem tantum_ad_praeiacentem (S P : Trm ι) : [tantum S est P] ⊨ quidam S est P := by
  scholastice

/-- Rule 2: from the exclusive to its negative exponent. -/
theorem tantum_ad_negativam (S P : Trm ι) : [tantum S est P] ⊨ nullus (.aliud S) est P := by
  scholastice

/-- From one exponent alone the exclusive does not follow (p. 134: "from an exponent to the
resolvable there is a defect"). -/
theorem praeiacens_non_infert_tantum :
    ¬ ∀ S P : Trm ι, [quidam S est P] ⊨ tantum S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_ (h (.ens .primarius) (.ens .realis)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Prp.tantum]

/-- Rule 3: the contradictory of the exclusive is resolved disjunctively, by the contradictories
of the exponents. -/
theorem tantum_contradictoria (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (.neg (tantum S est P)) t ↔
      M.Verum (nullus S est P) t ∨ M.Verum (quidam (.aliud S) est P) t := by
  simp only [Prp.tantum, Model.Verum, Model.TrueOf]
  grind

/-- Rule 3: from the contradictory of either exponent, the contradictory of the exclusive. -/
theorem negata_praeiacente (S P : Trm ι) : [nullus S est P] ⊨ .neg (tantum S est P) := by
  scholastice

theorem negata_negativa (S P : Trm ι) :
    [quidam (.aliud S) est P] ⊨ .neg (tantum S est P) := by
  scholastice

/-- "An affirmative exclusive proposition is converted into a universal affirmative by
interchanging the terms": *tantum homo est risibilis, ergo omne risibile est homo*. -/
theorem tantum_convertitur (S P : Trm ι) : [tantum S est P] ⊨ omnis P est S := by
  scholastice

/-- And the conversion is mutual. -/
theorem universalis_ad_exclusivam (S P : Trm ι) : [omnis P est S] ⊨ tantum S est P := by
  scholastice

/-- Hence the exclusive is exactly the transposed universal affirmative. -/
theorem tantum_iff_universalis (M : Model ι) (S P : Trm ι) (t : M.Time) :
    M.Verum (tantum S est P) t ↔ M.Verum (omnis P est S) t := by
  simp only [Prp.tantum, Model.Verum, Model.TrueOf]
  grind

/-- So `tantum` confuses the term it immediately affects: the exclusive does not give the
universal on its own subject. -/
theorem tantum_non_distribuit_subiectum :
    ¬ ∀ S P : Trm ι, [tantum S est P] ⊨ omnis S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_ (h (.ens .realis) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Prp.tantum]

/-! ### The excluded extreme

"Placed with the predicate it makes a proposition with an excluded extreme" (*Petrus est tantum
dialecticus*).  This says that the subject has that form and no other, and so quantifies over
the simple terms; it is stated as a condition on the model. -/

/-- *S est tantum a*: an S is `a`, and no S is anything else that a simple term signifies. -/
def Model.TantumPraedicatum (M : Model ι) (S : Trm ι) (a : ι) (t : M.Time) : Prop :=
  M.Verum (quidam S est (.atom a)) t ∧ ∀ b, b ≠ a → M.Verum (nullus S est (.atom b)) t

namespace Paradisus

vocabulum Edenica := adam, albus, homo

/-- Adam alone exists; he is white and a man. -/
private noncomputable def paradisus : Model Edenica := Model.simplex Unit fun _ _ => True

/-- "It is not licit to argue from the proposition with an excluded extreme to an exclusive
proposition or the other way around.  Thus this is not valid: *Only Adam is white, therefore
Adam is only white*.  For the first was true in the case when Adam alone would be white in the
world; and the second is false because there are many other things in Adam besides
whiteness." -/
theorem tantum_adam_est_albus :
    paradisus.Verum (tantum adam est albus) () ∧ ¬ paradisus.TantumPraedicatum adam .albus () := by
  constructor
  · simp [Prp.tantum, Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione,
      paradisus, adam, albus]
  · rintro ⟨-, h⟩
    have := h .homo (by decide)
    revert this
    simp [Model.Verum, Model.TrueOf, Model.Act, Model.simplex, Model.exExtensione, paradisus]

end Paradisus

/-! ## Exceptives (pp. 100–101)

"*Every animal besides man is irrational* … has three copulative exponents: *Every animal that
is not man, or other than man, is irrational; every man is an animal; no man is irrational*." -/

@[inherit_doc] scoped notation:60 "omnis " S:max " praeter " X:max " est " P:max =>
  Prp.praeter S X P

/-- Rule 1: the exceptive and its three exponents are equivalent. -/
theorem praeter_exponitur (M : Model ι) (S X P : Trm ι) (t : M.Time) :
    M.Verum (omnis S praeter X est P) t ↔
      M.Verum (omnis (.et S (.aliud X)) est P) t ∧ M.Verum (omnis X est S) t ∧
        M.Verum (nullus X est P) t := Iff.rfl

/-- Rule 2: "from the exceptive resolved copulatively there is formal consequence to any one
exponent". -/
theorem praeter_ad_praeiacentem (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ omnis (.et S (.aliud X)) est P := by
  scholastice

theorem praeter_ad_affirmativam (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ omnis X est S := by
  scholastice

theorem praeter_ad_negativam (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ nullus X est P := by
  scholastice

/-- Rule 3: the contradictory is "resolved disjunctively by means of contradictory exponents". -/
theorem praeter_contradictoria (M : Model ι) (S X P : Trm ι) (t : M.Time) :
    M.Verum (.neg (omnis S praeter X est P)) t ↔
      M.Verum (quidam (.et S (.aliud X)) non est P) t ∨ M.Verum (quidam X non est S) t ∨
        M.Verum (quidam X est P) t := by
  simp only [Prp.praeter, Model.Verum, Model.TrueOf]
  grind

/-- Rule 3, in use: if a man is irrational, it is false that every animal besides man is. -/
theorem praeter_negata_negativa (S X P : Trm ι) :
    [quidam X est P] ⊨ .neg (omnis S praeter X est P) := by
  scholastice

/-- The exceptive is repugnant to the universal it is taken from: if every animal besides man
is irrational, not every animal is irrational. -/
theorem praeter_repugnat_universali (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ quidam S non est P := by
  scholastice

/-- Yet some of the subject is the predicate, and some is the thing excepted. -/
theorem praeter_particularis (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ quidam S est P := by
  scholastice

theorem praeter_exceptum_est (S X P : Trm ι) :
    [omnis S praeter X est P] ⊨ quidam S est X := by
  scholastice

/-- An exceptive needs something left over: nothing is "everything besides itself". -/
theorem praeter_se_ipsum (S P : Trm ι) : Valida (.neg (omnis S praeter S est P)) := by
  scholastice

/-! ## Reduplicatives (pp. 101–102)

*Omnis homo inquantum rationalis est risibilis* "is resolved in this way: *Every man is risible;
every man is rational; every rational being is risible; he is risible because he is rational*.
This is the way the older logicians did it.  But in fact the fourth alone, the causal
proposition, is the legitimate and sufficient exponent."

A causal proposition, "true in one case, is true in all cases".  That much of it is captured
here: `quia R P` says that at every index where anything is R, every R is P.  The causal order
itself, that being R is *why* a thing is P, is not expressed; see the README on limits. -/

@[inherit_doc] scoped notation:60 "omnis " S:max " inquantum " R:max " est " P:max =>
  Prp.inquantum S R P

theorem inquantum_exponitur (M : Model ι) (S R P : Trm ι) (t : M.Time) :
    M.Verum (omnis S inquantum R est P) t ↔
      M.Verum (omnis S est P) t ∧ M.Verum (omnis S est R) t ∧ M.Verum (omnis R est P) t ∧
        M.Verum (.quia R P) t := Iff.rfl

/-- From the reduplicative to the simple proposition (the first exponent). -/
theorem inquantum_ad_simplicem (S R P : Trm ι) :
    [omnis S inquantum R est P] ⊨ omnis S est P := by
  scholastice

theorem inquantum_ad_causalem (S R P : Trm ι) :
    [omnis S inquantum R est P] ⊨ .quia R P := by
  scholastice

/-- "Since the truth of the causal requires the third exponent, it can be added": given that
there is something rational, the causal yields *omne rationale est risibile*. -/
theorem quia_ad_tertiam (R P : Trm ι) : [.quia R P, quidam R est R] ⊨ omnis R est P := by
  scholastice

/-- The causal with the second exponent gives the whole reduplicative, so Poinsot's reduction
loses nothing where the subject is taken absolutely. -/
theorem causalis_sufficit (S R P : Trm ι) :
    [.quia R P, omnis S est R] ⊨ omnis S inquantum R est P := by
  scholastice

/-- A causal proposition is necessary if true. -/
theorem quia_necessaria (R P : Trm ι) : [.quia R P] ⊨ .necesse (.quia R P) := by
  scholastice

/-- But the causal alone does not give the first two exponents: "they are not necessary, in
fact sometimes become false, when the reduplicative is verified under some restriction, and not
absolutely.  *Christ inasmuch as man is a creature; every animal inasmuch as rational is
risible*."  From *quia rationale, risibile* it does not follow that every animal is risible. -/
theorem causalis_non_infert_simplicem :
    ¬ ∀ S R P : Trm ι, [.quia R P] ⊨ omnis S est P := by
  intro h
  refine non_sequitur (Model.entium Bool (fun _ => True) (fun _ => True) (fun u => u = true)
    (fun _ h => h) (fun _ _ => trivial)) () ?_ ?_
      (h (.ens .realis) (.ens .primarius) (.ens .primarius)) <;>
    simp [Model.Verum, Model.TrueOf, Model.entium, Prp.quia]

/-- The defect of p. 131, n. 7: "*Every man is a creature, Christ is a man, therefore Christ is
a creature in so far as He is a man*."  The premises of Barbara give the simple conclusion and
no reduplication, since they do not say that the connexion holds in every case. -/
theorem barbara_non_reduplicat [DecidableEq ι] (s r p : ι) (h₁ : r ≠ p) :
    ¬ [omnis (.atom r) est (.atom p), omnis (.atom s) est (.atom r)] ⊨
        omnis (.atom s) inquantum (.atom r) est (.atom p) := by
  -- At index `true` everything is s, r and p; at index `false` it is r and not p.
  refine non_sequitur (Model.exExtensione Unit Bool (fun _ _ => False) (fun _ _ => True)
    (fun c t _ => t = true ∨ c = r)) true ?_ ?_
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione]
  · simp [Model.Verum, Model.TrueOf, Model.Act, Model.exExtensione, Prp.inquantum, Prp.quia,
      Ne.symm h₁]

/-! ### Reduplication of a condition

"Sometimes the reduplicative does not reduplicate the cause but a condition or something
concomitant: *Fire inasmuch as applied burns*.  These are not resolved by means of a causal but
a conditional proposition, in which the predicate is used reduplicatively with respect to the
subject: *If fire burns, it is applied*." -/

/-- If fire burns only as applied, and this fire burns, it is applied. -/
theorem condicio_requiritur (S R P : Trm ι) :
    [.subCondicione S R P, quidam S est P] ⊨ quidam S est R := by
  scholastice

/-- And if no fire is applied, none burns. -/
theorem sublata_condicione (S R P : Trm ι) :
    [.subCondicione S R P, nullus S est R] ⊨ nullus S est P := by
  scholastice

/-! ## *Incipit* (p. 99)

"*Begins* is broken down by saying, *Now it is and before was not*."  Poinsot leaves the fuller
treatment of *incipit* and *desinit* to the *Physics*; only this exposition is given here. -/

theorem incipit_ad_praesentem (S P : Trm ι) : [.incipit S P] ⊨ quidam S est P := by
  scholastice

theorem incipit_ad_praeteritam (S P : Trm ι) :
    [.incipit S P] ⊨ .neg (.olim (quidam S est P)) := by
  scholastice

/-- What was already so does not begin. -/
theorem quod_fuit_non_incipit (S P : Trm ι) :
    [.olim (quidam S est P)] ⊨ .neg (.incipit S P) := by
  scholastice

end Thomistica
