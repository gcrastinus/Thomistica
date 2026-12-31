import Thomistica.Relativa

/-
# Polyadic logic with identity

Gyula Klima, *Nova Ars Artium*: the language MPL of "The Square of Opposition, Common Personal
Supposition and the Identity Theory of Predication within Quantification Theory", its
generalization GTL, and the ampliated language AMPL of the essay on ampliation.

Klima adds three things to quantification theory.  Many-place predicates and identity are
there already.  A *restricted variable* `x.A` takes its values only from the things that
satisfy its matrix `A`, as the subject term of a categorical stands only for what falls under
it.  And there is a *zero-entity* `0`, outside the universe of discourse, which is the value of
a term that refers to nothing: "of a term that refers to nothing, no affirmation will be true
in this system".

Here the zero-entity is `none`, and an assignment gives every variable a value in
`Option M.Thing`.  A quantification `(∃x.A)(B)` is the formula `.aliquis x A B`: the variable
ranges over the things that satisfy `A`, or over the zero-entity alone if nothing does (clause
/f9/ of MPL, (fs9) of AMPL), and within `B` it keeps the value it was given, also inside an
ampliator, which is how Klima computes his examples (1')–(3').

The one-place predicates are the terms of `Basic`, so that the term language is a part of this
one (`Frm.exPrp`, `exPrp_verum`).  Predicates of two and three places and individual
parameters are given alongside the model, as the verb was in `Relativa`.
-/

namespace Thomistica
open Thomistica

variable {ι ρ κ : Type}

/-- The verbs and names of a polyadic language over a model: two- and three-place predicates,
which like the simple terms hold of things at a time, and individual parameters, each of which
names a thing (clauses (R1), (R2) of AMPL). -/
structure Model.Verba (M : Model ι) (ρ κ : Type) where
  /-- a two-place predicate: *amat*, *videt* -/
  duo : ρ → M.Time → M.Thing → M.Thing → Prop
  /-- a three-place predicate: *dat* -/
  tria : ρ → M.Time → M.Thing → M.Thing → M.Thing → Prop
  /-- an individual parameter: *Socrates* -/
  ind : κ → M.Thing

/-- A singular term of the polyadic language: an individual parameter or a variable. -/
inductive Nomen (κ : Type) : Type
  | par (a : κ)
  | var (x : Nat)

/-- The formulae of AMPL.  `aliquis x A B` is `(∃x.A)(B)`. -/
inductive Frm (ι ρ κ : Type) : Type
  /-- `P(t)`: *t est P*, where `P` is any term of the term language -/
  | praed (t : Nomen κ) (P : Trm ι)
  /-- `R(t₁)(t₂)` -/
  | duo (R : ρ) (t₁ t₂ : Nomen κ)
  /-- `R(t₁)(t₂)(t₃)` -/
  | tria (R : ρ) (t₁ t₂ t₃ : Nomen κ)
  /-- `t₁ = t₂` -/
  | idem (t₁ t₂ : Nomen κ)
  /-- `E(t)`, the existence predicate of AMPL -/
  | exsistit (t : Nomen κ)
  | neg (φ : Frm ι ρ κ)
  | et (φ ψ : Frm ι ρ κ)
  /-- the ampliator, read modally -/
  | possibile (φ : Frm ι ρ κ)
  /-- the ampliator, read of the past -/
  | olim (φ : Frm ι ρ κ)
  /-- the ampliator, read of the future -/
  | futurum (φ : Frm ι ρ κ)
  /-- `(∃x.A)(B)`: some `x` which is `A` is `B` -/
  | aliquis (x : Nat) (A B : Frm ι ρ κ)
  /-- `(Ix.A)(B)`, the descriptor: the `x` which is `A` is `B` -/
  | unicus (x : Nat) (A B : Frm ι ρ κ)

/-- An assignment: every variable has a thing or the zero-entity as its value. -/
abbrev Model.Assignatio (M : Model ι) : Type := Nat → Option M.Thing

/-- `f[x:u]`: the assignment that differs from `g` at most in giving `o` to `x`. -/
def Model.Assignatio.pone {M : Model ι} (g : M.Assignatio) (x : Nat) (o : Option M.Thing) :
    M.Assignatio := fun y => if y = x then o else g y

@[simp] theorem Model.Assignatio.pone_idem {M : Model ι} (g : M.Assignatio) (x : Nat)
    (o : Option M.Thing) : g.pone x o x = o := by simp [Model.Assignatio.pone]

@[simp] theorem Model.Assignatio.pone_aliud {M : Model ι} (g : M.Assignatio) (x y : Nat)
    (o : Option M.Thing) (h : y ≠ x) : g.pone x o y = g y := by
  simp [Model.Assignatio.pone, h]

/-- `p` holds of the value `o`, which must then be a thing and not the zero-entity. -/
def deRe {α : Type} (o : Option α) (p : α → Prop) : Prop :=
  match o with
  | some u => p u
  | none => False

@[simp] theorem deRe_some {α : Type} (u : α) (p : α → Prop) : deRe (some u) p ↔ p u := Iff.rfl
@[simp] theorem deRe_none {α : Type} (p : α → Prop) : deRe (none : Option α) p ↔ False := Iff.rfl

theorem deRe_iff {α : Type} (o : Option α) (p : α → Prop) : deRe o p ↔ ∃ u, o = some u ∧ p u := by
  cases o <;> simp

/-- A quantifier that binds nothing says only that there is something. -/
theorem exists_vacuus {α : Type} {p : Prop} : (∃ _ : α, p) ↔ Nonempty α ∧ p :=
  ⟨fun ⟨u, h⟩ => ⟨⟨u⟩, h⟩, fun ⟨⟨u⟩, h⟩ => ⟨u, h⟩⟩

namespace Model.Verba

variable {M : Model ι} (L : M.Verba ρ κ)

/-- The value of a singular term. -/
def val (g : M.Assignatio) : Nomen κ → Option M.Thing
  | .par a => some (L.ind a)
  | .var x => g x

/-- Satisfaction (clauses (fs4)–(fs12) of AMPL).  An atomic formula is satisfied only if all
its terms have things as their values; a term whose value is the zero-entity satisfies no
affirmation. -/
def Sat : Frm ι ρ κ → M.Time → M.Assignatio → Prop
  | .praed t P, τ, g => deRe (L.val g t) fun u => M.TrueOf P τ u
  | .duo R a b, τ, g => deRe (L.val g a) fun u => deRe (L.val g b) fun v => L.duo R τ u v
  | .tria R a b c, τ, g => deRe (L.val g a) fun u => deRe (L.val g b) fun v =>
      deRe (L.val g c) fun w => L.tria R τ u v w
  | .idem a b, _, g => deRe (L.val g a) fun u => deRe (L.val g b) fun v => u = v
  | .exsistit a, τ, g => deRe (L.val g a) fun u => M.actual τ u
  | .neg φ, τ, g => ¬ Sat φ τ g
  | .et φ ψ, τ, g => Sat φ τ g ∧ Sat ψ τ g
  | .possibile φ, _, g => ∃ τ', Sat φ τ' g
  | .olim φ, τ, g => ∃ τ', M.before τ' τ ∧ Sat φ τ' g
  | .futurum φ, τ, g => ∃ τ', M.before τ τ' ∧ Sat φ τ' g
  | .aliquis x A B, τ, g =>
      (∃ u, Sat A τ (g.pone x (some u)) ∧ Sat B τ (g.pone x (some u))) ∨
      ((¬ ∃ u, Sat A τ (g.pone x (some u))) ∧ Sat B τ (g.pone x none))
  | .unicus x A B, τ, g =>
      (∃ u, Sat A τ (g.pone x (some u)) ∧ Sat B τ (g.pone x (some u)) ∧
        ∀ v, Sat A τ (g.pone x (some v)) → Sat B τ (g.pone x (some v)) → v = u) ∨
      ((¬ ∃ u, Sat A τ (g.pone x (some u))) ∧ Sat B τ (g.pone x none))

/-- Truth of a sentence at a time.  Klima's definition is truth for some assignment; for a
sentence, in which every variable is bound, that is truth for the assignment giving every
variable the zero-entity. -/
def Verum (φ : Frm ι ρ κ) (τ : M.Time) : Prop := L.Sat φ τ (fun _ => none)

end Model.Verba

namespace Frm

/-- `(∀x.A)(B)` abbreviates `~(∃x.A)~(B)` (Abbr3). -/
def quilibet (x : Nat) (A B : Frm ι ρ κ) : Frm ι ρ κ := .neg (.aliquis x A (.neg B))
def vel (φ ψ : Frm ι ρ κ) : Frm ι ρ κ := .neg (.et (.neg φ) (.neg ψ))
/-- The material conditional of quantification theory (Abbr2). -/
def si (φ ψ : Frm ι ρ κ) : Frm ι ρ κ := .neg (.et φ (.neg ψ))
def necesse (φ : Frm ι ρ κ) : Frm ι ρ κ := .neg (.possibile (.neg φ))
/-- The matrix of a proper variable, which ranges over the whole universe: `x = x`. -/
def res (x : Nat) : Frm ι ρ κ := .idem (.var x) (.var x)
/-- `(∃x)(B)` with a proper variable. -/
def aliquid (x : Nat) (B : Frm ι ρ κ) : Frm ι ρ κ := .aliquis x (res x) B
/-- `(∀x)(B)` with a proper variable. -/
def quidlibet (x : Nat) (B : Frm ι ρ κ) : Frm ι ρ κ := .quilibet x (res x) B
/-- `(~P)(t)`, the negated predicate of AMPL (fs5): true of what exists and is not `P`. -/
def nonEst (t : Nomen κ) (P : Trm ι) : Frm ι ρ κ := .praed t (.non P)

end Frm

/-- Formal consequence in the polyadic language. -/
def Frm.Sequitur (Γ : List (Frm ι ρ κ)) (φ : Frm ι ρ κ) : Prop :=
  ∀ (M : Model ι) (L : M.Verba ρ κ) (τ : M.Time), (∀ γ ∈ Γ, L.Verum γ τ) → L.Verum φ τ

def Frm.Valida (φ : Frm ι ρ κ) : Prop := ∀ (M : Model ι) (L : M.Verba ρ κ) (τ : M.Time), L.Verum φ τ

def Frm.Possibilis (φ : Frm ι ρ κ) : Prop := ∃ (M : Model ι) (L : M.Verba ρ κ) (τ : M.Time), L.Verum φ τ

@[inherit_doc] scoped infix:50 " ⊨ₚ " => Frm.Sequitur
@[inherit_doc] scoped infix:65 " ≐ " => Frm.idem

/-- A consequence fails if some model and time verify the premises and not the conclusion. -/
theorem Frm.non_sequitur {Γ : List (Frm ι ρ κ)} {φ : Frm ι ρ κ} (M : Model ι) (L : M.Verba ρ κ)
    (τ : M.Time) (hΓ : ∀ γ ∈ Γ, L.Verum γ τ) (hφ : ¬ L.Verum φ τ) : ¬ Γ ⊨ₚ φ :=
  fun h => hφ (h M L τ hΓ)

/-- The tactic for the polyadic language: unfold satisfaction, compute the assignments, and
let `grind` finish. -/
macro "polyadice" : tactic =>
  `(tactic| (
      try unfold Frm.Sequitur
      try unfold Frm.Valida
      intros
      simp only [Model.Verba.Verum, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Frm.quilibet, Frm.vel, Frm.si, Frm.necesse, Frm.res,
        Frm.aliquid, Frm.quidlibet, Frm.nonEst, Model.Verba.Sat, Model.Verba.val,
        Model.Assignatio.pone, reduceCtorEq, Nat.reduceEqDiff, ↓reduceIte, deRe_some, deRe_none,
        exists_eq_left', exists_eq_left, exists_eq_right, exists_false, and_false, false_and,
        not_false_eq_true, true_and, and_true, exists_vacuus, not_true_eq_false, false_or] at *
      all_goals first
        | grind
        | grind [deRe]
        | ((try simp only [Model.TrueOf] at *) <;> grind [deRe])
        | ((try simp only [Model.TrueOf] at *) <;> grind [deRe, Model.Act])
        | ((try simp only [Model.TrueOf] at *) <;> grind [deRe, Model.Act, Model.subsistent_real, Model.real_actual])))

/-! ## The term language is a part of this one

"Within MPL a tidy square of opposition can be constructed": the four categoricals are
`(∀x.S)(P x.)`, `~(∃x.S)(P x.)`, `(∃x.S)(P x.)` and `(∃x.S)~(P x.)`. -/

/-- The translation of the propositions of `Basic` into AMPL. -/
def Frm.exPrp : Prp ι → Frm ι ρ κ
  | .A S P => .quilibet 0 (.praed (.var 0) S) (.praed (.var 0) P)
  | .E S P => .neg (.aliquis 0 (.praed (.var 0) S) (.praed (.var 0) P))
  | .I S P => .aliquis 0 (.praed (.var 0) S) (.praed (.var 0) P)
  | .O S P => .aliquis 0 (.praed (.var 0) S) (.neg (.praed (.var 0) P))
  | .neg φ => .neg (exPrp φ)
  | .et φ ψ => .et (exPrp φ) (exPrp ψ)
  | .vel φ ψ => .vel (exPrp φ) (exPrp ψ)
  | .si φ ψ => .necesse (.si (exPrp φ) (exPrp ψ))
  | .possibile φ => .possibile (exPrp φ)
  | .olim φ => .olim (exPrp φ)
  | .futurum φ => .futurum (exPrp φ)

theorem exPrp_sat {M : Model ι} (L : M.Verba ρ κ) (φ : Prp ι) :
    ∀ (τ : M.Time) (g : M.Assignatio), L.Sat (Frm.exPrp φ) τ g ↔ M.Verum φ τ := by
  induction φ with
  | A S P | E S P | I S P | O S P =>
    intro τ g
    simp only [Frm.exPrp, Frm.quilibet, Model.Verba.Sat, Model.Verba.val,
      Model.Assignatio.pone_idem, deRe_some, deRe_none, Model.Verum]
    grind
  | neg φ ih => intro τ g; simp only [Frm.exPrp, Model.Verba.Sat, Model.Verum, ih]
  | et φ ψ ih₁ ih₂ => intro τ g; simp only [Frm.exPrp, Model.Verba.Sat, Model.Verum, ih₁, ih₂]
  | vel φ ψ ih₁ ih₂ =>
    intro τ g; simp only [Frm.exPrp, Frm.vel, Model.Verba.Sat, Model.Verum, ih₁, ih₂]; grind
  | si φ ψ ih₁ ih₂ =>
    intro τ g
    simp only [Frm.exPrp, Frm.necesse, Frm.si, Model.Verba.Sat, Model.Verum, ih₁, ih₂]; grind
  | possibile φ ih => intro τ g; simp only [Frm.exPrp, Model.Verba.Sat, Model.Verum, ih]
  | olim φ ih => intro τ g; simp only [Frm.exPrp, Model.Verba.Sat, Model.Verum, ih]
  | futurum φ ih => intro τ g; simp only [Frm.exPrp, Model.Verba.Sat, Model.Verum, ih]

/-- A proposition of the term language is true exactly when its translation is. -/
theorem exPrp_verum {M : Model ι} (L : M.Verba ρ κ) (φ : Prp ι) (τ : M.Time) :
    L.Verum (Frm.exPrp φ) τ ↔ M.Verum φ τ := exPrp_sat L φ τ _

/-- So every consequence of the term language holds in the polyadic language. -/
theorem exPrp_sequitur {Γ : List (Prp ι)} {φ : Prp ι} (h : Γ ⊨ φ) :
    Γ.map (Frm.exPrp (ρ := ρ) (κ := κ)) ⊨ₚ Frm.exPrp φ := by
  intro M L τ hΓ
  rw [exPrp_verum]
  refine h M τ fun γ hγ => ?_
  rw [← exPrp_verum L]
  exact hΓ _ (List.mem_map.mpr ⟨γ, hγ, rfl⟩)

namespace Polyadica

section Theoremata

variable {M : Model ι} (L : M.Verba ρ κ) (τ : M.Time)
variable (S P Q : Trm ι) (R : ρ) (a b c : κ)

local notation "x" => (Nomen.var 0 : Nomen κ)
local notation "y" => (Nomen.var 1 : Nomen κ)

/-! ## Identity -/

/-- An individual parameter names a thing, so `a = a` is valid. -/
theorem idem_reflexiva : Frm.Valida ((Nomen.par a ≐ .par a : Frm ι ρ κ)) := by polyadice

theorem idem_symmetrica (s t : Nomen κ) : [(s ≐ t : Frm ι ρ κ)] ⊨ₚ t ≐ s := by polyadice

theorem idem_transitiva (s t r : Nomen κ) : [(s ≐ t : Frm ι ρ κ), t ≐ r] ⊨ₚ s ≐ r := by
  polyadice

/-- The indiscernibility of identicals, for a term and for either place of a verb. -/
theorem idem_praedicatum (s t : Nomen κ) : [(s ≐ t : Frm ι ρ κ), .praed s P] ⊨ₚ .praed t P := by
  polyadice

theorem idem_subiectum_verbi (s t r : Nomen κ) :
    [(s ≐ t : Frm ι ρ κ), .duo R s r] ⊨ₚ .duo R t r := by polyadice

theorem idem_obiectum_verbi (s t r : Nomen κ) :
    [(s ≐ t : Frm ι ρ κ), .duo R r s] ⊨ₚ .duo R r t := by polyadice

/-- "f(t₁ = t₂) = 1 iff f(t₁) = f(t₂) ∈ W": the zero-entity is identical with nothing, not
even with itself.  *Chimaera est chimaera* is false if there is no chimaera. -/
theorem idem_vacui_falsa (h : ¬ ∃ u, M.TrueOf S τ u) :
    ¬ L.Verum (.aliquis 0 (.praed x S) (x ≐ x)) τ := by
  polyadice

/-- And its negation is then true: a negative with an empty subject. -/
theorem non_idem_vacui_vera (h : ¬ ∃ u, M.TrueOf S τ u) :
    L.Verum (.aliquis 0 (.praed x S) (.neg (x ≐ x))) τ := by
  polyadice

/-! ## The identity theory of predication

"Every atomic sentence can be transformed into an identity statement": `Hs` is equivalent to
`(∃x.Hx)(s = x.)`, *Socrates is a man*, and `Lps` to `(∃x.Lxs)(p = x.)`, *Plato is a lover of
Socrates*. -/

theorem praedicatio_ut_identitas :
    L.Verum (.praed (.par a) P) τ ↔ L.Verum (.aliquis 0 (.praed x P) (.par a ≐ x)) τ := by
  polyadice

theorem verbum_ut_identitas :
    L.Verum (.duo R (.par a) (.par b)) τ ↔
      L.Verum (.aliquis 0 (.duo R x (.par b)) (.par a ≐ x)) τ := by
  polyadice

/-- The categoricals on Ockham's analysis, with the predicate quantified:
`(∀x.S)(∃y.P)(x. = y.)`. -/
theorem A_ut_identitas :
    L.Verum (Frm.exPrp (.A S P)) τ ↔
      L.Verum (.quilibet 0 (.praed x S) (.aliquis 1 (.praed y P) (x ≐ y))) τ := by
  simp only [Frm.exPrp]; polyadice

theorem O_ut_identitas :
    L.Verum (Frm.exPrp (.O S P)) τ ↔
      L.Verum (.aliquis 0 (.praed x S) (.quilibet 1 (.praed y P) (.neg (x ≐ y)))) τ := by
  simp only [Frm.exPrp]; polyadice

/-! ## Oblique terms and the relational syllogism -/

/-- *Omnis homo videt omnem asinum; Brunellus est asinus; ergo omnis homo videt Brunellum.* -/
theorem ab_obliquo_distributo :
    [(.quilibet 0 (.praed x S) (.quilibet 1 (.praed y P) (.duo R x y)) : Frm ι ρ κ),
      .praed (.par a) P] ⊨ₚ .quilibet 0 (.praed x S) (.duo R x (.par a)) := by
  polyadice

/-- *Socrates videt Brunellum; Brunellus est asinus; ergo Socrates videt aliquem asinum.* -/
theorem ad_obliquum_particulare :
    [(.duo R (.par a) (.par b) : Frm ι ρ κ), .praed (.par b) P] ⊨ₚ
      .aliquis 1 (.praed y P) (.duo R (.par a) y) := by
  polyadice

/-- From the determinate to the confused: *quendam asinum omnis homo videt; ergo omnis homo
videt aliquem asinum.* -/
theorem a_determinata_ad_confusam :
    [(.aliquis 1 (.praed y P) (.quilibet 0 (.praed x S) (.duo R x y)) : Frm ι ρ κ)] ⊨ₚ
      .quilibet 0 (.praed x S) (.aliquis 1 (.praed y P) (.duo R x y)) := by
  polyadice

/-- The reciprocal: *omnis homo amat se; ergo omnis homo amat aliquem hominem*
(`se_ad_quendam` of `Relativa`). -/
theorem a_reciproco :
    [(.quilibet 0 (.praed x S) (.duo R x x) : Frm ι ρ κ)] ⊨ₚ
      .quilibet 0 (.praed x S) (.aliquis 1 (.praed y S) (.duo R x y)) := by
  polyadice

/-- The syllogism in an oblique term, which the term language cannot state: *omnis equus est
animal; ergo quod est caput equi est caput animalis*, for whatever there is. -/
theorem caput_equi :
    [(Frm.exPrp (.A S P) : Frm ι ρ κ)] ⊨ₚ
      .quidlibet 0 (.si (.aliquis 1 (.praed y S) (.duo R x y))
        (.aliquis 1 (.praed y P) (.duo R x y))) := by
  simp only [Frm.exPrp]; polyadice

/-- With the complex term as subject the conclusion has existential import, and needs the
constantia: *et aliquid est caput equi*. -/
theorem caput_equi_cum_constantia :
    [(Frm.exPrp (.A S P) : Frm ι ρ κ),
      .aliquid 0 (.aliquis 1 (.praed y S) (.duo R x y))] ⊨ₚ
      .quilibet 0 (.aliquis 1 (.praed y S) (.duo R x y))
        (.aliquis 1 (.praed y P) (.duo R x y)) := by
  simp only [Frm.exPrp]; polyadice

/-- A three-place verb: *Socrates dat Brunellum Platoni; Brunellus est asinus; ergo Socrates
dat aliquem asinum Platoni.* -/
theorem ad_obliquum_trium :
    [(.tria R (.par a) (.par b) (.par c) : Frm ι ρ κ), .praed (.par b) P] ⊨ₚ
      .aliquis 1 (.praed y P) (.tria R (.par a) y (.par c)) := by
  polyadice

/-! ## The descriptor -/

/-- *The S is P* implies *some S is P*. -/
theorem unicus_ad_aliquem :
    [(.unicus 0 (.praed x S) (.praed x P) : Frm ι ρ κ)] ⊨ₚ .aliquis 0 (.praed x S) (.praed x P) := by
  polyadice

/-- If only one thing is S, *some S is P* implies *the S is P*. -/
theorem aliquis_ad_unicum (h : M.Singularis S) (h' : L.Verum (.aliquis 0 (.praed x S) (.praed x P)) τ) :
    L.Verum (.unicus 0 (.praed x S) (.praed x P)) τ := by
  unfold Model.Singularis at h
  polyadice

/-! ## Ampliation: the divided and the composite sense

Klima's (2') and (3'): *quod est album potest esse non album* is satisfiable, *possibile est
album esse non album* is not. -/

theorem sensus_compositus_impossibilis :
    ¬ Frm.Possibilis (.possibile (.aliquis 0 (.praed x S) (.praed x (.non S))) : Frm ι ρ κ) := by
  rintro ⟨M, L, τ, h⟩
  polyadice

/-- The composite sense implies the ampliated one, (1'): *album vel quod potest esse album
potest esse P*. -/
theorem a_sensu_composito :
    [(.possibile (.aliquis 0 (.praed x S) (.praed x P)) : Frm ι ρ κ)] ⊨ₚ
      .aliquis 0 (.praed x (.vel S (.possibile S))) (.possibile (.praed x P)) := by
  polyadice

/-- The restricted variable keeps its value under the ampliator: the divided sense
`(∃x.S)◇(P x.)` is `(∃x.S)(x. est possibiliter P)`. -/
theorem sensus_divisus :
    L.Verum (.aliquis 0 (.praed x S) (.possibile (.praed x P))) τ ↔
      L.Verum (.aliquis 0 (.praed x S) (.praed x (.possibile P))) τ := by
  polyadice

end Theoremata

/-! ## What does not follow -/

vocabulum Res := homo, asinus, albus
inductive Verbum | videt deriving DecidableEq
inductive Nomina | socrates | plato deriving DecidableEq

local notation "x" => (Nomen.var 0 : Nomen Nomina)
local notation "y" => (Nomen.var 1 : Nomen Nomina)

-- so that the simplifier sees through the model to its things, the pairs of booleans
set_option allowUnsafeReducibility true in
attribute [local reducible] Model.simplex Model.exExtensione

/-- Two men and two donkeys; each man sees only the donkey that goes with him. -/
@[reducible] noncomputable def stabulum : Model Res :=
  Model.simplex (Bool × Bool) fun a u => match a with
    | .homo => u.1 = true
    | .asinus => u.1 = false
    | .albus => False

def visus : stabulum.Verba Verbum Nomina where
  duo := fun _ _ u v => u.2 = v.2
  tria := fun _ _ _ _ _ => False
  ind := fun a => match a with
    | .socrates => (true, true)
    | .plato => (true, false)

/-- The same names, with a verb that nothing bears to itself. -/
def alienus : stabulum.Verba Verbum Nomina where
  duo := fun _ _ u v => u ≠ v
  tria := fun _ _ _ _ _ => False
  ind := visus.ind

/-- From the confused to the determinate there is no consequence: *omnis homo videt aliquem
asinum* does not give *quendam asinum omnis homo videt*. -/
theorem a_confusa_ad_determinatam_non_valet :
    ¬ [(.quilibet 0 (.praed x homo) (.aliquis 1 (.praed y asinus) (.duo .videt x y)) :
        Frm Res Verbum Nomina)] ⊨ₚ
      .aliquis 1 (.praed y asinus) (.quilibet 0 (.praed x homo) (.duo .videt x y)) := by
  refine Frm.non_sequitur stabulum visus () ?_ ?_ <;>
    simp [Model.Verba.Verum, Model.Verba.Sat, Model.Verba.val, Frm.quilibet, visus,
      Model.Assignatio.pone, Model.simplex_trueOf_atom, deRe]

/-- Two names of things of one kind need not name one thing. -/
theorem idem_non_sequitur_ex_specie :
    ¬ [(.praed (.par .socrates) homo : Frm Res Verbum Nomina), .praed (.par .plato) homo] ⊨ₚ
      Nomen.par .socrates ≐ .par .plato := by
  refine Frm.non_sequitur stabulum visus () ?_ ?_ <;>
    simp [Model.Verba.Verum, Model.Verba.Sat, Model.Verba.val, visus, Model.simplex_trueOf_atom, deRe]

/-- A verb is not thereby reciprocal: *Socrates videt aliquem hominem* does not give
*Socrates videt se*. -/
theorem ad_reciprocum_non_valet :
    ¬ [(.aliquis 1 (.praed y homo) (.duo .videt (.par .socrates) y) : Frm Res Verbum Nomina)] ⊨ₚ
      .duo .videt (.par .socrates) (.par .socrates) := by
  refine Frm.non_sequitur stabulum alienus () ?_ ?_ <;>
    simp [Model.Verba.Verum, Model.Verba.Sat, Model.Verba.val, alienus, visus, Model.simplex_trueOf_atom, deRe,
      Model.Assignatio.pone]

end Polyadica

end Thomistica
