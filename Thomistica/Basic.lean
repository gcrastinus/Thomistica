import Lean

/-
# Thomistica.Basic

The semantic core.  Sources:

* G. Klima, "The Semantic Principles Underlying Saint Thomas Aquinas's Metaphysics of Being",
  *Medieval Philosophy and Theology* 5 (1996) 87–141.  Cited below as **SP**, with note numbers.
* G. Klima, *Nova Ars Artium* (1988/2024), Essays II–VII.  Cited as **NAA II**, **NAA IV**, etc.
* T. Parsons, *Articulating Medieval Logic* (2014), §1.4.  Cited as **Parsons**.
* John of St. Thomas, *Outlines of Formal Logic*, tr. F. C. Wade (1955), the *Summulae* of the
  *Ars Logica*.  Cited as **JST** by book, chapter and page of the translation.

The construction follows SP nn. 40, 47, 48 and the appendix of NAA VI:

* a universe `W` of everything that can be signified or supposited for, whether actual or not;
* a zero-entity `0 ∉ W`, the value of empty terms.  Here `0` is `none : Option W`;
* for each index `t`, the set `A(t)` of what is actual, and inside it the real beings `Re(t)`;
* for each common term `P` a signification `SGT(P)(u)(t) ∈ W ∪ {0}`: the individualized form
  that `P` signifies in the thing `u` at `t`.

`P` is true of `u` at `t` iff `SGT(P)(u)(t) ∈ A(t)` (the inherence theory of predication).
Nothing is assumed about what the significata are.  In particular a model may set
`SGT(P)(u)(t) = u`, which gives the nominalist ontology (SP n. 40; NAA V appendix (4)).
-/

namespace Thomistica

/-- A model for a vocabulary `ι` of simple (categorematic) terms. -/
structure Model (ι : Type) where
  /-- `W`: whatever can be signified, thought of, or supposited for (actual or not). -/
  Thing : Type
  /-- The indices of evaluation: times, or more generally situations (NAA IV §5). -/
  Time : Type
  /-- `before t' t`: `t'` is earlier than `t`.  No order axioms are imposed. -/
  before : Time → Time → Prop
  /-- `A(t)`: what is actual at `t`.  This is being in the sense of the copula
  (*ens ut verum*), so it includes beings of reason: `Ra(t) = A(t)` (NAA VI appendix). -/
  actual : Time → Thing → Prop
  /-- `Re(t)`: real beings at `t`, those in the ten categories (*ens reale*). -/
  real : Time → Thing → Prop
  /-- What subsists at `t`: being in the primary sense, *quod est* (SP §VII). -/
  subsistent : Time → Thing → Prop
  real_actual : ∀ {t u}, real t u → actual t u
  subsistent_real : ∀ {t u}, subsistent t u → real t u
  /-- `SGT(P)(u)(t)`: the ultimate significate of the term `P` in the thing `u` at `t`.
  `none` means `P` is not interpreted for `u` (SP n. 40: "red" in the number 2). -/
  sg : ι → Thing → Time → Option Thing
  /-- `SGT(est₁)(u)(t)`: the act of being of `u` at `t` (NAA VI). -/
  esse : Thing → Time → Option Thing
  /-- NAA VI appendix clause (4): the act of being of `u` is actual iff `u` is a real being. -/
  esse_actual : ∀ t u, (∃ e, esse u t = some e ∧ actual t e) ↔ real t u
  /-- Which things are human minds. -/
  mind : Thing → Prop
  /-- `Con(m,t)(P)`: the concept that `P` immediately signifies in the mind `m` at `t`
  (SP n. 49; NAA VII §7).  Its content, applied to things, is `sg`. -/
  concept : ι → Thing → Time → Option Thing
  /-- The spoken or written word itself, as a thing (for material supposition). -/
  word : ι → Option Thing

variable {ι : Type}

/-- `M.Act t o`: the semantic value `o` is an actual thing at `t`.  The zero-entity never is. -/
def Model.Act (M : Model ι) (t : M.Time) (o : Option M.Thing) : Prop :=
  ∃ v, o = some v ∧ M.actual t v

/-- The analogical senses of "being" (SP §§III, VII).
`primarius`: of what subsists (substance), being *simpliciter*.
`realis`: of whatever is in the ten categories, including inherent forms (*quo aliquid est*).
`rationis`: the sense of the copula, true also of privations and other beings of reason. -/
inductive Sensus
  | primarius
  | realis
  | rationis
  deriving DecidableEq, Repr

/-- Terms.  Every term can stand as subject or predicate of a categorical proposition. -/
inductive Trm (ι : Type) : Type
  /-- A simple concrete term `P` ("white", "man") in personal supposition. -/
  | atom (a : ι)
  /-- The infinite term *non-P* (NAA II §5, IV clause fs5). -/
  | non (p : Trm ι)
  /-- Restriction: "P that is Q" ("white man"). -/
  | et (p q : Trm ι)
  /-- Disjunct term: "P or Q". -/
  | vel (p q : Trm ι)
  /-- Past ampliation: "what was P". -/
  | olim (p : Trm ι)
  /-- Future ampliation: "what will be P". -/
  | futurum (p : Trm ι)
  /-- Modal ampliation: "what can be P" (Klima's ampliator ∇, NAA IV §6). -/
  | possibile (p : Trm ι)
  /-- The abstract counterpart `[P]` of a simple term ("whiteness", "humanity"), SP principle (4). -/
  | abs (a : ι)
  /-- "An S's [P]": the P-ness of something that is S (SP scheme (EP), clause ii). -/
  | absDe (a : ι) (s : Trm ι)
  /-- "Being" as an absolute predicate, in a given sense. -/
  | ens (s : Sensus)
  /-- `P` in simple supposition: standing for the concept, the nature as it is in the mind. -/
  | simplex (a : ι)
  /-- `P` in material supposition: standing for the word itself. -/
  | materialis (a : ι)
  /-- "Other than P": whatever P is not true of, existing or not.  Used in expounding
  exclusive and exceptive propositions (JST II.24). -/
  | aliud (p : Trm ι)
  /-- Appellation (JST II.15): the term `d` applied to what `a` formally signifies.
  `appellans magnus logicus` is "great logician": great under the formality of logic. -/
  | appellans (d : Trm ι) (a : ι)
  /-- `d` applied to a thing under some formality or other.  With verbs for acts of the soul
  this is the object placed before the verb, "the one approaching I know" (JST II.15 rule 4). -/
  | subAliquo (d : Trm ι)

/-- `M.TrueOf P t u`: the term `P` is verified of the thing `u` at `t`.
For a simple term this is the inherence principle, SP principle (2). -/
def Model.TrueOf (M : Model ι) : Trm ι → M.Time → M.Thing → Prop
  | .atom a, t, u => M.Act t (M.sg a u t)
  | .non p, t, u => M.actual t u ∧ ¬ M.TrueOf p t u
  | .et p q, t, u => M.TrueOf p t u ∧ M.TrueOf q t u
  | .vel p q, t, u => M.TrueOf p t u ∨ M.TrueOf q t u
  | .olim p, t, u => ∃ t', M.before t' t ∧ M.TrueOf p t' u
  | .futurum p, t, u => ∃ t', M.before t t' ∧ M.TrueOf p t' u
  | .possibile p, _, u => ∃ t', M.TrueOf p t' u
  | .abs a, t, v => M.actual t v ∧ ∃ u, M.sg a u t = some v
  | .absDe a s, t, v => M.actual t v ∧ ∃ u, M.TrueOf s t u ∧ M.sg a u t = some v
  | .ens .primarius, t, u => M.subsistent t u
  | .ens .realis, t, u => M.real t u
  | .ens .rationis, t, u => M.actual t u
  | .simplex a, t, v => M.actual t v ∧ ∃ m, M.mind m ∧ M.concept a m t = some v
  | .materialis a, t, v => M.actual t v ∧ M.word a = some v
  | .aliud p, t, u => ¬ M.TrueOf p t u
  | .appellans d a, t, u => ∃ f, M.sg a u t = some f ∧ M.actual t f ∧ M.TrueOf d t f
  | .subAliquo d, t, u => ∃ a f, M.sg a u t = some f ∧ M.actual t f ∧ M.TrueOf d t f

/-- The (personal) supposita of a term at `t`: the things it is true of.
SP principle (3) and n. 47.  A term with no supposita "supposits for nothing". -/
def Model.Supponit (M : Model ι) (S : Trm ι) (t : M.Time) (u : M.Thing) : Prop :=
  M.TrueOf S t u

/-- A term is empty at `t` when it supposits for nothing. -/
def Model.Vacuus (M : Model ι) (S : Trm ι) (t : M.Time) : Prop :=
  ¬ ∃ u, M.TrueOf S t u

/-- Propositions: the four categorical forms, and hypothetical (compound) propositions. -/
inductive Prp (ι : Type) : Type
  /-- Universal affirmative: *omnis S est P*. -/
  | A (S P : Trm ι)
  /-- Universal negative: *nullus S est P*. -/
  | E (S P : Trm ι)
  /-- Particular (or indefinite, or singular) affirmative: *quidam S est P*. -/
  | I (S P : Trm ι)
  /-- Particular negative: *quidam S non est P*, read as *non omnis S est P*. -/
  | O (S P : Trm ι)
  /-- Negation of the whole proposition (*negatio negans*). -/
  | neg (φ : Prp ι)
  /-- Copulative. -/
  | et (φ ψ : Prp ι)
  /-- Disjunctive. -/
  | vel (φ ψ : Prp ι)
  /-- Conditional, read as a consequence holding at every index of the model. -/
  | si (φ ψ : Prp ι)
  /-- *Possibile est φ*: the modal proposition in the composite sense (de dicto). -/
  | possibile (φ : Prp ι)
  /-- "It was the case that φ". -/
  | olim (φ : Prp ι)
  /-- "It will be the case that φ". -/
  | futurum (φ : Prp ι)

/-- Truth of a proposition at `t` in `M`.  SP principle (5): an affirmative categorical is
true iff its predicate is true of all (or some) of the supposita of its subject.
A universal affirmative has existential import; the negatives are the contradictories of the
affirmatives, so they are true when the subject is empty (NAA II §4; Parsons §1.4). -/
def Model.Verum (M : Model ι) : Prp ι → M.Time → Prop
  | .A S P, t => (∃ u, M.TrueOf S t u) ∧ ∀ u, M.TrueOf S t u → M.TrueOf P t u
  | .E S P, t => ¬ ∃ u, M.TrueOf S t u ∧ M.TrueOf P t u
  | .I S P, t => ∃ u, M.TrueOf S t u ∧ M.TrueOf P t u
  | .O S P, t => ¬ ((∃ u, M.TrueOf S t u) ∧ ∀ u, M.TrueOf S t u → M.TrueOf P t u)
  | .neg φ, t => ¬ M.Verum φ t
  | .et φ ψ, t => M.Verum φ t ∧ M.Verum ψ t
  | .vel φ ψ, t => M.Verum φ t ∨ M.Verum ψ t
  | .si φ ψ, _ => ∀ t', M.Verum φ t' → M.Verum ψ t'
  | .possibile φ, _ => ∃ t', M.Verum φ t'
  | .olim φ, t => ∃ t', M.before t' t ∧ M.Verum φ t'
  | .futurum φ, t => ∃ t', M.before t t' ∧ M.Verum φ t'

/-- *Necesse est φ*. -/
def Prp.necesse (φ : Prp ι) : Prp ι := .neg (.possibile (.neg φ))

/-! ## Consequence -/

/-- Formal consequence: in every model, at every index, if the premises are true so is the
conclusion.  This holds in virtue of form alone, for every reinterpretation of the terms. -/
def Sequitur (Γ : List (Prp ι)) (φ : Prp ι) : Prop :=
  ∀ (M : Model ι) (t : M.Time), (∀ γ ∈ Γ, M.Verum γ t) → M.Verum φ t

/-- Material consequence, good *simpliciter*: it holds at every index of this one model,
that is, given what the terms actually signify. -/
def Model.Sequitur (M : Model ι) (Γ : List (Prp ι)) (φ : Prp ι) : Prop :=
  ∀ t : M.Time, (∀ γ ∈ Γ, M.Verum γ t) → M.Verum φ t

/-- Material consequence *ut nunc*: it holds at the index `t`, as things now stand. -/
def Model.SequiturUtNunc (M : Model ι) (t : M.Time) (Γ : List (Prp ι)) (φ : Prp ι) : Prop :=
  (∀ γ ∈ Γ, M.Verum γ t) → M.Verum φ t

/-- A proposition is formally valid when it is true in every model at every index. -/
def Valida (φ : Prp ι) : Prop := ∀ (M : Model ι) (t : M.Time), M.Verum φ t

/-- A proposition is satisfiable when some model makes it true at some index. -/
def Possibilis (φ : Prp ι) : Prop := ∃ (M : Model ι) (t : M.Time), M.Verum φ t

theorem Sequitur.materialis {Γ : List (Prp ι)} {φ : Prp ι} (h : Sequitur Γ φ) (M : Model ι) :
    M.Sequitur Γ φ := fun t => h M t

theorem Model.Sequitur.utNunc {M : Model ι} {Γ : List (Prp ι)} {φ : Prp ι}
    (h : M.Sequitur Γ φ) (t : M.Time) : M.SequiturUtNunc t Γ φ := h t

/-! ## Notation

`open Thomistica` gives the Latin forms.  Terms must be of type `Trm ι`. -/

@[inherit_doc] scoped prefix:max "non-" => Trm.non
@[inherit_doc] scoped notation:60 "omnis " S:max " est " P:max => Prp.A S P
@[inherit_doc] scoped notation:60 "nullus " S:max " est " P:max => Prp.E S P
@[inherit_doc] scoped notation:60 "quidam " S:max " est " P:max => Prp.I S P
@[inherit_doc] scoped notation:60 "quidam " S:max " non " " est " P:max => Prp.O S P
@[inherit_doc] scoped infix:50 " ⊨ " => Sequitur

/-- Past-tensed copula with the "common analysis" of ampliation (NAA IV §6):
*quidam S fuit P* is "what is or was S was P". -/
def Prp.fuit (S P : Trm ι) : Prp ι := .I (.vel S (.olim S)) (.olim P)
/-- *quidam S erit P*: "what is or will be S will be P". -/
def Prp.erit (S P : Trm ι) : Prp ι := .I (.vel S (.futurum S)) (.futurum P)
/-- *quidam S potest esse P*: "what is or can be S can be P". -/
def Prp.potest (S P : Trm ι) : Prp ι := .I (.vel S (.possibile S)) (.possibile P)

/-! ### Divided modal predicates (JST II.21)

In a divided modal the mode bears on the copula: *homo necessario disputat*. -/

/-- *Necessario P*: true of what is P at every index. -/
def Trm.necessario (P : Trm ι) : Trm ι := .aliud (.possibile (.aliud P))
/-- *Impossibiliter P*: true of what is P at no index. -/
def Trm.impossibiliter (P : Trm ι) : Trm ι := .aliud (.possibile P)

/-! ### Relatives (JST II.13) -/

/-- *S qui est R*: the relative of identity brings back its antecedent restrictively, for
those supposita of S of which R is verified.  See `Thomistica.Relativa`. -/
def Trm.qui (S R : Trm ι) : Trm ι := .et S R

/-! ### Exponibles (JST II.24)

Each is the copulative of its exponents; see `Thomistica.Exponibilia`. -/

/-- *Tantum S est P*: an S is P, and nothing other than an S is P. -/
def Prp.tantum (S P : Trm ι) : Prp ι := .et (.I S P) (.E (.aliud S) P)

/-- *Omnis S praeter X est P*. -/
def Prp.praeter (S X P : Trm ι) : Prp ι :=
  .et (.A (.et S (.aliud X)) P) (.et (.A X S) (.E X P))

/-- *Quia est R, est P*: the necessary connexion of P with R. -/
def Prp.quia (R P : Trm ι) : Prp ι := .si (.I R R) (.A R P)

/-- The reduplicative as the older logicians expound it, with all four exponents. -/
def Prp.inquantum (S R P : Trm ι) : Prp ι :=
  .et (.A S P) (.et (.A S R) (.et (.A R P) (.quia R P)))

/-- *S inquantum R est P*, where R is a condition: if an S is P, it is R. -/
def Prp.subCondicione (S R P : Trm ι) : Prp ι := .si (.I S P) (.A (.et S P) R)

/-- *S incipit esse P*: an S is P, and it was not before the case that an S is P. -/
def Prp.incipit (S P : Trm ι) : Prp ι := .et (.I S P) (.neg (.olim (.I S P)))

/-! ### Enumerations (JST III.2–3)

Copulatives, disjunctives and disjunct terms of any length; see `Thomistica.Inductio`. -/

/-- A proposition true everywhere, the copulative of no propositions. -/
def Prp.verum : Prp ι := .si (.I (.ens .rationis) (.ens .rationis)) (.I (.ens .rationis) (.ens .rationis))

/-- The copulative of a list of propositions: "φ, and ψ, and …". -/
def Prp.coniunctio : List (Prp ι) → Prp ι
  | [] => .verum
  | φ :: l => .et φ (Prp.coniunctio l)

/-- The disjunctive of a list of propositions: "φ, or ψ, or …". -/
def Prp.disiunctio : List (Prp ι) → Prp ι
  | [] => .neg .verum
  | φ :: l => .vel φ (Prp.disiunctio l)

/-- The disjunct term of a list of terms: "this or that or …". -/
def Trm.disiunctus : List (Trm ι) → Trm ι
  | [] => .et (.ens .rationis) (.aliud (.ens .rationis))
  | s :: l => .vel s (Trm.disiunctus l)

/-! ## The tactic -/

/-- A marker that `t` is one of the indices under consideration.  It is always true.  The
tactic states it for each index in view and attaches it to every modal quantifier, so that a
mode can be instantiated at the present index and at any index another mode has supplied. -/
def Model.Praesens (M : Model ι) (_t : M.Time) : Prop := True

theorem Model.Praesens.intro (M : Model ι) (t : M.Time) : M.Praesens t := trivial

theorem verum_possibile_praesens (M : Model ι) (φ : Prp ι) (t : M.Time) :
    M.Verum (.possibile φ) t ↔ ∃ t', M.Praesens t' ∧ M.Verum φ t' := by
  simp [Model.Verum, Model.Praesens]

theorem verum_si_praesens (M : Model ι) (φ ψ : Prp ι) (t : M.Time) :
    M.Verum (.si φ ψ) t ↔ ∀ t', M.Praesens t' → M.Verum φ t' → M.Verum ψ t' := by
  simp [Model.Verum, Model.Praesens]

theorem trueOf_possibile_praesens (M : Model ι) (p : Trm ι) (t : M.Time) (u : M.Thing) :
    M.TrueOf (.possibile p) t u ↔ ∃ t', M.Praesens t' ∧ M.TrueOf p t' u := by
  simp [Model.TrueOf, Model.Praesens]

open Lean Elab Tactic Meta in
/-- Record `M.Praesens t` for every index `t` in the context. -/
elab "praesentia" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOfArity ``Model.Time 2 then
      let prf ← mkAppM ``Model.Praesens.intro #[ty.getArg! 1, d.toExpr]
      let pty ← inferType prf
      liftMetaTactic fun g => do
        let g ← g.assert `praesens pty prf
        let (_, g) ← g.intro1
        return [g]

/-- The basic tactic for checking a consequence or a truth condition: unfold the semantics
and let `grind` finish.

It first keeps the inherence condition `M.Act t (M.sg a u t)` folded, which is enough for
arguments that turn on form alone, and unfolds it only if that fails.  Modal quantifiers are
guarded by `Model.Praesens`, so that *necesse*, *possibile* and the conditional are applied
at the indices in view; if that fails the plain unfolding is tried. -/
macro "scholastice" : tactic =>
  `(tactic| (
      try unfold Sequitur
      try unfold Model.Sequitur
      try unfold Model.SequiturUtNunc
      try unfold Valida
      intros
      praesentia
      first
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum.eq_1, Model.Verum.eq_2,
            Model.Verum.eq_3, Model.Verum.eq_4, Model.Verum.eq_5, Model.Verum.eq_6,
            Model.Verum.eq_7, Model.Verum.eq_10, Model.Verum.eq_11, verum_si_praesens,
            verum_possibile_praesens, Model.TrueOf.eq_1, Model.TrueOf.eq_2, Model.TrueOf.eq_3,
            Model.TrueOf.eq_4, Model.TrueOf.eq_5, Model.TrueOf.eq_6, Model.TrueOf.eq_8,
            Model.TrueOf.eq_9, Model.TrueOf.eq_10, Model.TrueOf.eq_11, Model.TrueOf.eq_12,
            Model.TrueOf.eq_13, Model.TrueOf.eq_14, Model.TrueOf.eq_15, Model.TrueOf.eq_16,
            Model.TrueOf.eq_17, trueOf_possibile_praesens] at *
           grind)
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum.eq_1, Model.Verum.eq_2,
            Model.Verum.eq_3, Model.Verum.eq_4, Model.Verum.eq_5, Model.Verum.eq_6,
            Model.Verum.eq_7, Model.Verum.eq_10, Model.Verum.eq_11, verum_si_praesens,
            verum_possibile_praesens, Model.TrueOf.eq_1, Model.TrueOf.eq_2, Model.TrueOf.eq_3,
            Model.TrueOf.eq_4, Model.TrueOf.eq_5, Model.TrueOf.eq_6, Model.TrueOf.eq_8,
            Model.TrueOf.eq_9, Model.TrueOf.eq_10, Model.TrueOf.eq_11, Model.TrueOf.eq_12,
            Model.TrueOf.eq_13, Model.TrueOf.eq_14, Model.TrueOf.eq_15, Model.TrueOf.eq_16,
            Model.TrueOf.eq_17, trueOf_possibile_praesens] at *
           grind [Model.Act, Model.subsistent_real, Model.real_actual])
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum.eq_1, Model.Verum.eq_2,
            Model.Verum.eq_3, Model.Verum.eq_4, Model.Verum.eq_5, Model.Verum.eq_6,
            Model.Verum.eq_7, Model.Verum.eq_10, Model.Verum.eq_11, verum_si_praesens,
            verum_possibile_praesens, Model.TrueOf.eq_1, Model.TrueOf.eq_2, Model.TrueOf.eq_3,
            Model.TrueOf.eq_4, Model.TrueOf.eq_5, Model.TrueOf.eq_6, Model.TrueOf.eq_8,
            Model.TrueOf.eq_9, Model.TrueOf.eq_10, Model.TrueOf.eq_11, Model.TrueOf.eq_12,
            Model.TrueOf.eq_13, Model.TrueOf.eq_14, Model.TrueOf.eq_15, Model.TrueOf.eq_16,
            Model.TrueOf.eq_17, trueOf_possibile_praesens, Model.Act] at *
           grind)
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum, Model.TrueOf] at *
           grind)
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum, Model.TrueOf] at *
           grind [Model.Act, Model.subsistent_real, Model.real_actual])
        | (simp only [
            List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Model.Supponit, Model.Vacuus, Prp.fuit, Prp.erit, Prp.potest,
            Prp.necesse, Prp.tantum, Prp.praeter, Prp.quia, Prp.inquantum, Prp.subCondicione,
            Prp.incipit, Trm.necessario, Trm.impossibiliter, Trm.qui, Prp.verum, Prp.coniunctio,
            Prp.disiunctio, Trm.disiunctus, List.map, Model.Verum, Model.TrueOf, Model.Act] at *
           grind)
        | grind))

end Thomistica
