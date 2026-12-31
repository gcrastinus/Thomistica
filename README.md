# Thomistica

A Lean 4 formalization of the semantics Gyula Klima reconstructs for Aristotelian-scholastic,
and in particular Thomistic, logic. It is meant for checking arguments: you state a consequence
in the traditional forms and Lean either verifies it or you exhibit a countermodel.

Sources:

- **SP** — G. Klima, "The Semantic Principles Underlying Saint Thomas Aquinas's Metaphysics of
  Being", *Medieval Philosophy and Theology* 5 (1996).
- **NAA** — G. Klima, *Nova Ars Artium* (1988/2024), Essays II–VII.
- **Parsons** — T. Parsons, *Articulating Medieval Logic* (2014), used as an outside check on
  empty terms (§1.4, §2.7.3).
- **JST** — John of St. Thomas, *Outlines of Formal Logic* (the *Summulae* of the *Ars
  Logica*), tr. F. C. Wade (1955): II.13 relatives, II.15 appellation, II.20–22 modals, II.23 hypotheticals, II.24 exponibles, III.2–3 induction, III.7 reduction, III.8 the expository syllogism, III.9 finding the middle, III.14 fallacies,
  III.1 and III.11–13 consequence. Cited by page of the translation.

Core Lean only; no Mathlib. Built with Lean 4.37.1.

## Getting started

**Read.** Start with [Tutorial.lean](Tutorial.lean): ten short sections that declare terms,
check a consequence, refute one with a countermodel, and use the library's theorems by name.
It is part of the build, so everything in it is proved.

**In the browser, nothing to install.** On the repository's GitHub page choose
*Code → Codespaces → Create codespace*. An editor opens with Lean installed, the library built
(this takes a few minutes the first time) and the tutorial open.

**On your own machine.**

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager, and
   [VS Code](https://code.visualstudio.com) with the *Lean 4* extension.
2. Clone the repository and build it. The right Lean version is downloaded automatically.

   ```bash
   lake build
   ```

3. Open the folder in VS Code and open `Tutorial.lean`. Put the cursor inside a proof to see
   its state; a red underline is something Lean rejects.

**Check an argument of your own.** Make a new file in this folder, for example `Mea.lean`:

```lean
import Thomistica
open Thomistica

vocabulum Res := homo, animal, lapis

example : [omnis homo est animal, nullus animal est lapis] ⊨ nullus homo est lapis := by
  scholastice
```

If Lean accepts it, the consequence is formally valid. If `scholastice` is underlined in red,
no proof was found; section 4 of the tutorial shows how to refute the consequence with a
countermodel.

**Without Lean.** [web/](web/) holds a checker for the browser, which decides categorical,
tensed, modal and exponible consequences in JavaScript and shows a countermodel when one
fails. It is tested against the library; see its README.

**Use it from another Lean project.** Add this to that project's `lakefile.toml`, then
`import Thomistica`:

```toml
[[require]]
name = "Thomistica"
git = "https://github.com/gcrastinus/Thomistica"
rev = "main"
```

## The semantics in one page

A model (`Model ι`, in `Thomistica/Basic.lean`) for a vocabulary `ι` of simple terms has:

| Field | Klima | Meaning |
|---|---|---|
| `Thing` | W | whatever can be signified or supposited for, actual or not |
| `Time` | T, S | times, or situations |
| `actual t u` | A(t) = Ra(t) | being in the sense of the copula, *ens ut verum* |
| `real t u` | Re(t) | real being, in the ten categories |
| `subsistent t u` | is₁ | being in the primary sense, *quod est* |
| `sg P u t` | SGT(P)(u)(t) | the form `P` signifies in `u` at `t`; `none` is the zero-entity |
| `esse u t` | SGT(est₁)(u)(t) | the act of being of `u` |
| `concept P m t` | Con(m,t)(P) | the concept `P` immediately signifies in mind `m` |

A simple term `P` is **true of** `u` at `t` iff `sg P u t` is actual: the inherence theory of
predication. A term **supposits** for what it is true of. Truth of the categoricals:

- *omnis S est P*: S supposits for something, and P is true of all its supposita;
- *quidam S est P*: P is true of some suppositum of S;
- *nullus S est P*, *quidam S non est P*: the contradictories of the two above.

So affirmatives with an empty term are false and negatives true, as in Parsons.

Terms (`Trm ι`): simple `atom`, infinite `non-P`, restricted `et`, disjunct `vel`, ampliated
`olim` / `futurum` / `possibile`, abstract `abs` ("whiteness"), `absDe a S` ("an S's
whiteness"), `ens` in three senses (`primarius`, `realis`, `rationis`), and a simple term in
`simplex` or `materialis` supposition. For John of St. Thomas there are also `aliud P` ("other
than P"), `appellans d a` (`d` said of what `a` formally signifies: *magnus logicus*) and
`subAliquo d` (`d` said of a thing under some formality or other). Divided modal predicates
are `.possibile P`, `P.necessario` and `P.impossibiliter`; composite modals with a chosen mode
and quality are `.modalis m v φ`.

Exponibles are defined propositions, each the conjunction of its exponents: `tantum S est P`,
`omnis S praeter X est P`, `omnis S inquantum R est P`, `.quia R P`, `.subCondicione S R P`,
`.incipit S P`. `scholastice` unfolds them.

Nothing is assumed about what the significata are. A model may identify `sg P u t` with `u`
(nominalism) or keep forms distinct (Aquinas); theses such as the real distinction are
definitions you may assume, not axioms.

## Three kinds of check

```lean
import Thomistica
open Thomistica

vocabulum Voc := homo, animal, lapis

-- 1. Formal validity: true under every interpretation.
example : [nullus lapis est animal, omnis homo est animal] ⊨ nullus homo est lapis := by
  scholastice

-- 2. Material consequence: good given what the terms signify in M.
example (M : Model Voc) (perSe : ∀ t u, M.TrueOf homo t u → M.TrueOf animal t u) :
    M.Sequitur [quidam lapis est homo] (quidam lapis est animal) := by
  simp only [Model.TrueOf] at perSe
  scholastice

-- 3. Invalidity: give a model with true premises and a false conclusion.
--    See `non_sequitur` and the examples in Thomistica/Exempla.lean.
```

`scholastice` unfolds the truth conditions and calls `grind`. If it fails, the argument is not
thereby shown invalid; invalidity needs a countermodel.

`scholastice` unfolds the truth conditions and hands the result to `grind`. It applies the
modes (*necesse*, *possibile*, the conditional) at the present index and at any index another
mode supplies, and it unfolds copulatives, disjunctives and disjunct terms written on a
concrete list (`.coniunctio [φ, ψ]`, `.disiunctus [hic, ille]`). When it fails, the form is
either invalid or beyond the automation; a countermodel settles which.

## What is proved

| File | Contents |
|---|---|
| `Significatio` | Klima's principles (2)–(5); scheme (EP): "an S is P iff an S's P-ness is"; synonymy; "God is deity" and "no man is a humanity" (SP n. 48) |
| `Quadratum` | square of opposition; equipollence; simple and *per accidens* conversion; contraposition and obversion with their *constantia* conditions and countermodels; empty terms |
| `Syllogismus` | all 24 moods; expository syllogisms; two invalid forms |
| `Ens` | senses of being; privations; substantial and accidental predication; (EP*); unity of form, real distinction, simplicity, subsistent form |
| `SecundumQuid` | diminishing and non-diminishing determinations; the fallacy *secundum quid et simpliciter* |
| `Ampliatio` | tensed and modal ampliation; composite and divided sense; existence versus quantification (NAA IV) |
| `Suppositio` | material, simple, personal; determinate, distributive, merely confused, by descent; second intentions |
| `Parsons` | Parsons's test sentences on empty terms; qualified monotonicity |
| `Appellatio` | appellation as predication of the form signified; *magnus logicus*; *cognosco venientem*; *Papam vidi, vidi Papam*; the rule that a varied appellation spoils the consequence |
| `Exponibilia` | exclusives, exceptives and reduplicatives with their three rules of arguing; conversion of the exclusive; the excluded extreme; reduplication of a cause and of a condition; *incipit* |
| `Consequentia` | division of consequence; the principle *ex vero non sequitur falsum* and its three rules; *a primo ad ultimum*; reduction *per impossibile* (Baroco from Barbara); arguing from conditionals, copulatives and disjunctives; ampliation and restriction |
| `Modalia` | the four modes and four vowels; *amabimus, edentuli, illiace, purpurea* with their equipollence and opposition; the schemata for divided modals with a common term; reduction to the *de inesse* |
| `Inductio` | copulatives, disjunctives and disjunct terms of any length; enumerations of singulars; copulative, disjunctive and alternated ascent and descent; induction, and when it is formal; the order of resolution; the defects proper to induction |
| `Relativa` | the relative of identity as a restricted term (*S qui est R*); its resolution by a copulative, and why not under a distribution; restriction; relatives of diversity and of accident; reciprocals (*se*) and imaged supposition, with past, future and modal forms of the verb; the derivative reciprocal (*mater diligit filium suum*) |
| `Polyadica` | Klima's polyadic logic with identity (MPL, GTL and AMPL of *Nova Ars Artium*): many-place predicates, individual parameters, identity, the existence predicate, restricted variables `(∃x.A)(B)` with the zero-entity as the value of an empty term, the descriptor and the ampliator. The term language is embedded in it (`Frm.exPrp`, `exPrp_verum`). Identity is reflexive for names, symmetric and transitive, and false of the zero-entity; the identity theory of predication (`Hs` as `(∃x.Hx)(s = x.)`, and the categoricals with a quantified predicate); oblique terms and the relational syllogism (*caput equi*), with and without the *constantia*; the reciprocal; the divided and composite senses as scope of the ampliator; countermodels for the confused-to-determinate inference and for identity from sameness of kind. Tactic `polyadice`. |
| `Reductio` | every imperfect mood derived from *Barbara, Celarent, Darii, Ferio* by conversion, interchange of premises, a further conclusion, or reduction *per impossibile*, with no appeal to the semantics; all fifteen reductions *per impossibile* of the verse *Febiferaxis* |
| `Expositorius` | the expository syllogism in each figure, good wherever the middle is singular, and Poinsot's three cautions: a middle not perfectly singular, a middle standing for different individuals, a negative minor |
| `Inventio` | how to discover the middle: consequent, antecedent and extraneous terms, the rule for each kind of conclusion in the mood Poinsot names, and how far a true conclusion guarantees such a middle |
| `Fallaciae` | the thirteen fallacies, each reduced to its defect of consequence: equivocation, amphibology, composition and division; accident, *secundum quid*, ignoring the issue, begging the question, the consequent, false cause, several questions as one |
| `Exempla` | worked examples: *Socrates est species*, Homer's blindness, coextensive but not synonymous, exponibles in use |

## Limits

- On the web page, abstract terms and the senses of being are available; a term can be assumed essential or simple; the unity of substantial form and the real distinction of essence and existence are in `Ens` only.

- The polyadic language of `Polyadica` has predicates of one, two and three places; Klima's has any number, and more follow the same pattern. Free restricted variables and Klima's indexical terms (*this man*) are not included: truth is defined for sentences. Consequence there is not decidable in general, and the tactic `polyadice` finds most proofs but not all.

- Only *omnis* and *quidam*; no "most", no numerical determiners (NAA III).
- Predicates are one-place: no relational terms, oblique cases, or donkey anaphora.
- The mental language of NAA V (phantasms, subjective representational frames, belief
  contexts) is not formalized. Concepts appear only as what a term in simple supposition
  stands for.
- Of the fallacies, three are not defects of form and are only partly captured: accent and
  form of diction (as far as they turn on sound or grammar), begging the question (which is
  formally valid; `PetitioPrincipii` only names it), and false cause (the formal case given is
  Aristotle's, in a reduction to the impossible, not Poinsot's example of death and life).
- Modes quantify over all indices of the model, so *contingens* is the same as *possibile*, as
  Poinsot takes it in II.21; contingency as "possible and not necessary" must be written out.
  Divided-modal negatives are read as contradictories of affirmatives (true of an empty
  subject). A composite modal with a common term is not equivalent to its divided form here
  (`composita_non_infert_divisam`), where Poinsot treats them as equipollent.
- In `Inductio`, *collected* ascent and descent (*isti sunt duodecim*) is omitted, as are the
  rules for relatives and for oblique cases.
- Reciprocal relatives need a verb with two terms. The term language is still one-place, so
  in `Relativa` the verb is a relation supplied alongside the model and those truth conditions
  are stated as Lean propositions, outside `Prp` and outside `scholastice`. The derivative
  reciprocal (*suum*) takes a second such relation for what belongs to whom.
- The causal exponent of a reduplicative, `quia R P`, says only that P goes with R in every
  case. That being R is the *reason* for being P is not expressed, so the model cannot tell a
  cause from a necessary concomitant.
- Exclusion by plurality (*praedicamenta sunt tantum decem*) needs numerical terms and is not
  covered. Only affirmative exclusives and exceptives are defined; their contradictories are
  given, other negative forms are not.
- Appellation is modelled for a simple substantive (`appellans d a` needs an atom `a`).
  *Incipit* has only the exposition Poinsot mentions in passing; *desinit* is omitted.
- `non-P` follows NAA IV clause (fs5): it is true only of existing things that are not P.
- `Privatio` requires a real subject apt for the opposite form. The further condition of SP
  n. 72, that a mind form the concept, is not modelled.

## Licence

Copyright 2026 Timothy Kearns. Released under the [Apache License 2.0](LICENSE).

The comments quote briefly from the sources listed above, chiefly F. C. Wade's translation of
John of St. Thomas and the writings of Gyula Klima, for the purpose of showing what each
definition and theorem formalizes. Those quotations remain the property of their authors and
publishers and are not covered by the licence.
