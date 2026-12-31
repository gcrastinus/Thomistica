# The argument checker for the browser

A checker for people who do not use Lean: it decides consequences between categorical,
tensed, modal and exponible propositions in plain JavaScript, with no server.

| File | What it is |
|---|---|
| `checker.js` | The decision procedure. `TC.check(premises, conclusion)` returns `valid`, `invalid` with a countermodel, or `unknown`. |
| `parser.js` | Reads an argument written in regimented English or Latin into the rows of the form. It recognises fixed sentence shapes only, and returns a note for every choice it made. |
| `prompt.js` | Builds the request a reader gives to an AI assistant of their own choosing, asking it to resolve a prose argument into sentences the parser reads. The page itself calls no model and sends nothing anywhere. |
| `polyadic.js` | Reads sentences with verbs, names, relative clauses, relational nouns, identity and the definite article into the polyadic formulae of `Polyadica.lean`, and prints them in Klima's notation and as Lean. |
| `test-polyadic.js`, `test-reader.js` | Tests for the polyadic part of the checker and for the relational reader. |
| `crosscheck-polyadic.js` | Compares the polyadic part of the checker with the Lean tactic `polyadice` on random arguments. |
| `test-parser.js` | Tests for the parser. |
| `test.js` | Tests: the 24 valid moods out of 256, and 39 modal, tensed and exponible cases taken from the library. |
| `crosscheck.js` | Compares the checker with Lean on random arguments. |
| `index.html`, `app.js` | The form as a standalone page: plain HTML and JavaScript, no build step. Serve this folder as static files. |
| `form.dc.html` | An earlier draft of the form as a Claude design-canvas component, kept for reference. |

## How it decides

It is a tableau for the semantics of `Thomistica/Basic.lean`: it tries to build a case in which
the premises are true and the conclusion false, introducing things and times as the
propositions demand them.

- If every attempt ends in contradiction, the consequence is **valid**. This is a proof, since
  a fresh witness is the most general one.
- If an attempt completes, it is a countermodel, which is then checked by direct evaluation
  (a separate piece of code that follows `Model.TrueOf` and `Model.Verum` clause by clause),
  and the consequence is **invalid**.
- If the limits are reached (five things, four times, a step budget), the answer is
  **unknown**. The checker never guesses.

The checker is not itself verified by Lean. The cross-check is the evidence that the two agree.

## Viewing the form locally

```bash
python3 -m http.server 8790 --directory web
```

Then open http://localhost:8790.

## Deploying

The form is live at https://ars-syllogistica.studiuminstitute.org, a static site on
Cloudflare (the address is set in `wrangler.jsonc`). To publish a change, from `web/`:

```bash
npx wrangler deploy
```

`.assetsignore` keeps the tests and this README out of the published site.

## Running the tests

```bash
node web/test.js
```

```bash
node web/test-parser.js
```

```bash
node web/crosscheck.js 200 1
```

The second needs the library built (`lake build`); its arguments are the number of random
arguments and the seed. It fails if Lean proves anything the checker calls invalid.

## Covered and not covered

Terms: simple, `non-`, `aliud`, `et`, `vel`, `olim`, `futurum`, `possibile`. Propositions: the
four categoricals, `neg`, `et`, `vel`, `si`, `possibile`, `olim`, `futurum`, and whatever is
defined from these (the exponibles, `necesse`, the divided modals, tensed copulas).

Not covered: abstract terms, the senses of *ens*, simple and material supposition,
appellation, and reciprocal verbs.

## Abstract terms and being

After Klima's "Semantic Principles" and the last essay of *Nova Ars*. A term may be given an
abstract form, *albedo* for *albus*. The abstract term stands for what the concrete term
signifies in things (`Trm.abs`), and *albedo eius quod est Socrates*, "the whiteness of
Socrates", for what it signifies in what the other term stands for (`Trm.absDe`). For such a
term the checker tracks what it signifies in each thing: the term is true of a thing just when
what it signifies there is actual. So *Socrates is white* and *the whiteness of Socrates is*
follow from each other, and *some man is a humanity* does not follow from anything about men:
the semantics leaves open whether a thing is what a term signifies in it.

Being is a predicate in three senses (`Trm.ens`): *ens*, being in the sense of the copula, true
of whatever is in any way, privations and beings of reason included; *ens reale*; and
*subsistens*, being in the primary sense. Each implies the one before, and nothing else is
assumed. A term's being true of a thing does not make the thing a being: it makes what the
term signifies there a being. A countermodel lists what each abstract form is in each thing.

The reader takes *the whiteness of Socrates*, *Socrates's wisdom*, *albedo Sortis*, *exists*,
*is a real being*, *subsists*.

Two assumptions can be ticked on a term, and are passed to the checker as `essential` and
`simple`. Essential (`Model.Essentialis`): the term is substantial to whatever it is ever true
of, so that such a thing, whenever it is a real being, has the term true of it and the form
signified real. Simple (`Model.TerminusSimplex`): in whatever it is ever true of, the term
signifies that very thing, which is its own act of being, so that it is real exactly when it
is at all. A verdict of "valid" then says on which assumptions it rests, and the Lean text
carries them as hypotheses. The real distinction of essence and existence is not something
the page decides or assumes; it remains in the library (`Ens.lean`). The reader does not set
these boxes.

## Singular terms

A term may be marked singular: true of at most one thing, at whatever time (`Model.Singularis`
in the library). A singular proposition, *Socrates est homo* or *Socrates non est lapis*, is a
particular affirmative or negative whose subject is such a term, so with an empty subject the
affirmative is false and the negative true. The checker then decides the consequence over the
models in which the marked terms are singular, and the Lean statement it prints carries that as
a hypothesis. `crosscheck.js` declares singular terms in every third random argument.

## Relational arguments

When the sentences have verbs (*Every man sees some donkey*), names, identity (*Cicero is the
same as Tully*), relative clauses, relational nouns (*head of some horse*) or the definite
article, the page reads them into the polyadic language of `Thomistica/Polyadica.lean`, which
follows Klima's AMPL: restricted variables `(∃x.A)(B)`, with the zero-entity as the value of an
empty term, so that affirmatives keep existential import. The checker decides these with the
same tableau. Names are individual parameters, and every way in which they may name the same
or different things is tried; identity is settled by comparing things.

Consequence with verbs is not decidable in general. The checker stops at six things and a
step limit and then answers "not decided"; a countermodel it reports has always been verified
by direct evaluation. Scope follows the order of the words.

A three-place verb is read with its preposition (*gives … to*, listed as `gives to`; `to` is
assumed otherwise). Tensed and modal copulas (*was, will be, can be, necessarily is*) put the
tense or mode on the predicate term, and with *was* and *will be* the subject is ampliated to
what is or was, or is or will be, such, as in Klima's analysis. With a verb, the auxiliaries
*will, can, must* put the ampliator over the verb and its object.

A past form (*saw*, *loved*, *did not see*, *vidit*, *amavit*) is the verb under the past
ampliator. A passive (*is seen by*, *was given to Plato by Socrates*, *videtur a Sorte*) is the
same verb with its terms exchanged; without an agent, something is understood to be the
agent. Regular English forms and some sixty irregular verbs are known; any other verb can be
listed with its forms, `smites/smote/smitten` or `videt/vidit/videtur`. In a Latin argument
a name is recognised across its cases (*Sortes*, *a Sorte*; *Plato*, *Platonem*), with a note.

## The notation lesson

`notation/index.html` teaches the symbols of Klima's article from nothing (sets,
functions, the logical words, the model, signification, supposition, abstract
terms, the senses of being). `notation/walkthrough.html` then takes every formula
in the article in order, one step at a time. Both are single self-contained pages
with no build step; the main page links to them, and they deploy with the rest of
this folder.
