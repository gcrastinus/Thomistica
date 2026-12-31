# The argument checker for the browser

A checker for people who do not use Lean: it decides consequences between categorical,
tensed, modal and exponible propositions in plain JavaScript, with no server.

| File | What it is |
|---|---|
| `checker.js` | The decision procedure. `TC.check(premises, conclusion)` returns `valid`, `invalid` with a countermodel, or `unknown`. |
| `parser.js` | Reads an argument written in regimented English or Latin into the rows of the form. It recognises fixed sentence shapes only, and returns a note for every choice it made. |
| `prompt.js` | Builds the request a reader gives to an AI assistant of their own choosing, asking it to resolve a prose argument into sentences the parser reads. The page itself calls no model and sends nothing anywhere. |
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

## Singular terms

A term may be marked singular: true of at most one thing, at whatever time (`Model.Singularis`
in the library). A singular proposition, *Socrates est homo* or *Socrates non est lapis*, is a
particular affirmative or negative whose subject is such a term, so with an empty subject the
affirmative is false and the negative true. The checker then decides the consequence over the
models in which the marked terms are singular, and the Lean statement it prints carries that as
a hypothesis. `crosscheck.js` declares singular terms in every third random argument.
