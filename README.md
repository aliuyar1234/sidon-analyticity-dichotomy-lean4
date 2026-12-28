# The Sidon–analyticity dichotomy on the integers

[Read the paper](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Theorem statements](Audit.lean) · [Verification record](VERIFICATION.md)

For a set $E$ of integers, let $A_E$ consist of Fourier transforms of integrable functions on the circle, restricted to $E$. There are exactly two possibilities.

1. Every sequence on $E$ that tends to zero belongs to $A_E$.
2. Every function that preserves $A_E$ under composition with sufficiently small real inputs is real analytic near zero.

The first alternative is the classical Fourier Sidon inequality. Absolute value preserves the sequences in the first case and fails to be analytic at zero, so the alternatives exclude one another.

This is the operating-function question in [Green's Problem 96](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=45) and the circle case of Bourgain's 1986 ICM conjecture. The proof uses a lower bound for the growth of exponential multipliers. Sections 4–8 of the paper derive that bound by combining entropy estimates, selection on the discrete cube and a construction of translates.

## Two restriction algebras

For $A_E$, testing operators on real inputs valued in $[-1,1]$ forces analyticity **at zero** in the second case. For $B_E$, the restrictions of Fourier transforms of finite complex measures, the interpolation alternative is $B_E=\ell^\infty(E)$. Otherwise such operators are analytic **throughout** $[-1,1]$, including one-sided power series at both endpoints. The assertions are equivalent even though the algebras differ for infinite $E$.

## Check the proof

Use Lean 4.37.0 through Elan, Git, Bash, Python 3 and the pinned Lake dependencies. Run from the repository root.

```sh
shasum -a 256 -c SHA256SUMS
./verify.sh
./verification/compare-statement.sh
```

The [verification record](VERIFICATION.md) gives the comparison script's separate digest, the additional strict checks and the results of both recorded runs. To typeset the paper, run `tectonic PAPER.tex`.

## Read the source

- [Audit.lean](Audit.lean) states all seven theorems with their definitions expanded. [CheckTypes.lean](CheckTypes.lean) checks their types and axiom dependencies.
- [Dichotomy](Dichotomy/) contains 59 modules. Start with [the growth argument](Dichotomy/Dichotomy.lean), [the local theorem](Dichotomy/Exact.lean) or [the equivalences](Dichotomy/Equivalence.lean).
- [Sidon](Sidon/) contains 40 modules from Mark Lewko's formalization. [Third-party notices](THIRD_PARTY.md) document the adaptations and the Formal Conjectures comparison.

Original material is available under the [MIT license](LICENSE). The imported material retains [Apache-2.0](Sidon/LICENSE).

## Citation

Ali Uyar, *The Sidon–analyticity dichotomy on the integers*. Independent Researcher, Austria · [ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · [Project page](https://aliuyar.dev/math/sidon-analyticity-dichotomy/) · December 28, 2026.

- Repository: [github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4](https://github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4)
- DOI: [10.5281/zenodo.25705883](https://doi.org/10.5281/zenodo.25705883)
