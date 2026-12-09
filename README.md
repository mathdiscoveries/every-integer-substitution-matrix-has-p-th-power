# Every integer substitution matrix has p-th power I modulo p up to size C(p,2)+2, and one size further iff p | a_2 a_p

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/every-integer-substitution-matrix-has-p-th-power
- **Repository:** https://github.com/mathdiscoveries/every-integer-substitution-matrix-has-p-th-power
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **M. Aschenbrenner**, *"Logarithms of iteration matrices, and proof of a conjecture by Shadrin and Zvonkine"* ([arXiv:1009.5518](https://arxiv.org/abs/1009.5518)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Prior work: identifies the logarithm of iteration matrices (Theorem 4.3), proves the Jabotinsky–Aczél functional equation (Proposition 5.1), gives the Stirling-chain formula for the iterative.
- **J. Byszewski, G. Cornelissen, D. Tijsma**, *"Automata and finite order elements in the Nottingham group"* ([arXiv:2008.04971](https://arxiv.org/abs/2008.04971)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Prior work: studies finite-order elements and break sequences in the ordinary-basis Nottingham group over F_p via Christol's theorem and automata (–1.2, Definition 1.2.1).
- **M. Manetti, G. Ricciardi**, *"Universal Lie formulas for higher antibrackets"* ([doi:10.3842/SIGMA.2016.053](https://doi.org/10.3842/SIGMA.2016.053)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Prior work: introduces Koszul numbers K_n = v_{n+1} as divided-power coefficients of itlog(e^t-1) (Theorem 2.1, Definition 4.1, Remark 4.2, Lemmas 4.4–4.5), linking the same denominator sequence.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
