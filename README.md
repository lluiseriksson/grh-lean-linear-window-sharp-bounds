# Linear-Window Collapse, Exact Phase Transitions, and Scale-Exponent Sharpening for the Formalized Generalized Riemann Hypothesis (`lsernau/grh-lean`)

**Author:** Lluis Eriksson  
**Target Formalization:** Luke Sernau et al., `lsernau/grh-lean` (compact Lean 4.35.0 proof of GRH)  
**Licenses:** Manuscript & figures under `CC-BY-4.0`; Lean 4 formalization, Python verifier, tests, and SHA-256 certificates under `MIT`.

## Main Breakthroughs

1. **Theorem A (Quadratic-to-Linear Window Collapse):** Under the exact `IsPolar` hypotheses of `New/Endgame/OneSidedCriterion.lean` (lines 73–99), decoupling the left barrier $\rho > \sigma$ from the analyticity radius $R > \sigma$, tightening the envelope to $e^{(\alpha+\eta)t}$, optimizing $\beta \in (0, \sigma-1)$, and scaling $k = \lceil \kappa t \rceil$ linearly collapses `grh-lean`'s quadratic window $[t, t^2]$ to an explicit linear window $[t, \lambda t]$ (turning the second scale $x_1$ in `Main.lean` from super-polynomial $\exp(10^{12}(\log x)^2)$ to strictly polynomial $x^{\lambda \cdot 10^6}$).
2. **Theorem B (Exact Variational Saddle Laws & Sharp Phase Transition):** Proves closed-form optima $\rho^* = \kappa_{\mathrm{left}}^*$ (equaling the elementary constant $\rho^* = 3e$ at `grh-lean`'s $\sigma = 3, \alpha = \gamma = 1$) and $\lambda^* = \kappa / \beta^*$. For analytic strip $\mathrm{Re}\,s > 1 - \delta_0$, letting $\sigma \to \infty$ achieves every $\lambda > \max(1, (\alpha+\gamma)/\delta_0)$, matching the polar counterexample $E \equiv 0$, $E'(v) = -e^{-\delta_0 v}$ identically for all $\lambda < (\alpha+\gamma)/\delta_0$ (e.g., $\lambda_{\mathrm{crit}} = 4$ for the GRH half-plane $\delta_0 = 1/2$).
3. **Theorem C (Scale-Exponent Sharpening of `New/Main.lean`):** Sharpens `star_inequality` from $(\log b)^2\mathcal{B}$ to $25(\log b)\mathcal{B}$ (exact leading constant $24$), tightens `eventually_primeError_le_rpow` from $x^{8\varepsilon - 1/2}$ to $x^{(5+\delta)\varepsilon - 1/2}$ ($\forall \delta > 0$), and proves via exact integer LP characterization $D^*(M, c_{\mathrm{rem}}) = \max(\lfloor M/2 \rfloor + 1, c_{\mathrm{rem}} + 1)$ that the divisor `51` in `New.grh` is strictly bottlenecked by `100 * log logB <= logX`.

## Reproducibility

```bash
cd lean && lake build
python verification/verify_paper100.py
pytest -q tests/test_verify_paper100.py
python scripts/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
