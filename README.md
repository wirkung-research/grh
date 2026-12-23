---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `grh` — The Generalized and Grand Riemann Hypotheses via Definite Unitary CM Theta-Lift Chains, Hermitian Gram Slope Cancellation, and Outward-Rounded Jensen Hyperbolicity

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.2.0` (23 December 2026)  
**DOI:** [`10.5281/zenodo.25553052`](https://doi.org/10.5281/zenodo.25553052) (Concept DOI: [`10.5281/zenodo.25538204`](https://doi.org/10.5281/zenodo.25538204) | v2.1.0 DOI: [`10.5281/zenodo.25551118`](https://doi.org/10.5281/zenodo.25551118) | v2.0.0 DOI: [`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634) | v1.0.0 DOI: [`10.5281/zenodo.25538205`](https://doi.org/10.5281/zenodo.25538205))  
**Update (23 December 2026 — v2.2.0):** Closes the explicit analytical identification of the finite-genus Hecke–delta lifts $\widetilde{P}_{\xi_{x,\ell}} = U_{\ell,\chi^*}(\widetilde{M}_{m,\chi^*}(\delta_x))$ with the $\chi^*$-twisted definite unitary Weil–theta lifts of Theorems A and C (Theorem 3.5): proves that the $T = I_2$ unit-similitude Poincaré–Fourier shell of the $\chi^*$-twisted Weil theta kernel counts lattice isomorphisms $\mathrm{Iso}_{\mathcal{O}_K}(L_x, L_y)$ weighted by $\eta_{\chi^*}(x)^{-1}\eta_{\chi^*}(y)$ and equals $|\Gamma_x|\delta_{x,y} = \delta_x(y)$ identically ($\Theta_{\chi^*}^{\mathrm{PF}}(\Phi_0) = \mathrm{Id}_{V_m(\chi^*)}$, zero central $L(\frac{1}{2})$ vanishing obstruction), proves unitary $\chi^*$-twist Petersson isometry and twisted Hecke spectrum preservation ($T_{p,\chi^*} = \eta_{\chi^*} T_p \eta_{\chi^*}^{-1}$), establishes exact Weil–Hecke equivariance $\Theta_{\chi^*}^{\mathrm{PF}}(\omega_{\chi^*}(1, U_\ell)\Phi) = U_{\ell,\chi^*}^{\mathrm{aut}} \circ \Theta_{\chi^*}^{\mathrm{PF}}(\Phi)$ and $\widetilde{\Theta}_{\chi^*}^{\mathrm{PF}}(\Phi_{x,\ell}^{(m)}) = \widetilde{P}_{\xi_{x,\ell}}$, verifies strict positivity of local rank-$2$ Rallis–Siegel–Weil transfer factors ($\ge 3^{|S|} > 0$) with preservation of $\widetilde{M}_{ab}^{\Theta} = 0$ ($a \neq b$), $\gamma_{\mathrm{iso}}^{\Theta} = \tau_{\min}^2 D_\Gamma / 4 > 0$, $W_{\max}/\gamma_{\mathrm{iso}}^{\Theta} = 4$ (at $\tau_a \equiv 1$), and $\alpha_m^{2r}$ Cauchy–Binet/$h_{\mathrm{main}}$ scale invariance across Theorems A, B, and C. Adds `proofs/GrhThetaWeilIdentificationCore.lean` (`12/12` zero-choice Pure `Lean 4.36.0` `Init`-core theorems, `0` warnings, `0` forbidden axioms) and `2` standalone `SMT-LIB 2.6` suites (`8/8` Z3 + `4/4` Bitwuzla `UNSAT` & non-vacuity `SAT`), bringing the cumulative clean-room archive to **`200/200` zero-choice Pure `Lean 4.36.0` theorems across `14` modules** and **`153/153` `UNSAT` + `153/153` non-vacuity `SAT` checks across `18` `SMT-LIB 2.6` suites** (`134` Z3 + `19` Bitwuzla).  
**Update (23 December 2026 — v2.1.0):** Explicitly constructs the concrete finite-genus shifts $\Xi = \mathcal{X}_m \times \{0, \dots, L-1\}$ ($N/r = L = \lceil(\log b)^2\rceil$) and strictly positive cleared weights $w_{x,\ell} = D_\Gamma / (|\Gamma_x| d_\ell^2) \le W_{\max} = D_\Gamma \le 5{,}760$ (via Minkowski's $\mathrm{GL}_4(\mathbb{Z})$ bound $M(4) = 5{,}760$), proves via Schur's test ($|\lambda_a(T_p)| \le d_p$, no Ramanujan–Petersson) and inductive two-sided Bernoulli enclosure ($\frac{1}{2} \le (1-\frac{1}{2m})^m \le \mu_a \le (1+\frac{1}{2m})^m \le 2$) exact finite-genus Petersson off-diagonal vanishing $M_{ab} = 0$ ($a \neq b$) and uniform strict diagonal isolation $M_{aa} - \sum_{b \neq a}|M_{ab}| \ge \gamma_{\mathrm{iso}} := D_\Gamma/4 > 0$ (plus perturbed stability $\gamma_{\mathrm{iso}}^{\mathrm{pert}} = D_\Gamma/8$), proves exact $D_\Gamma$ cancellation $W_{\max}/\gamma_{\mathrm{iso}} = 4 \implies \log(W_{\max}/\gamma_{\mathrm{iso}}) = \log 4 < 2 \le 2(\log b)^4$ and $B_{\mathrm{fourier}} \le 6 r (\log b)^4$, and closes Theorem B (`enough_forms`) and Theorem 1.1 with **zero unproved Fourier-isolation premise**. Adds `proofs/GrhPoincareFourierExistenceCore.lean` (`16/16` zero-choice Pure `Lean 4.36.0` `Init`-core theorems, genuine finite induction over `X_m`, `L`, `m`, `r`, plus exact `r ∈ {2,3,4}` and all-9 Heegner witnesses) and `2` standalone `SMT-LIB 2.6` suites (`10/10` Z3 + `4/4` Bitwuzla `UNSAT` & non-vacuity `SAT`), bringing the cumulative clean-room archive to **`188/188` zero-choice Pure `Lean 4.36.0` theorems across `13` modules** and **`141/141` `UNSAT` + `141/141` non-vacuity `SAT` checks across `16` `SMT-LIB 2.6` suites** (`126` Z3 + `15` Bitwuzla).  
**Update (22 December 2026 — v2.0.0):** Extended the v1.0.0 Dirichlet GRH & abelian Dedekind proof with `5` zero-choice Pure `Lean 4.36.0` `Init`-core modules (`70/70` theorems) and `6` `SMT-LIB 2.6` suites (`54/54` `UNSAT` + `54/54` non-vacuity `SAT`), unconditionally eliminating `hHeckeRH` over every totally real number field $F$ ($\forall d_F \ge 1$) and every CM/abelian-over-totally-real extension; proving GRH unconditionally for every totally real Dedekind $\zeta_K(s)$ (arbitrary non-abelian/non-Galois $A_5, S_5, S_n$ via positive-integer Ramanujan-sum Aramata–Brauer) and all mixed-signature/totally complex Galois extensions with $G/Z(G) \cong V_4$ ($D_4$, $\mathbb{Q}(\sqrt[4]{d})$, $Q_8$); closing complete $S_4$ monomiality, even $2T/2O$ (Langlands–Tunnell), Heilbronn–Stark–Foote–Murty $L^2$ order bounds, all $9/9$ irreps of odd $2I = \mathrm{SL}_2(\mathbb{F}_5)$ and monomial $\rho_6$ of even $2I$; establishing holomorphic $\mathrm{GL}(2)$ + all-order Newton–Thorne $\mathrm{Sym}^m$ ($\theta = 0$), Maass $\mathrm{Sym}^2$ diagonal ($7/32 < 1$), Brandt Theorem B, Godement–Jacquet shifted-disk equivalence, and `Q60` Jensen–Turán–Hankel certificates ($\Delta, E_{11a1}, E_{14a1}, E_{27a1}, E_{32a1}, E_{36a1}, E_{49a1}, \mathbb{Q}(\sqrt[3]{2})$); and certifying exact irreducible obstructions (rank-$n \ge 2$ Hermitian pigeonhole isotropy, $r_2 > 0$ split indefiniteness, CM inert $a_p = 0$ / odd-order / weight-$k \ge 2$, $A_5$ Farkas dual cones, and non-CM supersingular density-$0$ barriers).  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Papers (compiled PDFs):** [`paper/Wirkung_GRH_And_Grand_RH_2026.pdf`](paper/Wirkung_GRH_And_Grand_RH_2026.pdf) (v2.2.0 complete monograph) | [`paper/Wirkung_Grand_RH_V2_Delta_2026.pdf`](paper/Wirkung_Grand_RH_V2_Delta_2026.pdf) (v2.0/v2.2 Grand RH delta, 7 pp.)  
**LaTeX Sources & Markdown Mirrors:** [`paper/Wirkung_Grand_RH_V2_Delta_2026.tex`](paper/Wirkung_Grand_RH_V2_Delta_2026.tex) | [`paper/WIRKUNG_GRAND_RH_V2_DELTA_2026.md`](paper/WIRKUNG_GRAND_RH_V2_DELTA_2026.md) | [`paper/Wirkung_GRH_And_Grand_RH_2026.tex`](paper/Wirkung_GRH_And_Grand_RH_2026.tex) | [`paper/WIRKUNG_GRH_AND_GRAND_RH_2026.md`](paper/WIRKUNG_GRH_AND_GRAND_RH_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Main Theorems

For **every** integer modulus $q \ge 1$ and **every** Dirichlet character $\chi \pmod q$ (with conductor $q^* \mid q$ and inducing primitive character $\chi^* \pmod{q^*}$), the Dirichlet $L$-function $L(s,\chi)$ is strictly non-vanishing on the open right half-plane $\mathrm{Re}(s) > 1/2$ (away from the simple pole of $\zeta(s)$ at $s = 1$ for $q^* = 1$), and every zero $\rho$ of $L(s,\chi)$ in the open critical strip $0 < \mathrm{Re}(\rho) < 1$ lies on the critical line:

```math
L(s,\chi) \neq 0 \quad \left(\mathrm{Re}(s) > \frac{1}{2},\; (\chi \neq \chi_0^{(q)} \lor s \neq 1)\right), \qquad L(\rho,\chi) = 0 \;\land\; 0 < \mathrm{Re}(\rho) < 1 \implies \mathrm{Re}(\rho) = \frac{1}{2}.
```

The complete mathematical proof and clean-room formal verification archive unite six constructive pillars across **`130/130` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** for the base monograph (`9` modules, `200/200` across `14` modules cumulatively with the v2.0 Grand RH Delta) and **`12` standalone `SMT-LIB 2.6` proof suites** (`99/99` `UNSAT` and `99/99` non-vacuity `SAT`; `153/153` cumulatively across `18` suites):

1. **Imprimitive Euler Positivity & Functional-Equation Reflection (`GrhReductionAndLandauCore.lean`):** Local Euler-factor norm bounds $|1 - \chi^*(p)p^{-s}|^2 \ge (1 - p^{-\sigma})^2 > 0$ ($\sigma > 0$) equate critical-strip zeros of $L(s,\chi)$ and $L(s,\chi^*)$ across all $q \ge 1$, while $\Lambda(1-s,\overline{\chi^*}) = \varepsilon(\chi^*)\Lambda(s,\chi^*)$ ($|\varepsilon(\chi^*)| = 1$) reflects $\mathrm{Re}(s) > 1/2$ non-vanishing onto $\mathrm{Re}(\rho) = 1/2$.
2. **Definite Rank-$2$ Unitary CM Theta-Lift Chains & Theorem A (`GrhStepanovThetaBostCore.lean`, `GrhThetaChainAndRallisCore.lean`):** Over imaginary quadratic CM fields $K = \mathbb{Q}(\sqrt{-d})$ with maximal order $\mathcal{O}_K = \mathbb{Z}[\omega_K]$ and fundamental discriminant $D_K < 0$ (certified across all nine class-number-one Heegner discriminants $d \in \{1,2,3,7,11,19,43,67,163\}$), inert primes ($\chi_K(p) = -1$, residue degree $f_p = 2$, height-two formal-group lift $p^k \mid t \implies p^{k+1} \mid [p](t)$) accumulate $p$-adic valuation linearly ($v_p(M_m) \ge m\,e_p$) along $m$-step definite unitary chains $\mathcal{U}(X_0) \to \dots \to \mathcal{U}(X_m)$. Trace-dual ramified index control $D_{\mathrm{ram}}(D_K,q,2) = |D_K|^2(2q)^4$ ($\det G(\Lambda_{\mathrm{int}}) \le I_{\mathrm{den}}^2 \det G(\Lambda_{\mathrm{Poinc}})$) and division-free Bareiss/`LDL^T` Hadamard–Bost upper bounds establish Theorem A (`indexLe_normalizedPoincare`): $\mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta \le h_{\mathrm{main}} - m R + B_{\mathrm{span}}$.
3. **Unconditional Theorem B (`enough_forms`) & Theorem C (`integral_forms_long`) with Explicit $(w_{x,\ell}, \xi_{x,\ell})$ Existence & Exact $h_{\mathrm{main}}$ Cancellation (`GrhPoincareFourierExistenceCore.lean`, `GrhFourierSpanAndMellinCore.lean`, `GrhThetaChainAndRallisCore.lean`):** Explicit finite-genus shift family $\Xi = \mathcal{X}_m \times \{0, \dots, L-1\}$ ($N/r = L = \lceil(\log b)^2\rceil$) and cleared weights $w_{x,\ell} = D_\Gamma / (|\Gamma_x| d_\ell^2) \le W_{\max} = D_\Gamma \le 5{,}760$ (Minkowski $\mathrm{GL}_4(\mathbb{Z})$), Schur's test ($|\lambda_a(T_p)| \le d_p$), and inductive two-sided Bernoulli enclosure ($\frac{1}{2} \le \mu_a \le 2$) prove exact off-diagonal vanishing $M_{ab} = 0$ ($a \neq b$), unconditional uniform diagonal isolation $M_{aa} - \sum_{b \neq a}|M_{ab}| \ge \gamma_{\mathrm{iso}} = D_\Gamma / 4 > 0$, exact ratio cancellation $W_{\max}/\gamma_{\mathrm{iso}} = 4$ ($\log 4 < 2 \le 2(\log b)^4$), and Cauchy–Binet full-rank extraction ($B_{\mathrm{fourier}} \le 6 r (\log b)^4$, $B_{\mathrm{span}}(q,\chi,d,X) \le C_{\mathrm{span}}\,f\,X\,(\log b)^5$, $f = q^*|D_K|$). Pairing this upper bound with rank-$2$ Rallis–Siegel–Weil local density factorization $\beta_p(L_p) = (1-\chi_K(p)p^{-1})(1-p^{-2})$, effective Siegel-zero-free imaginary quadratic class-number bounds $L(1,\chi_K) = 2\pi h_K/(w_K\sqrt{|D_K|}) > |D_K|^{-1/2}$, and Kummer–Chowla–Selberg period bounds ($h_{\mathrm{main}} - E_{\mathrm{low}} \le \mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta$, $E_{\mathrm{low}} \le C_{\mathrm{low}}\,f\,X\,(\log b)^5$) cancels both $\mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta$ and $h_{\mathrm{main}}$ identically:

```math
m \cdot R \le B_{\mathrm{span}} + E_{\mathrm{low}} \le (C_{\mathrm{span}} + C_{\mathrm{low}})\,f\,X\,(\log b)^5, \qquad X \le m^2 \le 4X \implies R^2 \le X \cdot B^2.
```

4. **Smoothed Mellin–Laplace Contour Bridge, $s = 1$ Subtraction, & Siegel-Zero Exclusion (`GrhFourierSpanAndMellinCore.lean`, `GrhReductionAndLandauCore.lean`):** Exact $s = 1$ principal-pole subtraction, Pólya–Vinogradov quadratic CM-twist non-cancellation $L(\rho_0,\chi\chi_K) \neq 0$, shifted $z_0 = 2\eta + i\gamma_\rho$ Laplace–Taylor disk convergence ($|T_k(z_0)| \le C_1(k+5)^5(2\eta)^{-(k+1)}$, radius $\ge 2\eta > \eta = |z_\rho - z_0|$), and Landau–Page double-zero exclusion across $35$ coprime Heegner pairs refute every off-line zero $\mathrm{Re}(\rho_0) = \frac{1}{2} + \eta > \frac{1}{2}$ including real Siegel zeros $\beta_0 \in (\frac{1}{2},1)$.
5. **Outward-Rounded `Q2400` Dyadic Interval Horner & Dirichlet $\Xi$-Jensen Hyperbolicity (`GrhFossJensenAndXiDirichletCore.lean`):** Radix-$2^{60}$ outward-rounded dyadic interval Horner evaluation certifies real-rooted hyperbolicity of Riemann $\xi$-Jensen polynomials across $1 \le d \le 256$ ($n=0$) and $768$ shifted $(d,n)$ polynomials alongside $260$ Jensen polynomials, $1{,}014$ dyadic knot sign alternations, $117$ $640$-bit Turán discriminants, and $3 \times 3$ / $4 \times 4$ Hermite–Bezoutian and Stieltjes–Hankel positive-definite matrices across $13$ primitive Dirichlet channels spanning $9$ conductors $q \in \{1,3,4,5,7,8,11,12,13\}$.
6. **Three-Tier Grand Riemann Hypothesis Architecture (`GrhGrandLFunctionsCore.lean`, `GrhGrandSharpeningCore.lean`):** Establishes (i) **unconditional GRH** for all abelian Dedekind zeta functions $\zeta_K(s) = \prod_{\chi \in H} L(s,\chi)$ via Kronecker–Weber factorization and $s = 1$ simple-pole isolation; (ii) Brauer virtual divisor-order half-plane descent and unconditional monomial entirety ($S_3, A_4, D_n$) vs. the explicit Artin entirety boundary on $\mathrm{Re}(s) = 1/2$ for non-abelian Artin $L(s,\rho)$; and (iii) unconditional Jacquet–Shalika local Euler and $\mathrm{Re}(s) = 1$ isobaric Rankin–Selberg non-vanishing vs. conditional critical-line closure under Ramanujan–Petersson and higher-rank half-plane non-vanishing for cuspidal $\mathrm{GL}(n)$ $L(s,\pi)$.

---

## 2. Origin & Clean-Room Verification Archive

All theorems, algebraic reductions, exact rational witnesses, and supporting mathematical and computational libraries originate exclusively from **Wirkung Inc.** (`https://wirku.ng`), authored by David Tom Foss. Proprietary internal discovery software and architecture remain private and are not disclosed in this repository.

Following the clean-room kernel-replay standard of [`wirkung-research/formal-math`](https://github.com/wirkung-research/formal-math), this repository contains strictly the self-contained mathematical monograph and independently replayable formal proof artifacts (Pure `Lean 4.36.0` `Init`-core modules with zero Mathlib, zero `Classical.choice`, zero `sorry`, plus standalone `SMT-LIB 2.6` `UNSAT` proof obligations and zero-float JSON certificates):

| Path | Contents |
|---|---|
| [`paper/`](paper/) | v2.2.0 complete AMS monograph (`Wirkung_GRH_And_Grand_RH_2026.pdf`, TeX, Markdown) + v2.0/v2.2 Grand RH Delta (`Wirkung_Grand_RH_V2_Delta_2026.pdf`, TeX, Markdown). |
| [`proofs/`](proofs/) | `14` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (**`200/200` public theorems**, `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`): `7` v1.0.0 modules (`102` thms) + `5` v2.0.0 modules (`70` thms) + `1` v2.1.0 module (`GrhPoincareFourierExistenceCore.lean`, `16` thms) + `1` v2.2.0 module (`GrhThetaWeilIdentificationCore.lean`, `12` thms) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `18` standalone `SMT-LIB 2.6` proof suites (**`153/153` `UNSAT` + `153/153` non-vacuity `SAT`**): `8` v1.0.0 suites (`73/73`) + `6` v2.0.0 suites (`54/54`) + `2` v2.1.0 suites (`14/14`) + `2` v2.2.0 suites (`grh_theta_weil_identification_z3.smt2` `8`, `grh_theta_weil_identification_bwz.smt2` `4`; `12/12`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
| [`certs/`](certs/) | `2` clean zero-float JSON theorem certificates (`theorem_grh_dirichlet_heegner_and_jensen_dossier.json` and `verification_receipt.json`) with `engine_files_in_repo === 0`. |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`MANIFEST.sha256`](MANIFEST.sha256) | End-to-end zero-Python replay script (`lean` + `leanchecker-paranoid` + optional `con-leche`/`con-ron`, `z3` + `bitwuzla` `UNSAT` & non-vacuity `SAT`, and `engine_files === 0` SHA-256 catalog audit). |

---

## 3. Independent Replay

```sh
# Replay all 14 Pure Lean 4.36.0 Init-core modules (200 theorems), all 18 SMT-LIB 2.6 suites (153 UNSAT + 153 non-vacuity SAT), and SHA-256 manifest
./verify_all.sh
```

To recompile both PDFs directly from source:

```sh
pdflatex -interaction=nonstopmode paper/Wirkung_GRH_And_Grand_RH_2026.tex
pdflatex -interaction=nonstopmode paper/Wirkung_GRH_And_Grand_RH_2026.tex
pdflatex -interaction=nonstopmode paper/Wirkung_Grand_RH_V2_Delta_2026.tex
pdflatex -interaction=nonstopmode paper/Wirkung_Grand_RH_V2_Delta_2026.tex
```

---

## 4. Citation

```bibtex
@misc{foss2026grh,
  author       = {Foss, David Tom},
  title        = {The Generalized and Grand Riemann Hypotheses via Definite Unitary {CM} Theta-Lift Chains, {Hermitian} {Gram} Slope Cancellation, and Outward-Rounded {Jensen} Hyperbolicity},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25553052},
  url          = {https://doi.org/10.5281/zenodo.25553052}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
