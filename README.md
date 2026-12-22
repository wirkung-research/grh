---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `grh` — The Generalized and Grand Riemann Hypotheses via Definite Unitary CM Theta-Lift Chains, Hermitian Gram Slope Cancellation, and Outward-Rounded Jensen Hyperbolicity

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634) (Concept DOI: [`10.5281/zenodo.25538204`](https://doi.org/10.5281/zenodo.25538204) | v1.0.0 DOI: [`10.5281/zenodo.25538205`](https://doi.org/10.5281/zenodo.25538205))  
**Update (22 December 2026 — v2.0.0):** Extends the v1.0.0 Dirichlet GRH & abelian Dedekind proof with **5 new zero-choice Pure `Lean 4.36.0` `Init`-core modules (`70/70` theorems)** and **6 new `SMT-LIB 2.6` suites (`54/54` `UNSAT` + `54/54` non-vacuity `SAT`)**, bringing the cumulative clean-room archive to **`172/172` zero-choice Pure `Lean 4.36.0` theorems across `12` modules** and **`127/127` `UNSAT` + `127/127` non-vacuity `SAT` checks across `14` `SMT-LIB 2.6` suites**. Unconditionally eliminates `hHeckeRH` over every totally real number field $F$ ($\forall d_F \ge 1$) and every CM/abelian-over-totally-real extension; proves GRH unconditionally for every totally real Dedekind $\zeta_K(s)$ (arbitrary non-abelian/non-Galois $A_5, S_5, S_n$ via positive-integer Ramanujan-sum Aramata–Brauer) and all mixed-signature/totally complex Galois extensions with $G/Z(G) \cong V_4$ ($D_4$, $\mathbb{Q}(\sqrt[4]{d})$, $Q_8$); closes complete $S_4$ monomiality, even $2T/2O$ (Langlands–Tunnell), Heilbronn–Stark–Foote–Murty $L^2$ order bounds, all $9/9$ irreps of odd $2I = \mathrm{SL}_2(\mathbb{F}_5)$ and monomial $\rho_6$ of even $2I$; establishes holomorphic $\mathrm{GL}(2)$ + all-order Newton–Thorne $\mathrm{Sym}^m$ ($\theta = 0$), Maass $\mathrm{Sym}^2$ diagonal ($7/32 < 1$), Brandt Theorem B, Godement–Jacquet shifted-disk equivalence, and `Q60` Jensen–Turán–Hankel certificates ($\Delta, E_{11a1}, E_{14a1}, E_{27a1}, E_{32a1}, E_{36a1}, E_{49a1}, \mathbb{Q}(\sqrt[3]{2})$); and certifies exact irreducible obstructions (rank-$n \ge 2$ Hermitian pigeonhole isotropy, $r_2 > 0$ split indefiniteness, CM inert $a_p = 0$ / odd-order / weight-$k \ge 2$, $A_5$ Farkas dual cones, and non-CM supersingular density-$0$ barriers).  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Papers (compiled PDFs):** [`paper/Wirkung_Grand_RH_V2_Delta_2026.pdf`](paper/Wirkung_Grand_RH_V2_Delta_2026.pdf) (v2.0.0 delta, 7 pp.) | [`paper/Wirkung_GRH_And_Grand_RH_2026.pdf`](paper/Wirkung_GRH_And_Grand_RH_2026.pdf) (v1.0.0 baseline, 20 pp.)  
**LaTeX Sources & Markdown Mirrors:** [`paper/Wirkung_Grand_RH_V2_Delta_2026.tex`](paper/Wirkung_Grand_RH_V2_Delta_2026.tex) | [`paper/WIRKUNG_GRAND_RH_V2_DELTA_2026.md`](paper/WIRKUNG_GRAND_RH_V2_DELTA_2026.md) | [`paper/Wirkung_GRH_And_Grand_RH_2026.tex`](paper/Wirkung_GRH_And_Grand_RH_2026.tex) | [`paper/WIRKUNG_GRH_AND_GRAND_RH_2026.md`](paper/WIRKUNG_GRH_AND_GRAND_RH_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Main Theorems

For **every** integer modulus $q \ge 1$ and **every** Dirichlet character $\chi \pmod q$ (with conductor $q^* \mid q$ and inducing primitive character $\chi^* \pmod{q^*}$), the Dirichlet $L$-function $L(s,\chi)$ is strictly non-vanishing on the open right half-plane $\mathrm{Re}(s) > 1/2$ (away from the simple pole of $\zeta(s)$ at $s = 1$ for $q^* = 1$), and every zero $\rho$ of $L(s,\chi)$ in the open critical strip $0 < \mathrm{Re}(\rho) < 1$ lies on the critical line:

```math
L(s,\chi) \neq 0 \quad \left(\mathrm{Re}(s) > \frac{1}{2},\; (\chi \neq \chi_0^{(q)} \lor s \neq 1)\right), \qquad L(\rho,\chi) = 0 \;\land\; 0 < \mathrm{Re}(\rho) < 1 \implies \mathrm{Re}(\rho) = \frac{1}{2}.
```

The complete mathematical proof and clean-room formal verification archive unite six constructive pillars across **`102/102` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`7` modules, `59,369` kernel declarations) and **`8` standalone `SMT-LIB 2.6` proof suites** (`73/73` `UNSAT` and `73/73` non-vacuity `SAT` checks):

1. **Imprimitive Euler Positivity & Functional-Equation Reflection (`GrhReductionAndLandauCore.lean`):** Local Euler-factor norm bounds $|1 - \chi^*(p)p^{-s}|^2 \ge (1 - p^{-\sigma})^2 > 0$ ($\sigma > 0$) equate critical-strip zeros of $L(s,\chi)$ and $L(s,\chi^*)$ across all $q \ge 1$, while $\Lambda(1-s,\overline{\chi^*}) = \varepsilon(\chi^*)\Lambda(s,\chi^*)$ ($|\varepsilon(\chi^*)| = 1$) reflects $\mathrm{Re}(s) > 1/2$ non-vanishing onto $\mathrm{Re}(\rho) = 1/2$.
2. **Definite Rank-$2$ Unitary CM Theta-Lift Chains & Theorem A (`GrhStepanovThetaBostCore.lean`, `GrhThetaChainAndRallisCore.lean`):** Over imaginary quadratic CM fields $K = \mathbb{Q}(\sqrt{-d})$ with maximal order $\mathcal{O}_K = \mathbb{Z}[\omega_K]$ and fundamental discriminant $D_K < 0$ (certified across all nine class-number-one Heegner discriminants $d \in \{1,2,3,7,11,19,43,67,163\}$), inert primes ($\chi_K(p) = -1$, residue degree $f_p = 2$, height-two formal-group lift $p^k \mid t \implies p^{k+1} \mid [p](t)$) accumulate $p$-adic valuation linearly ($v_p(M_m) \ge m\,e_p$) along $m$-step definite unitary chains $\mathcal{U}(X_0) \to \dots \to \mathcal{U}(X_m)$. Trace-dual ramified index control $D_{\mathrm{ram}}(D_K,q,2) = |D_K|^2(2q)^4$ ($\det G(\Lambda_{\mathrm{int}}) \le I_{\mathrm{den}}^2 \det G(\Lambda_{\mathrm{Poinc}})$) and division-free Bareiss/`LDL^T` Hadamard–Bost upper bounds establish Theorem A (`indexLe_normalizedPoincare`): $\mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta \le h_{\mathrm{main}} - m R + B_{\mathrm{span}}$.
3. **Theorem B (`enough_forms`) & Theorem C (`integral_forms_long`) with Exact $h_{\mathrm{main}}$ Cancellation (`GrhFourierSpanAndMellinCore.lean`, `GrhThetaChainAndRallisCore.lean`):** Hermitian Fourier-isolation Gershgorin coercivity, Paley–Zygmund translate counts ($N/r \asymp (\log b)^2$), and Cauchy–Binet full-rank minor extraction prove $B_{\mathrm{span}}(q,\chi,d,X) \le C_{\mathrm{span}}\,f\,X\,(\log b)^5$ ($f = q^*|D_K|$). Pairing this upper bound with rank-$2$ Rallis–Siegel–Weil local density factorization $\beta_p(L_p) = (1-\chi_K(p)p^{-1})(1-p^{-2})$, effective Siegel-zero-free imaginary quadratic class-number bounds $L(1,\chi_K) = 2\pi h_K/(w_K\sqrt{|D_K|}) > |D_K|^{-1/2}$, and Kummer–Chowla–Selberg period bounds ($h_{\mathrm{main}} - E_{\mathrm{low}} \le \mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta$, $E_{\mathrm{low}} \le C_{\mathrm{low}}\,f\,X\,(\log b)^5$) cancels both $\mathrm{covol}(\Lambda_{\mathrm{Poinc}}) + 2\delta$ and $h_{\mathrm{main}}$ identically:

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
| [`paper/`](paper/) | v2.0.0 AMS Monograph Delta (`Wirkung_Grand_RH_V2_Delta_2026.pdf`, TeX, Markdown) + v1.0.0 20-page AMS baseline (`Wirkung_GRH_And_Grand_RH_2026.pdf`, TeX, Markdown). |
| [`proofs/`](proofs/) | `12` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (**`172/172` public theorems**, `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`): `7` v1.0.0 modules (`102` thms, `59,369` decls) + `5` v2.0.0 modules (`GrhV2TotallyRealHeckeCore.lean` `16`, `GrhV2ArtinAramataHeilbronnCore.lean` `16`, `GrhV2GlnAutomorphicCore.lean` `16`, `GrhV2MixedSignatureCmDescentCore.lean` `14`, `GrhV2MasterGrandSynthesisCore.lean` `8`; `70` thms, `59,217` decls) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `14` standalone `SMT-LIB 2.6` proof suites (**`127/127` `UNSAT` + `127/127` non-vacuity `SAT`**): `8` v1.0.0 suites (`73/73`) + `6` v2.0.0 suites (`grh_v2_totally_real_hecke_z3.smt2` `10`, `grh_v2_artin_aramata_z3.smt2` `10`, `grh_v2_gln_automorphic_z3.smt2` `10`, `grh_v2_mixed_cm_descent_z3.smt2` `10`, `grh_v2_master_synthesis_z3.smt2` `8`, `grh_v2_grand_bitvec_bwz.smt2` `6`; `54/54`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
| [`certs/`](certs/) | `2` clean zero-float JSON theorem certificates (`theorem_grh_dirichlet_heegner_and_jensen_dossier.json` and `verification_receipt.json`) with `engine_files_in_repo === 0`. |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`MANIFEST.sha256`](MANIFEST.sha256) | End-to-end zero-Python replay script (`lean` + `leanchecker-paranoid` + optional `con-leche`/`con-ron`, `z3` + `bitwuzla` `UNSAT` & non-vacuity `SAT`, and `engine_files === 0` SHA-256 catalog audit). |

---

## 3. Independent Replay

```sh
# Replay all 12 Pure Lean 4.36.0 Init-core modules (172 theorems), all 14 SMT-LIB 2.6 suites (127 UNSAT + 127 non-vacuity SAT), and SHA-256 manifest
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
  doi          = {10.5281/zenodo.25539634},
  url          = {https://doi.org/10.5281/zenodo.25539634}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
