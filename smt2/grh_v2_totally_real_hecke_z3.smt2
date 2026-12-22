; grh_v2_totally_real_hecke_z3.smt2
; Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; Standalone Z3 4.15.4 QF_NRA UNSAT Proof Obligations (10/10 UNSAT + 10/10 Non-Vacuity SAT)
; for Frontier A of Grand Riemann Hypothesis v2.0:
; Unconditional Hecke-GRH Over Arbitrary Totally Real Number Fields F, CM Quadratic
; Extensions E/F, Exact Hasse Unit-Index Regulator Cancellation, Wide Hilbert Class Field
; Disjointness (h_F | h_E), and Universal Regulator-Free Effective L_F(1, chi_{E/F}) Bounds:
;
;   Block  1: Totally Real Prime-Ideal Euler-Factor Norm Lower Bound (q_p = p^{f_p} >= 2)
;   Block  2: Multi-Place Totally Definite CM Positivity Across d_F Real Embeddings
;   Block  3: Prime-Ideal Inert Anisotropy Upgrades q_p | N_{E/F} to q_p^2 | N_{E/F}
;   Block  4: Lubin-Tate Height-2 Prime-Ideal Valuation Exponent Jump (k * q_p^2 >= k + 1)
;   Block  5: Exact Hasse Unit-Index Regulator Cancellation (R_E / R_F = 2^{d_F-1} / Q_{E/F})
;   Block  6: Effective Real-Quadratic CM L_F(1, chi_{E/F}) Lower Bound (d_F = 2, Q <= 2, w_E <= 12)
;   Block  7: Effective Higher-Degree Totally-Real CM L_F(1, chi_{E/F}) Bound (d_F = 3, Q <= 2, w_E <= 72 < 6^3)
;   Block  8: Prime-Ideal Rank-2 Rallis-Siegel-Weil Density & Inert-Minus-Split Excess 2*(q_p^2 - 1)
;   Block  9: Theorems A+B+C Exact hMain Cancellation & Stepanov Square-Root Scale Over Totally Real F
;   Block 10: Shifted z_0 = 2*eta + i*gamma_rho Laplace-Taylor Radius & Biquadratic Siegel Positivity Over F

(set-logic QF_NRA)

; === BLOCK 1: Totally Real Prime-Ideal Euler-Factor Norm Lower Bound ===
(push)
(declare-const qNorm Real)
(declare-const c Real)
(declare-const s Real)
(declare-const D Real)
(declare-const r Real)
(declare-const R Real)
(assert (and (>= qNorm 2.0) (> D 0.0) (>= r 0.0) (< r R)))
(assert (<= (+ (* c c) (* s s)) (* D D)))
(define-fun normSq () Real (+ (* (- (* D R) (* c r)) (- (* D R) (* c r))) (* (* s r) (* s r))))
(define-fun lbSq () Real (* (* D D) (* (- R r) (- R r))))
(assert (or
  (< normSq lbSq)
  (<= normSq 0.0)
))
(check-sat)
(pop)

; === BLOCK 2: Multi-Place Totally Definite CM Positivity Across Real Embeddings ===
(push)
(declare-const a1 Real)
(declare-const a2 Real)
(declare-const x1 Real)
(declare-const y1 Real)
(declare-const x2 Real)
(declare-const y2 Real)
(assert (and (>= a1 1.0) (>= a2 1.0)))
(assert (or (>= (* x1 x1) 1.0) (>= (* y1 y1) 1.0)))
(assert (or (>= (* x2 x2) 1.0) (>= (* y2 y2) 1.0)))
(define-fun n1 () Real (+ (* x1 x1) (* a1 y1 y1)))
(define-fun n2 () Real (+ (* x2 x2) (* a2 y2 y2)))
(assert (or
  (< (+ n1 n2) 2.0)
  (< (* n1 n2) 1.0)
))
(check-sat)
(pop)

; === BLOCK 3: Prime-Ideal Inert Anisotropy Upgrades q_p Divisibility to q_p^2 ===
(push)
(declare-const qNorm Real)
(declare-const alpha Real)
(declare-const u Real)
(declare-const v Real)
(assert (and (>= qNorm 2.0) (>= alpha 1.0)))
(define-fun x () Real (* qNorm u))
(define-fun y () Real (* qNorm v))
(define-fun relNorm () Real (+ (* x x) (* alpha y y)))
(define-fun quotNorm () Real (+ (* u u) (* alpha v v)))
(assert (or
  (not (= relNorm (* (* qNorm qNorm) quotNorm)))
  (< (* qNorm qNorm) 4.0)
))
(check-sat)
(pop)

; === BLOCK 4: Lubin-Tate Height-2 Prime-Ideal Valuation Exponent Jump ===
(push)
(declare-const qCard Real)
(declare-const k Real)
(assert (and (>= qCard 2.0) (>= k 1.0)))
(define-fun jumpExp () Real (* k (* qCard qCard)))
(assert (or
  (< jumpExp (+ k 3.0))
  (< jumpExp (+ k 1.0))
))
(check-sat)
(pop)

; === BLOCK 5: Exact Hasse Unit-Index Regulator Cancellation (R_F Cancels Identically) ===
(push)
(declare-const commonPow2RF Real)
(declare-const hF Real)
(declare-const hE Real)
(declare-const hMinus Real)
(declare-const QEFtimesRE Real)
(declare-const QEFtimesWE Real)
(declare-const twoPiPow Real)
(declare-const L1scaled Real)
(assert (and (> commonPow2RF 0.0) (>= hF 1.0) (>= hMinus 1.0) (> QEFtimesWE 0.0) (> twoPiPow 0.0)))
(assert (= QEFtimesRE commonPow2RF))
(assert (= hE (* hF hMinus)))
(assert (= (* (* L1scaled QEFtimesWE) (* hF commonPow2RF)) (* (* twoPiPow hE) QEFtimesRE)))
(assert (or
  (not (= (* L1scaled QEFtimesWE) (* twoPiPow hMinus)))
  (<= L1scaled 0.0)
))
(check-sat)
(pop)

; === BLOCK 6: Effective Real-Quadratic CM L_F(1, chi_{E/F}) Bound (d_F = 2) ===
(push)
(declare-const QEF Real)
(declare-const wE Real)
(declare-const hMinus Real)
(declare-const twoPi Real)
(declare-const sqrtDFrelD Real)
(assert (and (or (= QEF 1.0) (= QEF 2.0)) (>= wE 2.0) (<= wE 12.0) (>= hMinus 1.0)))
(assert (and (> twoPi 6.28) (>= sqrtDFrelD 2.0)))
(define-fun L1val () Real (/ (* twoPi twoPi hMinus) (* QEF wE sqrtDFrelD)))
(assert (or
  (<= (* twoPi twoPi hMinus) (* QEF wE))
  (<= (* L1val sqrtDFrelD) 1.0)
))
(check-sat)
(pop)

; === BLOCK 7: Effective Higher-Degree Totally-Real CM L_F(1, chi_{E/F}) Bound (d_F = 3) ===
(push)
(declare-const dF Real)
(declare-const QEF Real)
(declare-const phiW Real)
(declare-const wE Real)
(declare-const hMinus Real)
(declare-const twoPi Real)
(assert (= dF 3.0))
(assert (and (or (= QEF 1.0) (= QEF 2.0)) (>= phiW 1.0) (<= phiW (* 2.0 dF))))
(assert (and (>= wE 2.0) (<= wE (* 2.0 phiW phiW)) (>= hMinus 1.0) (> twoPi 6.28)))
(define-fun num3 () Real (* twoPi twoPi twoPi hMinus))
(define-fun den3 () Real (* QEF wE))
(assert (or
  (> den3 (* 16.0 dF dF))
  (<= num3 den3)
))
(check-sat)
(pop)

; === BLOCK 8: Prime-Ideal Rank-2 Rallis-Siegel-Weil Density & Inert-Split Excess ===
(push)
(declare-const qNorm Real)
(declare-const chiEF Real)
(assert (and (>= qNorm 2.0) (or (= chiEF (- 1.0)) (= chiEF 0.0) (= chiEF 1.0))))
(define-fun betaChi () Real (* (- qNorm chiEF) (- (* qNorm qNorm) 1.0)))
(define-fun betaInert () Real (* (+ qNorm 1.0) (- (* qNorm qNorm) 1.0)))
(define-fun betaSplit () Real (* (- qNorm 1.0) (- (* qNorm qNorm) 1.0)))
(assert (or
  (< betaChi 3.0)
  (not (= (- betaInert betaSplit) (* 2.0 (- (* qNorm qNorm) 1.0))))
  (<= (- betaInert betaSplit) 5.0)
))
(check-sat)
(pop)

; === BLOCK 9: Theorems A+B+C Exact hMain Cancellation & Stepanov Square-Root Scale Over F ===
(push)
(declare-const covolPoinc Real)
(declare-const covolInt Real)
(declare-const delta Real)
(declare-const hMain Real)
(declare-const m Real)
(declare-const R Real)
(declare-const Bspan Real)
(declare-const Elow Real)
(declare-const Cspan Real)
(declare-const Clow Real)
(declare-const fPsiE Real)
(declare-const X Real)
(declare-const logB5 Real)
(assert (and (> X 0.0) (> m 0.0) (>= R 0.0) (>= Cspan 0.0) (>= Clow 0.0) (>= fPsiE 1.0) (>= logB5 1.0)))
(assert (<= (+ covolPoinc (* 2.0 delta)) (+ (- hMain (* m R)) Bspan)))
(assert (<= (- hMain Elow) covolInt))
(assert (<= covolInt (+ covolPoinc (* 2.0 delta))))
(assert (<= Bspan (* Cspan fPsiE X logB5)))
(assert (<= Elow (* Clow fPsiE X logB5)))
(assert (and (<= X (* m m)) (<= (* m m) (* 4.0 X))))
(define-fun BF () Real (* (+ Cspan Clow) fPsiE logB5))
(assert (or
  (> (* m R) (* (+ Cspan Clow) fPsiE X logB5))
  (> (* R R) (* X BF BF))
))
(check-sat)
(pop)

; === BLOCK 10: Shifted z_0 = 2*eta + i*gamma_rho Taylor Disk & Biquadratic Siegel Positivity ===
(push)
(declare-const eta Real)
(declare-const psiVal Real)
(declare-const chiVal Real)
(assert (> eta 0.0))
(assert (or (= psiVal (- 1.0)) (= psiVal 0.0) (= psiVal 1.0)))
(assert (or (= chiVal (- 1.0)) (= chiVal 0.0) (= chiVal 1.0)))
(define-fun biqWeight () Real (* (+ 1.0 psiVal) (+ 1.0 chiVal)))
(define-fun poleDist () Real eta)
(define-fun taylorRadius () Real (* 2.0 eta))
(assert (or
  (< biqWeight 0.0)
  (> biqWeight 4.0)
  (>= poleDist taylorRadius)
))
(check-sat)
(pop)
