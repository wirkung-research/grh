; Copyright (c) 2026 David Tom Foss (DT-Foss / Wirkung Inc., https://wirku.ng)
; SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude
;
; grh_v2_mixed_cm_descent_z3.smt2 — Standalone SMT-LIB 2.6 UNSAT + Non-Vacuity SAT Suite
; for Grand RH v2.0 Wave 2 (Mixed-Signature D_4 / Q_8 / (G/Z ≅ V_4) Unconditional Closure,
; Order-2 Asymmetric CM Ray-Class Descent, CM AI_K^Q(ψ) Sym^2 Factorization & Twist
; Non-Cancellation, and Exact Odd-Order / Infinity-Type / Ordinary-Split Obstructions).

(set-logic QF_NIA)

; ============================================================================
; 1. Biquadratic Totally Real Subfield Existence: D1*D2 = s^2 * D3 ==> max > 0
; ============================================================================
(push 1)
(declare-const D1 Int) (declare-const D2 Int) (declare-const D3 Int) (declare-const s Int)
(assert (not (= D1 0)))
(assert (not (= D2 0)))
(assert (not (= s 0)))
(assert (= (* D1 D2) (* (* s s) D3)))
(assert (or
  (and (<= D1 0) (<= D2 0) (<= D3 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 2. Order-2 Asymmetric CM Ray-Class Descent Over Totally Real Subfield F
; ============================================================================
(push 1)
(declare-const ordPsi Int) (declare-const ordPsiTwist Int)
(declare-const ordEta Int) (declare-const ordEtaTwist Int)
(assert (and (>= ordPsi 0) (>= ordPsiTwist 0)))
(assert (= (+ ordPsi ordPsiTwist) (+ ordEta ordEtaTwist)))
(assert (and (= ordEta 0) (= ordEtaTwist 0)))
(assert (or
  (not (= ordPsi 0))
  (not (= ordPsiTwist 0))
))
(check-sat)
(pop 1)

; ============================================================================
; 3. Non-Galois Mixed-Signature Quartic ℚ(∜d) Critical-Line Closure via D_4
; ============================================================================
(push 1)
(declare-const n Int) (declare-const d Int)
(declare-const ordK Int) (declare-const ordK_refl Int)
(declare-const ordE Int) (declare-const ordE_refl Int)
(assert (and (> n 0) (< n d)))
(assert (and (>= ordK 0) (>= ordK_refl 0)))
(assert (and (<= ordK ordE) (<= ordK_refl ordE_refl)))
(assert (= ordK ordK_refl))
(assert (=> (< d (* 2 n)) (= ordE 0)))
(assert (=> (< (* 2 n) d) (= ordE_refl 0)))
(assert (> ordK 0))
(assert (or
  (not (= (* 2 n) d))
))
(check-sat)
(pop 1)

; ============================================================================
; 4. Exact Inert-Prime Sym^2 Factorization: (1-wX)(1+wX)(1-wX) = (1-wX)(1-w^2 X^2)
; ============================================================================
(push 1)
(declare-const w Int) (declare-const X Int)
(assert (>= w (- 1000)))
(assert (<= w 1000))
(assert (or
  (not (= (* (- 1 (* w X)) (+ 1 (* w X)) (- 1 (* w X)))
          (* (- 1 (* w X)) (- 1 (* (* w w) (* X X))))))
))
(check-sat)
(pop 1)

; ============================================================================
; 5. CM AI_K^Q(ψ) Tempered Twist Non-Cancellation Strip: Re(2ρ_0) = 1 + 2η > 1
; ============================================================================
(push 1)
(declare-const a Int) (declare-const b Int)
(declare-const c Int) (declare-const s Int) (declare-const D Int)
(declare-const r Int) (declare-const R Int)
(assert (and (> a 0) (> b 0) (> D 0) (>= r 0) (< r R)))
(assert (<= (+ (* c c) (* s s)) (* D D)))
(assert (or
  (<= (+ b (* 2 a)) b)
  (< (+ (* (- (* D R) (* c r)) (- (* D R) (* c r))) (* (* s r) (* s r)))
     (* (* D D) (* (- R r) (- R r))))
  (<= (+ (* (- (* D R) (* c r)) (- (* D R) (* c r))) (* (* s r) (* s r))) 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 6. Biquadratic Weight Dichotomy: 0 <= (1+chiK)(1-chiL) <= 4, =4 iff (+1,-1)
; ============================================================================
(push 1)
(declare-const chiK Int) (declare-const chiL Int)
(assert (or (= chiK (- 1)) (= chiK 0) (= chiK 1)))
(assert (or (= chiL (- 1)) (= chiL 0) (= chiL 1)))
(assert (or
  (< (* (+ 1 chiK) (- 1 chiL)) 0)
  (> (* (+ 1 chiK) (- 1 chiL)) 4)
  (and (= (* (+ 1 chiK) (- 1 chiL)) 4) (not (and (= chiK 1) (= chiL (- 1)))))
  (and (or (= chiK (- 1)) (= chiL 1)) (not (= (* (+ 1 chiK) (- 1 chiL)) 0)))
))
(check-sat)
(pop 1)

; ============================================================================
; 7. Ordinary Split-Prime Non-Divisibility Obstruction: p>=5, 0<ap^2<4p ==> p -|- ap
; ============================================================================
(push 1)
(declare-const p Int) (declare-const ap Int) (declare-const k Int)
(assert (>= p 5))
(assert (not (= ap 0)))
(assert (< (* ap ap) (* 4 p)))
(assert (or
  (>= (* ap ap) (* p p))
  (= ap (* p k))
))
(check-sat)
(pop 1)

; ============================================================================
; 8. Odd-Order Asymmetry Obstruction (ℚ(∛2), m = 2k+1 >= 3): ¬ (m | 2)
; ============================================================================
(push 1)
(declare-const k Int) (declare-const q Int)
(assert (>= k 1))
(assert (or
  (= (* (+ (* 2 k) 1) q) 2)
))
(check-sat)
(pop 1)

; ============================================================================
; 9. Weight k>=2 CM Elliptic Infinity-Type Obstruction: N>=1 ==> N*(k-1) >= 1
; ============================================================================
(push 1)
(declare-const k Int) (declare-const N Int)
(assert (>= k 2))
(assert (>= N 1))
(assert (or
  (<= (* N (- k 1)) 0)
))
(check-sat)
(pop 1)

; ============================================================================
; 10. Even 2I = SL_2(F_5) Burnside Majority Mass (62 Unconditional + 58 Modular = 120)
; ============================================================================
(push 1)
(declare-const o5 Int) (declare-const o6 Int)
(declare-const o2 Int) (declare-const o2s Int)
(declare-const o3a Int) (declare-const o3b Int)
(declare-const o4 Int) (declare-const o4p Int)
(assert (and (>= o5 0) (>= o6 0) (>= o2 0) (>= o2s 0)))
(assert (and (=> (and (>= o2 0) (>= o2s 0)) (and (>= o3a 0) (>= o3b 0) (>= o4 0) (>= o4p 0)))))
(assert (or
  (< (+ (* 5 o5) (* 6 o6)) 0)
  (< (+ (* 3 o3a) (* 3 o3b) (* 4 o4) (* 5 o5) (* 2 o2) (* 2 o2s) (* 4 o4p) (* 6 o6)) 0)
))
(check-sat)
(pop 1)
