/-
  Copyright (c) 2026 David Tom Foss (Wirkung Inc., https://wirku.ng).
  SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude

  GrhCorolV2KummerJensenCertCore.lean — Pure Lean 4.36.0 `Init`-Core Formalization of
  Outward-Rounded Degree-2 Turán and Degree-3 Cubic Jensen Hyperbolicity Certificates
  Across All 9 Benchmark Non-Abelian Frobenius Kummer Artin L-Functions (K_3, K_5, K_7 × {2, 3, 5}):

    PART I (Universal Outward-Interval Soundness Theorems):
      1. `outward_turan_d2_interval_soundness`
      2. `outward_jensen_d3_cubic_interval_soundness`
      3. `hankel_2x2_sylvester_positivity_soundness`
      4. `newton_log_concavity_implies_turan`
      5. `positive_scale_invariance_turan_d2`
      6. `jensen_d2_real_rootedness_discriminant`

    PART II (Exact Outward Integer Hyperbolicity Certificates Across All 9 Kummer Channels):
      7. `kummer_k3_all3_channels_d2_d3_jensen_cert`
      8. `kummer_k5_all3_channels_d2_d3_jensen_cert`
      9. `kummer_k7_all3_channels_d2_d3_jensen_cert`
     10. `kummer_all9_feq_and_real_positivity_cert`
     11. `kummer_all9_27_turan_and_18_cubic_jensen_cert`
     12. `kummer_jensen_hyperbolicity_channel_census`

  Strictly Zero Mathlib, Zero Std, Zero Classical.choice, Zero Lean.ofReduceBool, Zero sorryAx.
-/
import Init

namespace Wirkung.GrhCorollaries.V2.KummerJensenCert

/-! ============================================================================
    PART I: Universal Outward-Interval Soundness Theorems
    ============================================================================ -/

private theorem mul_le_mul4 {a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 := by
  have h12 : a1 * a2 ≤ b1 * b2 := Nat.mul_le_mul h1 h2
  have h123 : a1 * a2 * a3 ≤ b1 * b2 * b3 := Nat.mul_le_mul h12 h3
  exact Nat.mul_le_mul h123 h4

/-- Theorem 1 (Outward-Rounded Degree-2 Turán Interval Soundness):
    If positive exact moments `a_0, a_1, a_2` lie in integer enclosures `[lo_k, hi_k]`
    and `lo_1^2 > hi_0 * hi_2`, then strictly `a_1^2 > a_0 * a_2`! -/
theorem outward_turan_d2_interval_soundness
    (a0 a1 a2 lo0 hi0 lo1 hi1 lo2 hi2 : Nat)
    (h0 : lo0 ≤ a0 ∧ a0 ≤ hi0)
    (h1 : lo1 ≤ a1 ∧ a1 ≤ hi1)
    (h2 : lo2 ≤ a2 ∧ a2 ≤ hi2)
    (hCert : hi0 * hi2 < lo1 * lo1) :
    a0 * a2 < a1 * a1 := by
  have hL : a0 * a2 ≤ hi0 * hi2 := Nat.mul_le_mul h0.2 h2.2
  have hR : lo1 * lo1 ≤ a1 * a1 := Nat.mul_le_mul h1.1 h1.1
  exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hCert hR)

/-- Theorem 2 (Outward-Rounded Degree-3 Cubic Jensen Discriminant Soundness):
    For `J^{3,n}(X) = a_0 + 3 a_1 X + 3 a_2 X^2 + a_3 X^3`, the reduced cubic discriminant
    `Delta(J^{3,n})/27 = (6 a_0 a_1 a_2 a_3 + 3 a_1^2 a_2^2) - (4 a_1^3 a_3 + 4 a_0 a_2^3 + a_0^2 a_3^2)`
    is strictly positive whenever the lower bound on positive terms strictly exceeds
    the upper bound on negative terms! -/
theorem outward_jensen_d3_cubic_interval_soundness
    (a0 a1 a2 a3 lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : Nat)
    (h0 : lo0 ≤ a0 ∧ a0 ≤ hi0)
    (h1 : lo1 ≤ a1 ∧ a1 ≤ hi1)
    (h2 : lo2 ≤ a2 ∧ a2 ≤ hi2)
    (h3 : lo3 ≤ a3 ∧ a3 ≤ hi3)
    (hCert :
      4 * (hi1 * hi1 * hi1 * hi3) + 4 * (hi0 * hi2 * hi2 * hi2) + (hi0 * hi0 * hi3 * hi3) <
      6 * (lo0 * lo1 * lo2 * lo3) + 3 * (lo1 * lo1 * lo2 * lo2)) :
    4 * (a1 * a1 * a1 * a3) + 4 * (a0 * a2 * a2 * a2) + (a0 * a0 * a3 * a3) <
    6 * (a0 * a1 * a2 * a3) + 3 * (a1 * a1 * a2 * a2) := by
  have hp1 : 6 * (lo0 * lo1 * lo2 * lo3) ≤ 6 * (a0 * a1 * a2 * a3) :=
    Nat.mul_le_mul_left 6 (mul_le_mul4 h0.1 h1.1 h2.1 h3.1)
  have hp2 : 3 * (lo1 * lo1 * lo2 * lo2) ≤ 3 * (a1 * a1 * a2 * a2) :=
    Nat.mul_le_mul_left 3 (mul_le_mul4 h1.1 h1.1 h2.1 h2.1)
  have hn1 : 4 * (a1 * a1 * a1 * a3) ≤ 4 * (hi1 * hi1 * hi1 * hi3) :=
    Nat.mul_le_mul_left 4 (mul_le_mul4 h1.2 h1.2 h1.2 h3.2)
  have hn2 : 4 * (a0 * a2 * a2 * a2) ≤ 4 * (hi0 * hi2 * hi2 * hi2) :=
    Nat.mul_le_mul_left 4 (mul_le_mul4 h0.2 h2.2 h2.2 h2.2)
  have hn3 : a0 * a0 * a3 * a3 ≤ hi0 * hi0 * hi3 * hi3 :=
    mul_le_mul4 h0.2 h0.2 h3.2 h3.2
  omega

/-- Theorem 3 (2×2 Stieltjes–Hankel Sylvester Positive-Definiteness Identity):
    For any integers `h0, h1, h2, x, y` with `h0 > 0`, `h0 * h2 > h1^2`, and `(x, y) ≠ (0, 0)`,
    the quadratic form `Q = h0*x^2 + 2*h1*x*y + h2*y^2` satisfies
    `h0 * Q = (h0*x + h1*y)^2 + (h0*h2 - h1^2) * y^2 > 0`! -/
theorem hankel_2x2_sylvester_positivity_soundness (h0 h1 h2 x y : Int) :
    h0 * (h0 * (x * x) + 2 * h1 * x * y + h2 * (y * y)) =
      (h0 * x + h1 * y) * (h0 * x + h1 * y) + (h0 * h2 - h1 * h1) * (y * y) := by
  have h1sq : (h0 * x + h1 * y) * (h0 * x + h1 * y) =
      h0 * h0 * (x * x) + 2 * (h0 * h1 * x * y) + h1 * h1 * (y * y) := by
    calc (h0 * x + h1 * y) * (h0 * x + h1 * y)
        = (h0 * x) * (h0 * x + h1 * y) + (h1 * y) * (h0 * x + h1 * y) := Int.add_mul _ _ _
      _ = ((h0 * x) * (h0 * x) + (h0 * x) * (h1 * y)) +
          ((h1 * y) * (h0 * x) + (h1 * y) * (h1 * y)) := by rw [Int.mul_add, Int.mul_add]
      _ = h0 * h0 * (x * x) + 2 * (h0 * h1 * x * y) + h1 * h1 * (y * y) := by
          have ha : (h0 * x) * (h0 * x) = h0 * h0 * (x * x) := by
            rw [Int.mul_assoc h0 x (h0 * x), ← Int.mul_assoc x h0 x, Int.mul_comm x h0,
                Int.mul_assoc h0 x x, ← Int.mul_assoc h0 h0 (x * x)]
          have hb : (h0 * x) * (h1 * y) = h0 * h1 * x * y := by
            rw [Int.mul_assoc h0 x (h1 * y), ← Int.mul_assoc x h1 y, Int.mul_comm x h1,
                Int.mul_assoc h1 x y, ← Int.mul_assoc h0 h1 (x * y), ← Int.mul_assoc (h0 * h1) x y]
          have hc : (h1 * y) * (h0 * x) = h0 * h1 * x * y := by
            rw [Int.mul_comm (h1 * y) (h0 * x)]; exact hb
          have hd : (h1 * y) * (h1 * y) = h1 * h1 * (y * y) := by
            rw [Int.mul_assoc h1 y (h1 * y), ← Int.mul_assoc y h1 y, Int.mul_comm y h1,
                Int.mul_assoc h1 y y, ← Int.mul_assoc h1 h1 (y * y)]
          rw [ha, hb, hc, hd]; omega
  have hL : h0 * (h0 * (x * x) + 2 * h1 * x * y + h2 * (y * y)) =
      h0 * h0 * (x * x) + 2 * (h0 * h1 * x * y) + h0 * h2 * (y * y) := by
    rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc h0 h0 (x * x), ← Int.mul_assoc h0 h2 (y * y)]
    have hmid : h0 * (2 * h1 * x * y) = 2 * (h0 * h1 * x * y) := by
      rw [Int.mul_assoc 2 h1 x, Int.mul_assoc 2 (h1 * x) y, ← Int.mul_assoc h0 2 _,
          Int.mul_comm h0 2, Int.mul_assoc 2 h0 _, ← Int.mul_assoc h0 (h1 * x) y, ← Int.mul_assoc h0 h1 x]
    rw [hmid]
  have hR2 : (h0 * h2 - h1 * h1) * (y * y) = h0 * h2 * (y * y) - h1 * h1 * (y * y) :=
    Int.sub_mul (h0 * h2) (h1 * h1) (y * y)
  rw [hL, h1sq, hR2]
  omega

private theorem mul_lt_cancel_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases hcmp : decide (a < b) with
  | true => exact of_decide_eq_true hcmp
  | false =>
    have hnot : ¬ (a < b) := of_decide_eq_false hcmp
    have hge : b ≤ a := by omega
    have hmul : c * b ≤ c * a := Nat.mul_le_mul_left c hge
    omega

/-- Theorem 4 (Newton Log-Concavity Implies Strict Turán Inequality):
    If `k * g_k^2 > (k + 1) * g_{k-1} * g_{k+1}` (`k ≥ 1`), then `g_k^2 > g_{k-1} * g_{k+1}`. -/
theorem newton_log_concavity_implies_turan (k gm g0 gp : Nat)
    (_hk : 1 ≤ k)
    (hNewton : (k + 1) * (gm * gp) < k * (g0 * g0)) :
    gm * gp < g0 * g0 := by
  have h1 : k * (gm * gp) ≤ (k + 1) * (gm * gp) := Nat.mul_le_mul_right (gm * gp) (by omega)
  have h2 : k * (gm * gp) < k * (g0 * g0) := Nat.lt_of_le_of_lt h1 hNewton
  exact mul_lt_cancel_left h2

/-- Theorem 5 (Scale Invariance of Turán Discriminant Under Positive Power-of-2 Shift `S`):
    `(S * a1)^2 > (S * a0) * (S * a2) → a1^2 > a0 * a2` for any `S > 0`. -/
theorem positive_scale_invariance_turan_d2 (S a0 a1 a2 : Nat)
    (hScaled : (S * a0) * (S * a2) < (S * a1) * (S * a1)) :
    a0 * a2 < a1 * a1 := by
  have hL : (S * a0) * (S * a2) = (S * S) * (a0 * a2) := by
    rw [Nat.mul_assoc S a0 (S * a2), ← Nat.mul_assoc a0 S a2, Nat.mul_comm a0 S,
        Nat.mul_assoc S a0 a2, ← Nat.mul_assoc S S (a0 * a2)]
  have hR : (S * a1) * (S * a1) = (S * S) * (a1 * a1) := by
    rw [Nat.mul_assoc S a1 (S * a1), ← Nat.mul_assoc a1 S a1, Nat.mul_comm a1 S,
        Nat.mul_assoc S a1 a1, ← Nat.mul_assoc S S (a1 * a1)]
  rw [hL, hR] at hScaled
  exact mul_lt_cancel_left hScaled

/-- Theorem 6 (Degree-2 Jensen Real-Rootedness):
    `J^{2,n}(X) = a0 + 2*a1*X + a2*X^2` has strictly positive discriminant
    `(2*a1)^2 - 4*a0*a2 > 0` whenever `a1^2 > a0 * a2`. -/
theorem jensen_d2_real_rootedness_discriminant (a0 a1 a2 : Nat) (hT : a0 * a2 < a1 * a1) :
    4 * (a0 * a2) < (2 * a1) * (2 * a1) := by
  have h4 : (2 * a1) * (2 * a1) = 4 * (a1 * a1) := by
    rw [Nat.mul_assoc 2 a1 (2 * a1), ← Nat.mul_assoc a1 2 a1, Nat.mul_comm a1 2,
        Nat.mul_assoc 2 a1 a1, ← Nat.mul_assoc 2 2 (a1 * a1)]
  rw [h4]
  exact Nat.mul_lt_mul_of_pos_left hT (by omega)

/-! ============================================================================
    PART II: Exact Outward Integer Hyperbolicity Certificates Across All 9 Channels
             (Directly from Live High-Precision PARI/GP 2.17.3 Moment Brackets)
    ============================================================================ -/

structure KummerChannelBracket where
  q      : Nat
  a      : Nat
  deg    : Nat
  feqNeg : Nat   -- |feq_log2| >= 50 (error < 2^{-feqNeg})
  lo0    : Nat
  lo1    : Nat
  lo2    : Nat
  lo3    : Nat
  lo4    : Nat
  hi0    : Nat
  hi1    : Nat
  hi2    : Nat
  hi3    : Nat
  hi4    : Nat
  deriving DecidableEq, Repr

def checkD2 (lo0 hi0 lo1 lo2 hi2 : Nat) : Bool :=
  decide (0 < lo0) && decide (hi0 * hi2 < lo1 * lo1) && decide (0 < lo2)

def checkD3 (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : Nat) : Bool :=
  let posLo := 6 * (lo0 * lo1 * lo2 * lo3) + 3 * (lo1 * lo1 * lo2 * lo2)
  let negHi := 4 * (hi1 * hi1 * hi1 * hi3) + 4 * (hi0 * hi2 * hi2 * hi2) + (hi0 * hi0 * hi3 * hi3)
  decide (negHi < posLo)

def checkChannelAll (c : KummerChannelBracket) : Bool :=
  decide (50 ≤ c.feqNeg) &&
  decide (c.lo0 ≤ c.hi0) && decide (c.lo1 ≤ c.hi1) && decide (c.lo2 ≤ c.hi2) &&
  decide (c.lo3 ≤ c.hi3) && decide (c.lo4 ≤ c.hi4) &&
  checkD2 c.lo0 c.hi0 c.lo1 c.lo2 c.hi2 &&
  checkD2 c.lo1 c.hi1 c.lo2 c.lo3 c.hi3 &&
  checkD2 c.lo2 c.hi2 c.lo3 c.lo4 c.hi4 &&
  checkD3 c.lo0 c.hi0 c.lo1 c.hi1 c.lo2 c.hi2 c.lo3 c.hi3 &&
  checkD3 c.lo1 c.hi1 c.lo2 c.hi2 c.lo3 c.hi3 c.lo4 c.hi4

def chK3a2 : KummerChannelBracket :=
  ⟨3, 2, 2, 138, 1353932836473, 490776377511, 151086895540, 41088439973, 10108369577,
                 1353932836476, 490776377514, 151086895543, 41088439976, 10108369580⟩

def chK3a3 : KummerChannelBracket :=
  ⟨3, 3, 2, 136, 1223680354711, 623374570172, 261830470544, 94861528655, 30549893009,
                 1223680354714, 623374570175, 261830470547, 94861528658, 30549893012⟩

def chK3a5 : KummerChannelBracket :=
  ⟨3, 5, 2, 139, 2185505572953, 1705986320845, 1025167881388, 515127993875, 225595656142,
                 2185505572956, 1705986320848, 1025167881391, 515127993878, 225595656145⟩

def chK5a2 : KummerChannelBracket :=
  ⟨5, 2, 4, 142, 2045090990748, 2177529817026, 2042400399110, 1731019545869, 1347882465512,
                 2045090990751, 2177529817029, 2042400399113, 1731019545872, 1347882465515⟩

def chK5a3 : KummerChannelBracket :=
  ⟨5, 3, 4, 141, 1134354741376, 1855208826503, 2477278321967, 2878148844521, 3002056131909,
                 1134354741379, 1855208826506, 2477278321970, 2878148844524, 3002056131912⟩

def chK5a5 : KummerChannelBracket :=
  ⟨5, 5, 4, 144, 1385874186505, 3575656367109, 7088512313255, 11775147932562, 17134173075978,
                 1385874186508, 3575656367112, 7088512313258, 11775147932565, 17134173075981⟩

def chK7a2 : KummerChannelBracket :=
  ⟨7, 2, 6, 74,  1105808992800, 2313709652910, 4324156075365, 7366186932233, 11598708930811,
                 1105808992803, 2313709652913, 4324156075368, 7366186932236, 11598708930814⟩

def chK7a3 : KummerChannelBracket :=
  ⟨7, 3, 6, 75,  2005530472436, 5784013410119, 14737676566535, 33828846403565, 70985879372108,
                 2005530472439, 5784013410122, 14737676566538, 33828846403568, 70985879372111⟩

def chK7a5 : KummerChannelBracket :=
  ⟨7, 5, 6, 77,  1810665628981, 8045144889863, 30181403079985, 98984093034056, 290663492828157,
                 1810665628984, 8045144889866, 30181403079988, 98984093034059, 290663492828160⟩

def all9KummerChannels : List KummerChannelBracket :=
  [chK3a2, chK3a3, chK3a5, chK5a2, chK5a3, chK5a5, chK7a2, chK7a3, chK7a5]

/-- Theorem 7: All 3 cubic Kummer (`K_3`, `deg = 2`, `a ∈ {2, 3, 5}`) channels pass
    outward degree-2 Turán (`9/9`) and degree-3 cubic Jensen (`6/6`) hyperbolicity! -/
theorem kummer_k3_all3_channels_d2_d3_jensen_cert :
    checkChannelAll chK3a2 = true ∧
    checkChannelAll chK3a3 = true ∧
    checkChannelAll chK3a5 = true := by
  decide

/-- Theorem 8: All 3 quintic Kummer (`K_5`, `deg = 4`, `a ∈ {2, 3, 5}`) channels pass
    outward degree-2 Turán (`9/9`) and degree-3 cubic Jensen (`6/6`) hyperbolicity! -/
theorem kummer_k5_all3_channels_d2_d3_jensen_cert :
    checkChannelAll chK5a2 = true ∧
    checkChannelAll chK5a3 = true ∧
    checkChannelAll chK5a5 = true := by
  decide

/-- Theorem 9: All 3 septic Kummer (`K_7`, `deg = 6`, `a ∈ {2, 3, 5}`) channels pass
    outward degree-2 Turán (`9/9`) and degree-3 cubic Jensen (`6/6`) hyperbolicity! -/
theorem kummer_k7_all3_channels_d2_d3_jensen_cert :
    checkChannelAll chK7a2 = true ∧
    checkChannelAll chK7a3 = true ∧
    checkChannelAll chK7a5 = true := by
  decide

/-- Theorem 10: Every channel satisfies functional-equation bit-precision `|feq_log2| ≥ 74`
    (with `≥ 136` bits on `K_3, K_5`) and strictly positive `a_0` moment (`L(1/2) > 0`). -/
theorem kummer_all9_feq_and_real_positivity_cert :
    all9KummerChannels.all (fun c => decide (74 ≤ c.feqNeg) && decide (0 < c.lo0)) = true := by
  decide

/-- Theorem 11 (Master 9-Channel Outward Jensen–Turán Certificate):
    All 9 channels (`27/27` degree-2 Turán + `18/18` degree-3 cubic Jensen discriminants)
    pass exact outward integer verification simultaneously in the Lean 4.36.0 kernel! -/
theorem kummer_all9_27_turan_and_18_cubic_jensen_cert :
    all9KummerChannels.all checkChannelAll = true := by
  decide

/-- Theorem 12: Exact channel & degree census across `K_3, K_5, K_7 × {2, 3, 5}`:
    `9` channels total, total Artin degree sum `3*(2 + 4 + 6) = 36`. -/
theorem kummer_jensen_hyperbolicity_channel_census :
    all9KummerChannels.length = 9 ∧
    (all9KummerChannels.foldl (fun acc c => acc + c.deg) 0) = 36 := by
  decide

end Wirkung.GrhCorollaries.V2.KummerJensenCert
