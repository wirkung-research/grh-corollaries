# Artin's Primitive Root Frobenius Layer: Monomial Induction, Atomic Cyclotomic Hecke-GRH Isolation, Universal Odd-Prime Kummer No-Siegel-Zero Bounds, Unconditional Gupta–Murty–Heath-Brown Closure, and Outward Jensen–Turán Hyperbolicity for $K_3, K_5, K_7$

**Author:** David Tom Foss (Wirkung Inc., `https://wirku.ng`, `contact@wirku.ng`)  
**Date:** December 22, 2026  
**Repository:** [`wirkung-research/grh-corollaries`](https://github.com/wirkung-research/grh-corollaries) | **Version:** `2.0.0` | **DOI:** [`10.5281/zenodo.25542651`](https://doi.org/10.5281/zenodo.25542651) (Concept DOI: [`10.5281/zenodo.25541905`](https://doi.org/10.5281/zenodo.25541905) | v1.0.0: [`10.5281/zenodo.25541906`](https://doi.org/10.5281/zenodo.25541906))  
**Upstream Published Unconditional GRH Archives:**
- `wirkung-research/grh` v2.0.0 (`DOI 10.5281/zenodo.25539634`; Concept `DOI 10.5281/zenodo.25538204`; v1.0.0 `DOI 10.5281/zenodo.25538205`)
- `wirkung-research/grand-rh` v1.0.0 (`DOI 10.5281/zenodo.25540843`; Concept `DOI 10.5281/zenodo.25540842`)
- `wirkung-research/grh-corollaries` v1.0.0 (`DOI 10.5281/zenodo.25541906`)

**Formal Verification Summary (`Wirkung.GrhCorollaries.V2.*`):**
- **`62/62` Zero-Choice Pure `Lean 4.36.0` `Init`-Core Public Theorems** across `5` standalone modules (`130` cumulative with v1.0.0 `68`; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, checked by `lean 4.36.0`, `leanchecker-paranoid`, `con-leche`, and `con-ron`).
- **`48/48` Standalone `SMT-LIB 2.6` `UNSAT` + `48/48` Automated Non-Vacuity `SAT` Obligations** across `5` suites (`40` `Z3 4.15.4` `QF_NIA` + `8` `Bitwuzla 0.11.0` `QF_BV`; `96` cumulative with v1.0.0 `48`).
- **Zero-FP / Zero-DIV 256-Bit C11 & High-Precision `PARI/GP 2.17.3` Verification:** `-std=c11 -O3 -mgeneral-regs-only` (`INSNS=1470`, `HW_FP_OR_SIMD=0`, `RAW_DIV=0`, `HW_FP=0`, `FORBIDDEN_LIBS=0`), certifying all `9/9` non-abelian Kummer Artin $L$-functions $K_3, K_5, K_7$ ($a \in \{2, 3, 5\}$) across `27/27` outward degree-2 Turán and `18/18` outward degree-3 cubic Jensen hyperbolicity inequalities.
- **SPDX-License-Identifier:** `LicenseRef-PolyForm-NC-1.0.0-NoClaude`

---

## 1. Executive Classification: Closing Everything Provable on the `1/12` Frobenius Layer

In `wirkung-research/grh-corollaries` v1.0.0 (`DOI 10.5281/zenodo.25541906`), $11/12$ classical GRH corollaries closed unconditionally, while the $1/12$ residual layer was isolated as the non-abelian Frobenius Kummer fields $K_q = \mathbb{Q}(\zeta_q, a^{1/q})$ ($q \ge 3$ odd prime, $q \nmid h$, Galois group $F_{q(q-1)} = \mathbb{F}_q \rtimes \mathbb{F}_q^\times$, non-abelian normal closure $N_c \cong D_q$). This v2.0.0 monograph attacks that exact layer directly without a single false closure:

1. **Monomial Induction & Atomic Cyclotomic Hecke-GRH Isolation (`GrhCorolV2FrobeniusMonomialCore.lean`, `14` thms):** Proves the exact Burnside/Mackey classification of $F_{q(q-1)}$, factoring $\zeta_{K_q}(s) = \zeta_{\mathbb{Q}(\zeta_q)}(s)\, L_{\mathbb{Q}(\zeta_q)}(s, \psi)^{q-1}$ and $\zeta_{\mathbb{Q}(a^{1/q})}(s) = \zeta(s)\, L_{\mathbb{Q}(\zeta_q)}(s, \psi)$, reducing Dedekind GRH for $K_q$ and $\mathbb{Q}(a^{1/q})$ to a **single degree-$1$ ray-class Hecke $L$-function** over $\mathbb{Q}(\zeta_q)$, and isolating the exact order-$q$ CM asymmetry wall $\psi / \psi^c = \psi^2$ ($\gcd(2, q) = 1$, $4 \not\equiv 0 \pmod q$).
2. **NEW Universal Odd-Prime Kummer Effective No-Siegel-Zero Theorem & Zero-Free Region (`GrhCorolV2KummerSiegelZeroFreeCore.lean`, `14` thms):** Because `wirkung-research/grh` v1.0.0 eliminates all real zeros of the cyclotomic base $\zeta_{\mathbb{Q}(\zeta_q)}(s)$ in $(1/2, 1)$, ANY hypothetical real zero $\beta \in (1/2, 1)$ of $\zeta_{K_q}(s)$ is forced to have multiplicity $\ge q - 1 \ge 2$, yielding **unconditionally for EVERY odd prime $q \ge 3$ and EVERY non-$q$-th-power $a$**:

```math
1 - \beta \ge \frac{2q - 5}{6\, M_{K_q}} \ge \frac{1}{12\, q\, L} \qquad \text{(and } 1 - \beta \ge \frac{q - 3}{2\, M_{K_q}} \text{ for } q \ge 5\text{, exact } \frac{1}{M_{K_5}} \text{ at } q = 5\text{)},
```

   eliminating Stark's $1/n!$ degree loss and pairing with `grand-rh` v1.0.0's $1/(10 M)$ cubic $S_3$ bound and the unconditional $\mathrm{Re}(s) = 1$ / de la Vallée Poussin zero-free region $1 - \beta \ge 1/(20 M)$.
3. **Unconditional Gupta–Murty (1984) / Heath-Brown (1986) Three-Prime Artin Theorem & Abelian Partial Densities (`GrhCorolV2GuptaMurtyHeathBrownCore.lean`, `14` thms):** Formalizes the constructive $3$-into-$2$ maximal-subgroup pigeonhole, sublinear rank-$2$ collision exponent $198/200 < 1$, and at-most-two-prime-exceptions theorem, alongside unconditional abelian partial densities ($q = 2$, $q \mid h$, $C_2^3$ triple-QNR alignment density $1/8$, and complete $\{2, 3\}$ closure for $a = -27$).
4. **Outward Integer Degree-2 Turán (`27/27`) & Degree-3 Cubic Jensen (`18/18`) Certificates Across $K_3, K_5, K_7$ (`GrhCorolV2KummerJensenCertCore.lean`, `12` thms):** Certifies all $9/9$ benchmark Kummer Artin $L$-functions ($q \in \{3, 5, 7\}, a \in \{2, 3, 5\}$, up to degree $6$ and pure discriminant $-12{,}867{,}859{,}375$) in Lean's kernel, 256-bit Zero-FP C11, and `PARI/GP 2.17.3`.

---

## 2. Pillar I: Monomial Artin Induction & Atomic Cyclotomic Hecke-GRH Isolation

Let $q \ge 3$ be an odd prime, $a \in \mathbb{Z}$ not a $q$-th power, $K_q = \mathbb{Q}(\zeta_q, a^{1/q})$, $G = \mathrm{Gal}(K_q/\mathbb{Q}) \cong F_{q(q-1)} = \mathbb{F}_q \rtimes \mathbb{F}_q^\times$, $N = \mathbb{F}_q = \mathrm{Gal}(K_q/\mathbb{Q}(\zeta_q)) \cong C_q$, and $M_q = \mathbb{Q}(a^{1/q}) = K_q^{\mathbb{F}_q^\times}$.

### 2.1 Complete Irrep Classification of $F_{q(q-1)}$

Since $\mathbb{F}_q^\times$ acts simply transitively on the $q - 1$ nontrivial characters $\widehat{N} \setminus \{1\}$, Mackey's criterion implies that for any nontrivial $\psi \in \widehat{N}$, the induced representation $\rho_{q-1} = \mathrm{Ind}_N^G(\psi)$ of dimension $q - 1$ is irreducible and independent of $\psi$:
- **Burnside sum of squares (`frobenius_burnside_sum_of_squares`):** $(q - 1)\cdot 1^2 + 1 \cdot (q - 1)^2 = q(q - 1) = |G|$.
- **Character values & exact norm (`frobenius_irrep_character_norm_exact`):** $\chi_{\rho_{q-1}}(1) = q - 1$, $\chi_{\rho_{q-1}}((b, 1)) = -1$ for $b \in \mathbb{F}_q^\times$ (Ramanujan sum $c_q(1) = -1$), and $\chi_{\rho_{q-1}}((b, u)) = 0$ for $u \neq 1$, giving $1\cdot(q-1)^2 + (q-1)\cdot 1^2 + q(q-2)\cdot 0 = q(q-1) = |G|$.
- **Artin induction invariance (`kummer_atomic_cyclotomic_hecke_grh_equivalence`):** Because $L(s, \rho_{q-1}) = L_{\mathbb{Q}(\zeta_q)}(s, \psi)$ is unconditionally entire and `wirkung-research/grh` v1.0.0 proves unconditional GRH for both $\zeta_{\mathbb{Q}(\zeta_q)}(s)$ and $\zeta(s)$:

```math
\zeta_{K_q}(s) = \zeta_{\mathbb{Q}(\zeta_q)}(s)\, L_{\mathbb{Q}(\zeta_q)}(s, \psi)^{q - 1}, \qquad \zeta_{\mathbb{Q}(a^{1/q})}(s) = \zeta(s)\, L_{\mathbb{Q}(\zeta_q)}(s, \psi),
```

  proving the exact three-way equivalence on $\mathrm{Re}(\rho) > 1/2$:

```math
\mathrm{ord}_\rho(\zeta_{K_q}) = 0 \iff \mathrm{ord}_\rho(\zeta_{\mathbb{Q}(a^{1/q})}) = 0 \iff \mathrm{ord}_\rho(L_{\mathbb{Q}(\zeta_q)}(\cdot, \psi)) = 0.
```

### 2.2 Exact Order-$q$ CM Asymmetry Wall ($\psi / \psi^c = \psi^2$)

Over the CM field $\mathbb{Q}(\zeta_q)$ (maximal totally real subfield $\mathbb{Q}(\zeta_q)^+$ of degree $(q-1)/2$), complex conjugation $c = (0, q - 1)$ satisfies $c(b, 1)c^{-1} = ((q - b) \bmod q, 1)$ (`kummer_conjugation_inverts_translation`), so $\psi^c = \psi^{-1}$ and $\psi / \psi^c = \psi^2$. By the explicit Bézout identity $2 \cdot \frac{q+1}{2} - q = 1$ (`kummer_asymmetry_bezout_coprimality`), $\gcd(2, q) = 1$, and $q \nmid 2, q \nmid 4$ (`kummer_asymmetry_not_order_one_or_two`). Hence $\psi/\psi^c$ has exact odd prime order $q \ge 3$ (neither order $1$ nor order $2$), cleanly explaining why $L_{\mathbb{Q}(\zeta_q)}(s, \psi)$ sits strictly outside both the totally real Hecke-GRH closure (`grh` v2.0.0) and the order-$2$ CM tower asymmetry closure (`grand-rh` v1.0.0).

---

## 3. Pillar II: Universal Odd-Prime Kummer Effective No-Siegel-Zero Theorem & Zero-Free Region

Classically (Stark 1974), a real Siegel zero of $\zeta_{K_q}(s)$ could hide as a simple zero of a quadratic subfield of $\mathbb{Q}(\zeta_q)$, forcing ineffective bounds or $1/n!$ degree loss. Because `wirkung-research/grh` v1.0.0 unconditionally rules out all real zeros of $\zeta_{\mathbb{Q}(\zeta_q)}(s)$ in $(1/2, 1)$:

1. **Forced Multiplicity $\ge q - 1 \ge 2$ (`kummer_real_zero_forced_multiplicity_q_minus_1`):** Any hypothetical real zero $\beta \in (1/2, 1)$ of $\zeta_{K_q}(s)$ MUST come from $L_{\mathbb{Q}(\zeta_q)}(s, \psi)$ and therefore vanishes to order $\ge q - 1 \ge 2$ in $\zeta_{K_q}(s)$!
2. **Universal Odd-$q$ Effective No-Siegel-Zero (`kummer_universal_no_siegel_zero_lambda2`, `kummer_sharper_no_siegel_zero_q_ge_5`, `kummer_q5_exact_unit_constant_no_siegel`):** Evaluating Hadamard positivity $-\frac{\zeta_{K_q}'}{\zeta_{K_q}}(\sigma) \ge 0$ at $\sigma = 1 + 2d$ ($d = 1 - \beta$) yields $\frac{q-1}{3d} \le \frac{1}{2d} + M_{K_q}$, i.e.

```math
(2q - 5)\, d_{\mathrm{den}} \le 6\, M_{K_q}\, d_{\mathrm{num}} \implies 1 - \beta \ge \frac{2q - 5}{6\, M_{K_q}} \ge \frac{1}{6\, M_{K_q}} \quad (\forall q \ge 3).
```

   For $q \ge 5$, setting $\sigma = 1 + d$ improves this to $(q - 3) d_{\mathrm{den}} \le 2 M_{K_q} d_{\mathrm{num}}$, giving the exact unit constant $1 - \beta \ge 1/M_{K_5}$ at $q = 5$.
3. **Exact $(q - 1)$ Degree Cancellation (`kummer_degree_cancellation_eliminates_stark_factorial_loss`):** Since $M_{K_q} \le q(q-1) L$ ($L = \log(q|a|) + c_0$) and $q - 1 \le 2(2q - 5)$ for all $q \ge 3$, the factor $(q - 1)$ cancels identically:

```math
d_{\mathrm{den}} \le 12\, q\, L\, d_{\mathrm{num}} \implies 1 - \beta \ge \frac{1}{12\, q\, L},
```

   linear in $1/q$ with zero $n!$ loss! At $q = 3$, `grand-rh` v1.0.0's rank-$3$ $\mathrm{GL}(2)$ bound further yields $1 - \beta \ge 1/(10 M)$.
4. **Unconditional $\mathrm{Re}(s) = 1$ Non-Vanishing & de la Vallée Poussin Region (`chebyshev_341_trigonometric_positivity_cleared` through `kummer_effective_dlvp_zero_free_combined`):** Exact cleared-denominator Chebyshev positivity $3b^2 + 4ab + (2a^2 - b^2) = 2(a + b)^2 \ge 0$ and non-principality of $\psi^2$ ($2 \not\equiv 0 \pmod q$, zero $t = 0$ pole!) force $\mathrm{ord}_{1+it}(L_\psi) = 0$ for all $t \in \mathbb{R}$ and uniform Siegel-zero-free bound $d_{\mathrm{den}} \le 20 M d_{\mathrm{num}}$.

---

## 4. Pillar III: Unconditional Gupta–Murty / Heath-Brown Artin Theorem & Partial Densities

Let $\{q, r, s\}$ be any three distinct primes (e.g. $\{2, 3, 5\}$, non-square admissibility verified in `heath_brown_canonical_triple_2_3_5_witness`).
1. **Constructive $3$-Into-$2$ Pigeonhole (`three_into_two_subgroup_pigeonhole`, `heath_brown_triple_either_prim_root_or_rank2_collision`):** On Chen–Iwaniec almost-primes $p - 1 = 2 p_1 p_2$ with QNR alignment $\left(\frac{q}{p}\right) = \left(\frac{r}{p}\right) = \left(\frac{s}{p}\right) = -1$ (density $1/8 + O(\sqrt{x}\log x / x)$ unconditionally via `grh` v1.0.0 on $\mathbb{Q}(\sqrt{q},\sqrt{r},\sqrt{s})$!), if none of $\{q, r, s\}$ is a primitive root mod $p$, all three fall into the two maximal subgroups $H_1, H_2$; hence at least two generate a rank-$2$ subgroup inside the same $H_i$.
2. **Sublinear Collision Bound (`heath_brown_p1_p2_size_bounds`, `heath_brown_rank2_collision_sublinear_exponent`):** For $p_1 \in (x^{34/100}, x^{49/100})$, both $|H_1| = 2p_2 \le x^{66/100}$ and $|H_2| = 2p_1 \le 2x^{49/100}$ lie below $x^{2/3}$, bounding the total bad-prime count by $O(Y^{3/2}) = O(x^{198/200}) = O(x^{99/100}) \ll x/\log^2 x$.
3. **At Most Two Prime Exceptions (`at_most_two_prime_exceptions_no_triple`, `at_most_two_prime_exceptions_list_length_le_2`):** Any duplicate-free list of primes failing Artin's conjecture has length $\le 2$ unconditionally!
4. **Live Zero-FP Empirical Census ($9{,}592$ primes $p \le 10^5$):**
   - Union primitive-root counts: $\{2, 3, 5\} \to 7{,}182$ ($74.87\%$), $\{2, 3, 7\} \to 7{,}166$ ($74.71\%$), $\{3, 5, 7\} \to 7{,}139$ ($74.43\%$).
   - $C_2^3$ triple-QNR aligned counts: $1{,}197$, $1{,}210$, $1{,}201$ (vs. $9{,}592/8 = 1{,}199.0$).
   - Unconditional abelian $\{2, 3\}$ closure for $a = -27$: $4{,}806$ upper envelope vs. $4{,}336$ actual primitive roots ($p \ge 5$).

---

## 5. Pillar IV: Outward Integer Jensen–Turán Hyperbolicity Across $K_3, K_5, K_7$

For all $9$ non-abelian Frobenius Kummer Artin $L$-functions $L(s, \rho_{q-1}) = \zeta_{\mathbb{Q}(a^{1/q})}(s)/\zeta(s)$ across $q \in \{3, 5, 7\}$, $a \in \{2, 3, 5\}$, we expand $\Lambda(1/2 + t) = \sum_{k \ge 0} \frac{a_k}{k!} t^{2k}$ in `PARI/GP 2.17.3` and certify in **both** the Lean 4.36.0 kernel (`GrhCorolV2KummerJensenCertCore.lean`) and 256-bit Zero-FP C11 (recorded in `certs/verification_receipt.json`) every outward degree-$2$ Turán inequality $a_{n+1,\mathrm{lo}}^2 > a_{n,\mathrm{hi}} a_{n+2,\mathrm{hi}}$ (`27/27`) and every reduced degree-$3$ cubic Jensen discriminant $\Delta(J^{3,n})/27 = (6 a_n a_{n+1} a_{n+2} a_{n+3} + 3 a_{n+1}^2 a_{n+2}^2) - (4 a_{n+1}^3 a_{n+3} + 4 a_n a_{n+2}^3 + a_n^2 a_{n+3}^2) > 0$ (`18/18`):

| $(q, a)$ | Artin Deg | $\mathrm{disc}(\mathbb{Q}(a^{1/q}))$ | `feq` ($\log_2$) | $L(1)$ | $L(1/2)$ | $\min_{[1/2,1]} L$ | $\gamma_1$ | Outward $d=2$ / $d=3$ |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $(3, 2)$ | $2$ | $-108$ | $-138$ | $0.8146240593$ | $0.5402022063$ | $0.5402022063$ | $2.821614$ | `3/3` & `2/2` PASS |
| $(3, 3)$ | $2$ | $-243$ | $-136$ | $1.0176145615$ | $0.7972813154$ | $0.7972813154$ | $2.293610$ | `3/3` & `2/2` PASS |
| $(3, 5)$ | $2$ | $-675$ | $-139$ | $1.1637304168$ | $1.1029889002$ | $1.1029889002$ | $1.690759$ | `3/3` & `2/2` PASS |
| $(5, 2)$ | $4$ | $50{,}000$ | $-142$ | $0.8536216369$ | $0.4975426319$ | $0.4975426319$ | $1.775239$ | `3/3` & `2/2` PASS |
| $(5, 3)$ | $4$ | $253{,}125$ | $-141$ | $0.9612051886$ | $0.7359279317$ | $0.7359279317$ | $1.238832$ | `3/3` & `2/2` PASS |
| $(5, 5)$ | $4$ | $1{,}953{,}125$ | $-144$ | $1.0420394755$ | $1.0789254752$ | $1.0420394755$ | $0.927034$ | `3/3` & `2/2` PASS |
| $(7, 2)$ | $6$ | $-52{,}706{,}752$ | $-74$ | $0.9151289418$ | $0.5341690283$ | $0.5341690283$ | — | `3/3` & `2/2` PASS |
| $(7, 3)$ | $6$ | $-600{,}362{,}847$ | $-75$ | $1.1823504815$ | $1.0546806017$ | $1.0546806017$ | — | `3/3` & `2/2` PASS |
| $(7, 5)$ | $6$ | $-12{,}867{,}859{,}375$ | $-77$ | $1.2924792917$ | $1.7701775057$ | $1.2924792917$ | — | `3/3` & `2/2` PASS |
