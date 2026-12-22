---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `grh-corollaries` — Unconditional Century-Old Corollaries of the Generalized and Grand Riemann Hypotheses

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `1.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25541906`](https://doi.org/10.5281/zenodo.25541906)  
**Completed Baseline Archives:** [`wirkung-research/grh`](https://github.com/wirkung-research/grh) v2.0.0 ([`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634)) | [`wirkung-research/grand-rh`](https://github.com/wirkung-research/grand-rh) v1.0.0 ([`10.5281/zenodo.25540843`](https://doi.org/10.5281/zenodo.25540843))  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Paper (compiled PDF):** [`paper/Wirkung_GRH_Corollaries_2026.pdf`](paper/Wirkung_GRH_Corollaries_2026.pdf)  
**LaTeX Source & Markdown Mirror:** [`paper/Wirkung_GRH_Corollaries_2026.tex`](paper/Wirkung_GRH_Corollaries_2026.tex) | [`paper/WIRKUNG_GRH_COROLLARIES_2026.md`](paper/WIRKUNG_GRH_COROLLARIES_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Main Theorems

Across **`68/68` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`5` modules, `58,922` kernel declarations) and **`5` standalone `SMT-LIB 2.6` suites** (`48/48` `UNSAT` + `48/48` non-vacuity `SAT`), this clean-room archive establishes the classical analytic and algorithmic number theory consequences of David Tom Foss's published unconditional Dirichlet GRH, totally real ray-class Hecke GRH, and abelian-$N_c$ Dedekind GRH proofs (`11/12` provenance ledger entries unconditional direct; `1/12` exact unconditional reduction):

1. **Artin's Primitive Root Conjecture (1927, via Hooley 1967; `GrhCorolArtinPrimitiveRootCore.lean`, `15` thms):** Exact Kummer degree formula ($n(k)\gcd(k,h)\epsilon(k) = k\varphi(k)$) including $a_1 \equiv 1 \pmod 4$ entanglement, universal strict positivity $A(a) > 0$ ($\ge 2/3$ when $\mu(|a_1|) = +1$; $C_{\mathrm{Artin}} \in (0.362, 0.379)$), exact cube-automorphism invariance $A(-27) = A(-3) = \frac{6}{5} C_{\mathrm{Artin}}$ ($N_{-3}(10^5) = N_{-27}(10^5) = 4{,}337$), Hooley four-range error-term reduction, and exact non-abelian Frobenius classification ($K_q$ for odd $q \nmid h$ is totally complex $F_{q(q-1)}$ with non-abelian $N_c \cong D_q$, $|[N_c, N_c]| = q \ge 3$).
2. **Effective Chebotarev Density Across 11 Unconditional Galois Families (`GrhCorolEffectiveChebotarevCore.lean`, `15` thms):** Deuring cyclic reduction without Artin holomorphy, sharp cubic Weil-kernel inequality $9(T+1)(T+9)(T+25) \ge 25(T+9)^2$ ($\frac{2}{|\rho(\rho+1)(\rho+2)|} \le \frac{8}{5}\mathrm{Re}\frac{1}{2-\rho}$), explicit least prime $p_{\min}(C, E/\mathbb{Q}) \le 1225(\log D_E + 1)^2$, and `11`-family unconditional census ($C_n, D_4, Q_8, A_4$, real and complex $S_4, 2T, 2O$, totally real $A_5/S_5/S_n$, $\mathrm{SL}_2(\mathbb{F}_q)/Q_{2^n}/\mathrm{Dic}_m$, $\mathrm{AGL}_3(\mathbb{F}_2)$).
3. **Sharp PNT-in-AP, Effective Linnik, Ankeny QNR, & Deterministic Miller–Rabin (`GrhCorolPntLinnikPrimalityCore.lean`, `15` thms):** Unconditional $\psi(x; q, a) = x/\varphi(q) + O(\sqrt{x}\log(qx)\log x)$, effective Linnik ($p(a,q) \le 361(\varphi(q)\log q)^2$ self-contained; Bach–Sorenson $2(\varphi(q)\log q)^2$ for $q \ge 3$; LLS $(\varphi(q)\log q)^2$ for $q \ge 4$), Ankeny $n_p \le 2(\log p)^2$ (`9,591/9,591` odd primes $\le 10^5$, `0` violations), and constructive Miller–Rabin proper-subgroup theorem proving unconditional deterministic primality with witness bound $a_{\min}(n) \le 2(\log n)^2$ (`40,408/40,408` odd composites $\le 10^5$ + `9/9` Carmichaels up to $3.41 \times 10^{14}$, `0` violations).
4. **Siegel-Zero-Free Gauss Class-Number Sieve & Ternary Goldbach (`GrhCorolClassNumberGoldbachCore.lean`, `14` thms; `GrhCorolMasterSynthesisCore.lean`, `9` thms):** Effective Littlewood $L(1,\chi)$ bounds verified across all `6,086` fundamental discriminants $|D| \le 10^4$ (`0` mismatches), imaginary/real quadratic and CM relative class-number sieves, and ternary Goldbach $\mathfrak{S}_3(N) > 127/100$ with Vinogradov–GRH $Q = N^{1/9}$ power saving ($O(N^{35/18}(\log N)^5)$, `4,997/4,997` odd $7 \le N \le 10^4$, `0` failures).

---

## 2. Clean-Room Verification Archive

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled AMS monograph (`Wirkung_GRH_Corollaries_2026.pdf`), AMS LaTeX source (`7` classical references), and Markdown mirror. |
| [`proofs/`](proofs/) | `5` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (`68/68` theorems; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `5` standalone `SMT-LIB 2.6` proof suites (`48/48` `UNSAT` + `48/48` non-vacuity `SAT`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
| [`certs/`](certs/) | Clean zero-float verification receipt (`verification_receipt.json`, `engine_files_in_repo === 0`). |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`MANIFEST.sha256`](MANIFEST.sha256) | Zero-Python replay script and SHA-256 inventory. |

---

## 3. Independent Replay

```sh
./verify_all.sh
```

---

## 4. Citation

```bibtex
@misc{foss2026grhcorollaries,
  author       = {Foss, David Tom},
  title        = {Unconditional Century-Old Corollaries of the Generalized and Grand Riemann Hypotheses: {Artin}'s Primitive Root Reduction, 11-Family Effective {Chebotarev}, {Linnik}, {Ankeny}, Deterministic {Miller--Rabin}, {Gauss} Class-Number Sieve, and Ternary {Goldbach}},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25541906},
  url          = {https://doi.org/10.5281/zenodo.25541906}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
