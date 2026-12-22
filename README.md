---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `grh-corollaries` — Unconditional Corollaries of GRH and Grand RH & Artin's Frobenius Layer (`v2.0.0`)

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.0.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25542651`](https://doi.org/10.5281/zenodo.25542651) (Concept DOI: [`10.5281/zenodo.25541905`](https://doi.org/10.5281/zenodo.25541905) | v1.0.0: [`10.5281/zenodo.25541906`](https://doi.org/10.5281/zenodo.25541906))  
**Completed Baseline Archives:** [`wirkung-research/grh`](https://github.com/wirkung-research/grh) v2.0.0 ([`10.5281/zenodo.25539634`](https://doi.org/10.5281/zenodo.25539634)) | [`wirkung-research/grand-rh`](https://github.com/wirkung-research/grand-rh) v1.0.0 ([`10.5281/zenodo.25540843`](https://doi.org/10.5281/zenodo.25540843))  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Papers (compiled PDFs):** [`Artin Frobenius v2.0.0`](paper/Wirkung_Artin_Frobenius_V2_2026.pdf) | [`GRH Corollaries v1.0.0`](paper/Wirkung_GRH_Corollaries_2026.pdf)  
**LaTeX & Markdown Mirrors:** [`v2 TeX`](paper/Wirkung_Artin_Frobenius_V2_2026.tex) / [`v2 MD`](paper/WIRKUNG_ARTIN_FROBENIUS_V2_2026.md) | [`v1 TeX`](paper/Wirkung_GRH_Corollaries_2026.tex) / [`v1 MD`](paper/WIRKUNG_GRH_COROLLARIES_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json) | [`MANIFEST.sha256`](MANIFEST.sha256)

---

## 1. Cumulative Results (`130/130` Lean Theorems, `96/96` SMT-LIB 2.6)

Across **`130/130` zero-choice Pure `Lean 4.36.0` `Init`-core theorems** (`10` modules: `68` v1 + `62` v2) and **`10` standalone `SMT-LIB 2.6` suites** (`96/96` `UNSAT` + `96/96` non-vacuity `SAT`: `48` v1 + `48` v2):

### v2.0.0 — Artin's Frobenius Layer (`62` Lean + `48` SMT2)
Attacking the sole residual `1/12` odd-prime non-power Kummer layer $K_q = \mathbb{Q}(\zeta_q, a^{1/q})$ ($G = F_{q(q-1)} = \mathbb{F}_q \rtimes \mathbb{F}_q^\times$, $N_c \cong D_q$):
1. **Monomial Induction & Atomic Cyclotomic Hecke-GRH Isolation (`GrhCorolV2FrobeniusMonomialCore.lean`, `14` thms):** Burnside/Mackey classification, factorization $\zeta_{K_q}(s) = \zeta_{\mathbb{Q}(\zeta_q)}(s) L_{\mathbb{Q}(\zeta_q)}(s, \psi)^{q-1}$, exact three-way atomic equivalence under `grh` v1.0.0, and exact order-$q$ CM asymmetry wall $\psi/\psi^c = \psi^2$ ($\gcd(2,q)=1$).
2. **Universal Odd-Prime Kummer Effective No-Siegel-Zero Theorem (`GrhCorolV2KummerSiegelZeroFreeCore.lean`, `14` thms):** Enabled by `grh` v1.0.0 cyclotomic GRH forcing multiplicity $\ge q - 1 \ge 2$ on any real zero $\beta \in (1/2, 1)$ of $\zeta_{K_q}(s)$: $1 - \beta \ge (2q-5)/(6 M_{K_q}) \ge 1/(12 q L)$ (eliminating Stark's $1/n!$ loss; exact $1/M_{K_5}$ at $q = 5$; $1/(10 M)$ at $q = 3$ via `grand-rh` v1.0.0) plus unconditional $\mathrm{Re}(s)=1$ / de la Vallée Poussin zero-free regions ($d_{\mathrm{den}} \le 20 M d_{\mathrm{num}}$).
3. **Unconditional Gupta–Murty / Heath-Brown Theorem & Partial Densities (`GrhCorolV2GuptaMurtyHeathBrownCore.lean`, `14` thms):** Constructive `3`-into-`2` pigeonhole, sublinear rank-`2` collision exponent $198/200 < 1$, at-most-two-prime-exceptions theorem, `C_2^3` triple-QNR alignment (`1/8`), and complete `{2, 3}` closure for $a = -27$.
4. **Outward `256`-Bit Jensen–Turán Hyperbolicity Across `K_3, K_5, K_7` (`GrhCorolV2KummerJensenCertCore.lean`, `12` thms; `GrhCorolV2MasterSynthesisCore.lean`, `8` thms):** Lean-kernel certified `9/9` Kummer Artin $L$-functions ($q \in \{3,5,7\}, a \in \{2,3,5\}$) across `27/27` degree-$2$ Turán and `18/18` degree-$3$ cubic Jensen inequalities.

### v1.0.0 — Classic GRH Corollaries (`68` Lean + `48` SMT2)
- Artin degree formula, universal $A(a) > 0$, $A(-27) = A(-3) = \frac{6}{5} C_{\mathrm{Artin}}$, `11`-family effective Chebotarev ($p_{\min} \le 1225(\log D_E + 1)^2$), sharp PNT-in-AP, Linnik, Ankeny, constructive deterministic Miller–Rabin ($a \le 2(\log n)^2$), Siegel-zero-free Gauss class-number sieves (`6,086/6,086` $|D| \le 10^4$), and ternary Goldbach $N^{1/18}$ power saving.

---

## 2. Clean-Room Verification Archive

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled AMS monographs (v2.0.0 + v1.0.0 PDFs), LaTeX sources, and Markdown mirrors. |
| [`proofs/`](proofs/) | `10` Zero-Choice Pure `Lean 4.36.0` `Init`-core modules (`130/130` theorems; `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) verified by `lean`, `leanchecker-paranoid`, `con-leche`, and `con-ron`. |
| [`smt2/`](smt2/) | `10` standalone `SMT-LIB 2.6` proof suites (`96/96` `UNSAT` + `96/96` non-vacuity `SAT`) replayed by `Z3 4.15.4` and `Bitwuzla 0.11.0`. |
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
@misc{foss2026artinfrobeniusv2,
  author       = {Foss, David Tom},
  title        = {Artin's Primitive Root {Frobenius} Layer (\texttt{grh-corollaries} v2.0.0): Monomial Induction, Atomic Cyclotomic {Hecke-GRH} Isolation, Universal Odd-Prime {Kummer} No-{Siegel}-Zero Bounds, Unconditional {Gupta--Murty--Heath-Brown} Closure, and Outward {Jensen--Tur\'an} Hyperbolicity},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25542651},
  url          = {https://doi.org/10.5281/zenodo.25542651}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
