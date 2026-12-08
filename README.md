# Breaking the `0.700` Kuramoto Synchronization Barrier (`μ_c <= μ_g <= 0.699`)

[![CI](https://github.com/ivan-fr/kuramoto-sync-0699/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/kuramoto-sync-0699/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24972275.svg)](https://doi.org/10.5281/zenodo.24972275)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.00800-purple.svg)](https://hexagonmath.org/2612.00800)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Historic World Record (Verified in Pure-Kernel Lean 4.36.0):** For every finite simple graph $G = (V, E)$ on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \frac{699}{1000}(n - 1)$ (more generally, $\deg_G(v) + 1 \ge \frac{699}{1000}\,n$ for all $v \in V$):

1. **Static Global Synchronization ($\mu_c \le 0.699 < 0.700$, 100% Unconditional):** Full synchronization ($\cos(\theta_u - \theta_v) = 1$ for all $u, v \in V$) is the **unique local minimum** of the homogeneous Kuramoto energy $E_G(\theta) = \sum_{\{u,v\} \in E}(1 - \cos(\theta_u - \theta_v))$. Every *flat equilibrium* ($\nabla E_G(\theta) = 0$, $\nabla^2 E_G(\theta) \succeq 0$) is a square state ($D_4(\theta) = 0$), and every equilibrium with $D_4(\theta) > 0$ is an ordinary strict saddle.
2. **Dynamical Almost-Global Synchronization ($\mu_g \le 0.699 < 0.700$, Modulo Only Classical Łojasiewicz 1963 & Fenichel 1971):** Lebesgue-almost every initial phase configuration $\theta_0 \in \mathbb{R}^V$ converges under the Kuramoto gradient flow $\dot\theta = -\nabla E_G(\theta)$ to a globally synchronized equilibrium — shattering the $\frac{7}{10}$ transverse spectral-gap wall (including the $10k$-vertex disconnected-corner $1$D saddle family $G_{10k}$) via a generalized $d \in \{3, 4, 5\}$ disconnected-corner center-manifold theory valid all the way down to $\mu > \frac{11}{16} = 0.6875$.

Together with O'Keeffe's $S_7$ lower bound $\mu_0 = 0.6929077\ldots$ (`arXiv:2610.21271`), this breaks the legendary $0.700$ barrier for **both** thresholds and narrows them to
$$0.6929077\ldots \;\le\; \mu_c \;\le\; \mu_g \;\le\; \frac{699}{1000} \;=\; 0.699 \;<\; 0.700,$$
an open window of width **$0.00609$** — a **$74.7\%$ gap reduction** over O'Keeffe's $0.717$ bound (`arXiv:2611.40684`, `arXiv:2612.02130`) and a **$33.0\%$ gap reduction** over our previous $0.702$ record ([`ivan-fr/kuramoto-sync-0702`](https://github.com/ivan-fr/kuramoto-sync-0702), Zenodo `10.5281/zenodo.24942826`, HexagonMath `hexagon:2612.00700`).

## Exact Scope of Formal Verification (Lean 4.36.0 — 18 Audited Theorems)

Every theorem uses pure kernel checking (`decide +kernel`) with zero `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or custom axioms — strictly `[propext, Classical.choice, Quot.sound]` across all 18 audited theorems in `lean/CheckAxioms.lean`:

| Result | Lean 4 Theorem(s) | Status |
|---|---|---|
| Static bound $\mu_c \le 0.699 < 0.700$ | `kuramoto_global_sync_699`, `kuramoto_global_sync_699_plus_one` | **Unconditional (Lean 4.36.0)** |
| Linearly stable macrostate $\implies D_4 = 0$ | `macrostate_sync_699` | **Unconditional (Lean 4.36.0)** |
| Far Region $D_4 \in [\frac{1}{2500000}, 1]$ impossible (141 leaves, 26 strips) | `FarCover.far_region_impossible_699` | **Unconditional (Lean 4.36.0)** |
| Near Region $D_4 \in (0, \frac{1}{2500000}]$ impossible (6 cases, 407,947 boxes) | `NearCover.near_region_impossible_699` | **Unconditional (Lean 4.36.0)** |
| Square states ($D_4 = 0$, $\mu > \frac{1}{2}$) are synchronized at local minima | `SquareStates.square_states_sync` | **Unconditional (Lean 4.36.0)** |
| Flat equilibrium $\implies D_4 = 0$; $D_4 > 0 \implies$ strict saddle | `flat_eq_D4_zero_699`, `flat_eq_D4_zero_699_plus_one`, `equilibrium_D4_pos_is_strict_saddle_699` | **Unconditional (Lean 4.36.0)** |
| Strict-saddle stable basin has Lebesgue measure zero | `StrictSaddleNull.strict_saddle_basin_measure_zero` | **Unconditional (Lean 4.36.0)** |
| Disconnected-corner decomposition ($u > \frac{11}{16}$, $k_0, k_2 \in \{1, 2\}$, $\lambda_\perp > 0$) | `SquareComponents.flat_square_state_component_structure`, `unsync_flat_eq_component_dynamics_699` | **Unconditional (Lean 4.36.0)** |
| Quadric-cubic blow-up & null-cone saddle nullity ($d \in \{3, 4, 5\}$) | `QuadricCubicSaddle.quadric_cubic_saddle_null_basin`, `CenterShadowing699.reduced_center_field_blowUp_gen` | **Unconditional (Lean 4.36.0)** |
| Dynamical bound $\mu_g \le 0.699 < 0.700$ on `KuramotoODE.kuramotoFlow` | `kuramoto_almost_global_sync_699`, `kuramoto_almost_global_sync_699_plus_one`, `CenterShadowing699.flat_square_class_basin_null_gen` | **Lean 4.36.0 (modulo only Łojasiewicz 1963 & Fenichel 1971)** |
| Companion $S_7$ algebraic enclosure $\mu_0 \in (0.692907706, 0.692907707)$ | `s7_threshold_enclosure_699` | **Unconditional (Lean 4.36.0)** |

## Five Breakthrough Innovations

1. **All-Localizer Coupling (`use_all_loc`) + Fine $|\rho_1|$ Splitting:** Coupling edge, complement, Hessian, degree, and diagonal blocks with all six active order-parameter localizers (`dLo`, `dHi`, `h1`, `l1`, `lin`, `h2`) eliminates the $2\times$ convex-mixture obstruction that previously blocked $\mu \le 0.700$.
2. **Sparse Seventh-Harmonic Tier `sp7_H9_allloc`:** On the top-left corner $D_4 \in [0.9, 1.0]$, $|\rho_1| \in [0, 0.05]$, activating $\mathcal{S}_m = \{-7, -5, \dots, 5, 7\}$ with $H = 9$ defeats the $7$-gon chimera in a single leaf (Leaf 138).
3. **Exact Shared-Dyadic $2^{-52}$ Rounding:** Certifies all **141 Far-Region Farkas leaves** (26 at `45478`, 23 at `57588_allloc`, 91 at `sp8_H9_allloc`, 1 at `sp7_H9_allloc`) across 26 atomic $D_4$-strips on $[\frac{1}{2500000}, 1] \times [0, \frac{301}{1000}]$ with worst normalized margin **$-8.3226 \times 10^{-15} < 0$**.
4. **6-Case Rational Pythagorean Rhombus + `E_4cut` at $\Delta = 4 \times 10^{-7}$:** Certifies the Near Region $D_4 \in (0, \frac{1}{2500000}]$ with $h = \frac{6}{125}$, $k = \frac{7}{5}$ across **18,773 Main 3D boxes** (8,057 pruned directly by `E_4cut`) and **389,174 Stray 2D boxes (407,947 boxes total)** with worst AM--GM absorption **$1.1363\times > 1$**, reusing `NearBase.lean`, `NearMain.lean`, `NearStray.lean`, and `NearChecker.lean` **bit-for-bit identically** from `kuramoto-sync-0702`.
5. **Generalized Disconnected-Corner Dynamical Engine ($u > \frac{11}{16} = 0.6875$):** Decomposes split square corners into $k_0, k_2 \in \{1, 2\}$ connected components (`SquareComponents.lean`), restores a strictly positive transverse spectral gap $\lambda_\perp > 0$, reduces center dynamics modulo global shift to the $d$-dimensional ($d \in \{3, 4, 5\}$) quadric-cubic potential $P(x_0, y) = x_0 Q(y)$ (`QuadricCubicSpec.lean`, `QuadricCubicFlow.lean`), proves normal-hyperbolic cone expansion along the entire continuous null-cone critical manifold $Z = \{x_0 = 0, Q(y) = 0\}$ (`QuadricCubicSaddle.lean`), and pulls back measure zero through Fenichel's fibration (`CenterShadowing699.lean`).

## Repository Structure

- `lean/KuramotoSync/` — Pure-kernel Lean 4.36.0 + Mathlib formalization:
  - Core & dynamical foundation modules (bit-for-bit identical to `kuramoto-sync-0702`): `TrigBounds.lean`, `Macrostate.lean`, `OrderBounds.lean`, `LowerBound.lean`, `SquareStates.lean`, `NearChecker.lean`, `NearBase.lean`, `NearMain.lean`, `NearStray.lean`, `GlobalDynamics.lean`, `KuramotoODE.lean`, `StrictSaddleNull.lean`
  - Minimal `LocKind` localized-block extension: `FarRelaxation.lean`
  - Generalized $d \in \{3, 4, 5\}$ disconnected-corner dynamical engine: `SquareComponents.lean`, `QuadricCubicSpec.lean`, `QuadricCubicFlow.lean`, `QuadricCubicSaddle.lean`, `CenterShadowing699.lean`
  - Sharded certificates: `CertFar/Far01.lean`..`Far36.lean` + `FarCover.lean`; `CertNear/Params.lean`, `CertNear/Shard01.lean`..`Shard36.lean`, `CertNear/Cases.lean` + `NearCover.lean`
  - Entrypoints: `MainTheorem.lean`, `KuramotoSync.lean`, `CheckAxioms.lean`
- `verifier/` — Standalone stdlib-only Python 3.12 exact `fractions.Fraction` verifier (`verify_699.py`, zero floats in any check, zero external dependencies), gzip-compressed exact JSON certificates (`far_cover_699.json.gz`, `near_cert_699.json.gz`), and `SHA256SUMS`.
- `paper/` — Pure 7-bit ASCII LaTeX preprint (`main.tex`) and compiled PDF ([`paper/main.pdf`](paper/main.pdf)).

## Verification

### 1. Independent Stdlib-Only Exact Rational Verifier (~90 seconds)

```bash
sha256sum -c verifier/SHA256SUMS
python3 verifier/verify_699.py
```

### 2. Lean 4.36.0 Pure-Kernel Build & Strict Axiom Audit (18 Audited Theorems)

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## Author & Acknowledgments

- **Ivan Besevic** — Independent Researcher (`b.ivan.fr@gmail.com`, ORCID: `0009-0004-4124-1465`)
- The author acknowledges **Google Gemini Neon** for computational and formalization assistance.

## License

MIT License (see `LICENSE`).
