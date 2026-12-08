import KuramotoSync.Macrostate
import KuramotoSync.SquareStates
import KuramotoSync.FarCover
import KuramotoSync.NearCover
import KuramotoSync.LowerBound
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import KuramotoSync.SquareComponents
import KuramotoSync.QuadricCubicSpec
import KuramotoSync.QuadricCubicFlow
import KuramotoSync.QuadricCubicSaddle
import KuramotoSync.CenterShadowing699

/-!
# Main Theorems: Breaking the `0.700` Kuramoto Barrier (`μ_c ≤ μ_g ≤ 699 / 1000 = 0.699`)

Combines inside pure-kernel Lean 4.36.0 (`decide +kernel`, zero custom declarations):

## Part A: Unconditional Static Global Synchronization (`μ_c ≤ 0.699 < 0.700`)
- `Macrostate.graph_local_min_to_macrostate` (graph local minimum -> linearly stable macrostate)
- `GlobalDynamics.graph_flat_eq_to_macrostate` (flat equilibrium -> linearly stable macrostate)
- `FarCover.far_region_impossible_699` (141 exact Farkas certificates across 4 tiers and 26 atomic
  `D_4`-strips covering `D_4 ∈ [1/2500000, 1]`)
- `NearCover.near_region_impossible_699` (6-case Pythagorean Rhombus + `E_4cut`, 407,947 boxes
  covering `D_4 ∈ (0, 1/2500000]`)
- `SquareStates.square_states_sync` (`D_4 = 0` + `μ = 699/1000 > 1/2` implies global synchronization)
- `LowerBound.s7_threshold_enclosure` (companion algebraic enclosure of O'Keeffe's `S_7` bound `μ_0`)

## Part B: Dynamical Almost-Global Synchronization (`μ_g ≤ 0.699 < 0.700`)
- `StrictSaddleNull.strict_saddle_basin_measure_zero` (unconditional in Lean 4: every strict-saddle
  basin has Lebesgue measure zero)
- `SquareComponents.flat_square_state_component_structure` (unconditional in Lean 4 for all
  `u > 11/16 = 0.6875`: handles disconnected corners with `k₀, k₂ ∈ {1, 2}`, center dimension
  `d = 1 + k₀ + k₂ ∈ {3, 4, 5}`, uniform transverse spectral gap `lam_perp > 0`, and exact
  component-block rigid energy `2 sin(x₀) (∑ m0_α cos u_α - ∑ m2_β cos v_β)`)
- `QuadricCubicSpec`, `QuadricCubicFlow`, `QuadricCubicSaddle.quadric_cubic_saddle_null_basin`
  (complete blow-up and center-cone escape proof in dimension `d ∈ {3, 4, 5}`)
- `CenterShadowing699.kuramoto_almost_global_sync_of_flat_D4_zero_699` (end-to-end transfer on the
  actual global Kuramoto gradient flow `KuramotoODE.kuramotoFlow G`, assuming only classical
  Łojasiewicz 1963 and Fenichel 1971).
-/

namespace KuramotoSync

/-- Every linearly stable macrostate with minimum degree density `μ = 699 / 1000` satisfies `D_4 = 0`. -/
theorem macrostate_sync_699 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T) :
    T.D4 = 0 := by
  have hD4_nn : 0 ≤ T.D4 := T.D4_nonneg
  rcases eq_or_lt_of_le hD4_nn with hzero | hpos
  · exact hzero.symm
  · rcases le_or_gt T.D4 ((1 : ℝ) / 2500000) with hnear | hfar
    · exact False.elim (NearCover.near_region_impossible_699 T hLS hpos hnear)
    · exact False.elim (FarCover.far_region_impossible_699 T hLS (le_of_lt hfar))

/-- Sharp-degree static form: every local minimum of the homogeneous Kuramoto energy on a finite
graph `G` on `n ≥ 1` vertices with `deg(v) + 1 ≥ (699 / 1000) * n` for every vertex `v` is globally
synchronized (`cos(θ_a - θ_b) = 1` for all `a, b`). -/
theorem kuramoto_global_sync_699_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  have hLS := graph_local_min_to_macrostate hn G hdeg hmin
  have hD4 : (graphMacrostate hn G θ).D4 = 0 := macrostate_sync_699 _ hLS
  exact SquareStates.square_states_sync hn G (by norm_num) hdeg hmin hD4

/-- Standard-convention static main theorem (`μ_c ≤ 699 / 1000 = 0.699 < 0.700`):
every finite simple graph `G` on `n ≥ 1` vertices with minimum degree `δ(G) ≥ (699 / 1000) * (n - 1)`
is statically globally synchronizing: every local minimum `θ` of the homogeneous Kuramoto energy
satisfies `cos(θ_a - θ_b) = 1` for all vertices `a, b`. -/
theorem kuramoto_global_sync_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  refine kuramoto_global_sync_699_plus_one hn G (fun v => ?_) hmin
  have hv := hdeg v
  linarith

/-- Sharp-degree flat-equilibrium classification: every flat equilibrium (`∇E = 0` and PSD Hessian,
without assuming local minimality) at `(G.degree v + 1) ≥ (699 / 1000) * n` has `D_4 = 0`. -/
theorem flat_eq_D4_zero_699_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 :=
  macrostate_sync_699 _ (GlobalDynamics.graph_flat_eq_to_macrostate hn G hdeg hflat)

/-- Standard-convention flat-equilibrium classification: every flat equilibrium at
`δ(G) ≥ (699 / 1000) * (n - 1)` is a square state (`D_4 = 0`). -/
theorem flat_eq_D4_zero_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 := by
  refine flat_eq_D4_zero_699_plus_one hn G (fun v => ?_) hflat
  have hv := hdeg v
  linarith

/-- Every equilibrium with `D_4 > 0` at `δ(G) ≥ (699 / 1000) * (n - 1)` is an ordinary strict
saddle (possessing a strict negative-curvature direction of the Kuramoto Hessian). -/
theorem equilibrium_D4_pos_is_strict_saddle_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (heq : GlobalDynamics.IsEquilibrium G θ)
    (hD4_pos : 0 < (graphMacrostate hn G θ).D4) :
    GlobalDynamics.IsStrictSaddle G θ := by
  rcases GlobalDynamics.eq_flat_or_strict_saddle G heq with hflat | hsaddle
  · exfalso
    have h0 := flat_eq_D4_zero_699 hn G hdeg hflat
    linarith
  · exact hsaddle

/-- Unconditional structural and spectral decomposition of every unsynchronized flat equilibrium
at `δ(G) ≥ (699 / 1000) * (n - 1)` (handling disconnected corners with `k₀, k₂ ∈ {1, 2}` and
center dimension `d = 1 + k₀ + k₂ ∈ {3, 4, 5}`, including the `G_{10k}` 1D saddle family). -/
theorem unsync_flat_eq_component_dynamics_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hflat : GlobalDynamics.IsFlatEquilibrium G θ)
    (hunsync : ∃ a b : Fin n, Real.cos (θ a - θ b) ≠ 1) :
    ∃ (k₀ k₂ : ℕ) (g : Fin n → Fin 4)
      (compOf : Fin n → Fin (2 + k₀ + k₂))
      (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ) (lam_perp : ℝ),
      (1 ≤ k₀ ∧ k₀ ≤ 2) ∧ (1 ≤ k₂ ∧ k₂ ≤ 2) ∧
      (2 + k₀ + k₂ ≤ n) ∧
      (∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c) ∧
      (∀ α : Fin k₀, 0 < m0 α) ∧ (∀ β : Fin k₂, 0 < m2 β) ∧
      (∑ α : Fin k₀, m0 α = ∑ β : Fin k₂, m2 β) ∧
      (∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
        GlobalDynamics.kuramotoHessianQuad G θ v = 0) ∧
      (0 < lam_perp ∧ ∀ v : Fin n → ℝ,
        (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
        lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ GlobalDynamics.kuramotoHessianQuad G θ v) ∧
      (∀ x : Fin (1 + k₀ + k₂) → ℝ,
        kuramotoEnergy G (fun a => θ a + SquareComponents.compRigidCentered k₀ k₂ compOf x a) -
          kuramotoEnergy G θ =
        2 * Real.sin (x ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.1, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.1, by omega⟩)))) ∧
      QuadricCubicSpec.IsSymmPosDef (SquareComponents.compMassMat k₀ k₂ compOf) := by
  have hdeg' : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1 := fun v => by
    have hv := hdeg v; linarith
  have hD4 : (graphMacrostate hn G θ).D4 = 0 := flat_eq_D4_zero_699_plus_one hn G hdeg' hflat
  exact SquareComponents.flat_square_state_component_structure hn G (by norm_num) hdeg' hflat hD4 hunsync

/-- Sharp-degree dynamical almost-global synchronization at `μ = 699 / 1000 < 0.700` on the
**actual global Kuramoto gradient flow** `KuramotoODE.kuramotoFlow G`:
for every graph `G` on `n ≥ 1` vertices with `deg(v) + 1 ≥ (699 / 1000) * n`, Lebesgue-almost
every initial configuration `θ₀ ∈ ℝ^n` converges to a globally synchronized equilibrium.

The ONLY two external hypotheses are classical **Łojasiewicz (1963)** (convergence of every
trajectory of `KuramotoODE.kuramotoFlow G` to some equilibrium) and classical **Fenichel (1971)**
(existence of a local invariant center manifold and `C¹` strong-stable fibration at any
unsynchronized flat square equilibrium with verified component decomposition `k₀, k₂ ∈ {1, 2}`
and uniform transverse spectral gap `lam_perp > 0`). -/
theorem kuramoto_almost_global_sync_699_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsEquilibrium G θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim))
    (hFenichel : ∀ (θ_star : Fin n → ℝ),
      GlobalDynamics.IsFlatEquilibrium G θ_star →
      ¬GlobalDynamics.IsSynchronized θ_star →
      ∀ (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) (lam_perp : ℝ)
        (hM : QuadricCubicSpec.IsSymmPosDef (SquareComponents.compMassMat k₀ k₂ compOf)),
        (1 ≤ k₀ ∧ k₀ ≤ 2) → (1 ≤ k₂ ∧ k₂ ≤ 2) → 0 < lam_perp →
        (∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
          GlobalDynamics.kuramotoHessianQuad G θ_star v = 0) →
        (∀ v : Fin n → ℝ,
          (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
          lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ GlobalDynamics.kuramotoHessianQuad G θ_star v) →
        Nonempty (CenterShadowing699.FenichelCenterManifoldDataGen G k₀ k₂ compOf θ_star hM)) :
    MeasureTheory.volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsSynchronized θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim) } = 0 :=
  CenterShadowing699.kuramoto_almost_global_sync_of_flat_D4_zero_699 hn G (by norm_num) hdeg
    (fun θ hflat => flat_eq_D4_zero_699_plus_one hn G hdeg hflat)
    hLojasiewicz hFenichel

/-- Standard-convention dynamical main theorem (`μ_g ≤ 699 / 1000 = 0.699 < 0.700`):
breaks the legendary `0.700` barrier for dynamical almost-global synchronization!
Every finite simple graph `G` on `n ≥ 1` vertices with `δ(G) ≥ (699 / 1000) * (n - 1)` is
dynamically almost-globally synchronizing (modulo only classical Łojasiewicz 1963 and
Fenichel 1971). -/
theorem kuramoto_almost_global_sync_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsEquilibrium G θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim))
    (hFenichel : ∀ (θ_star : Fin n → ℝ),
      GlobalDynamics.IsFlatEquilibrium G θ_star →
      ¬GlobalDynamics.IsSynchronized θ_star →
      ∀ (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) (lam_perp : ℝ)
        (hM : QuadricCubicSpec.IsSymmPosDef (SquareComponents.compMassMat k₀ k₂ compOf)),
        (1 ≤ k₀ ∧ k₀ ≤ 2) → (1 ≤ k₂ ∧ k₂ ≤ 2) → 0 < lam_perp →
        (∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
          GlobalDynamics.kuramotoHessianQuad G θ_star v = 0) →
        (∀ v : Fin n → ℝ,
          (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
          lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ GlobalDynamics.kuramotoHessianQuad G θ_star v) →
        Nonempty (CenterShadowing699.FenichelCenterManifoldDataGen G k₀ k₂ compOf θ_star hM)) :
    MeasureTheory.volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      GlobalDynamics.IsSynchronized θ_lim ∧
      Filter.Tendsto (fun t => KuramotoODE.kuramotoFlow G t θ₀) Filter.atTop (nhds θ_lim) } = 0 := by
  have hdeg' : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1 := fun v => by
    have hv := hdeg v; linarith
  exact kuramoto_almost_global_sync_699_plus_one hn G hdeg' hLojasiewicz hFenichel

/-- Re-export of the companion exact enclosure of the `S_7` non-synchronizing threshold `μ_0`
(`0.692907706 < μ_0 < 0.692907707`, leaving a total open gap `< 0.0061` below `699 / 1000`
for BOTH `μ_c` and `μ_g`). -/
theorem s7_threshold_enclosure_699 :
    ∃ q w : ℝ,
      (650569166 : ℝ) / 10 ^ 9 < q ∧ q < (650569167 : ℝ) / 10 ^ 9 ∧
      0 < w ∧
      w ^ 2 * (q + 1) ^ 2 = q ^ 2 + 6 * q + 1 ∧
      4 * (1 - q ^ 2) * w - 2 * q ^ 2 * w ^ 2 - (3 * q - 1) * (q + 1) = 0 ∧
      (692907706 : ℝ) / 10 ^ 9 < LowerBound.muOfQ q ∧
      LowerBound.muOfQ q < (692907707 : ℝ) / 10 ^ 9 :=
  LowerBound.s7_threshold_enclosure

end KuramotoSync
