import KuramotoSync.Macrostate
import KuramotoSync.SquareStates
import KuramotoSync.FarCover
import KuramotoSync.NearCover
import KuramotoSync.LowerBound
import KuramotoSync.FlatEquilibrium

/-!
# Main Theorems: Breaking the `0.700` Kuramoto Barrier (`μ_c ≤ 699 / 1000 = 0.699`)

Unconditionally combines (zero dynamical assumptions, zero external axioms):
- `Macrostate.graph_local_min_to_macrostate` (graph local minimum → linearly stable macrostate)
- `FlatEquilibrium.graph_flat_eq_to_macrostate` (flat equilibrium → linearly stable macrostate)
- `FarCover.far_region_impossible_699` (141 exact Farkas certificates across 4 tiers and 26 atomic `D_4`-strips covering `D_4 ∈ [1/2500000, 1]`)
- `NearCover.near_region_impossible_699` (6-case Pythagorean Rhombus + `E_4cut`, 407,947 boxes covering `D_4 ∈ (0, 1/2500000]`)
- `SquareStates.square_states_sync` (`D_4 = 0` + `μ = 699/1000 > 1/2` implies global synchronization via cubic escape)
- `LowerBound.s7_threshold_enclosure` (companion algebraic enclosure of O'Keeffe's `S_7` lower bound `μ_0`)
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

/-- Sharp-degree form: every local minimum of the homogeneous Kuramoto energy on a finite graph `G`
on `n ≥ 1` vertices with `deg(v) + 1 ≥ (699 / 1000) * n` for every vertex `v` is globally synchronized
(`cos(θ_a - θ_b) = 1` for all `a, b`). -/
theorem kuramoto_global_sync_699_plus_one {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * (n : ℝ) ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hmin : IsLocalMinKuramoto G θ) :
    ∀ a b : Fin n, Real.cos (θ a - θ b) = 1 := by
  have hLS := graph_local_min_to_macrostate hn G hdeg hmin
  have hD4 : (graphMacrostate hn G θ).D4 = 0 := macrostate_sync_699 _ hLS
  exact SquareStates.square_states_sync hn G (by norm_num) hdeg hmin hD4

/-- Standard-convention main theorem (`μ_c ≤ 699 / 1000 = 0.699 < 0.700`):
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
    {θ : Fin n → ℝ} (hflat : FlatEquilibrium.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 :=
  macrostate_sync_699 _ (FlatEquilibrium.graph_flat_eq_to_macrostate hn G hdeg hflat)

/-- Standard-convention flat-equilibrium classification: every flat equilibrium at
`δ(G) ≥ (699 / 1000) * (n - 1)` is a square state (`D_4 = 0`). -/
theorem flat_eq_D4_zero_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (hflat : FlatEquilibrium.IsFlatEquilibrium G θ) :
    (graphMacrostate hn G θ).D4 = 0 := by
  refine flat_eq_D4_zero_699_plus_one hn G (fun v => ?_) hflat
  have hv := hdeg v
  linarith

/-- Every equilibrium with `D_4 > 0` at `δ(G) ≥ (699 / 1000) * (n - 1)` is an ordinary strict
saddle (possessing a strict negative-curvature direction of the Kuramoto Hessian). -/
theorem equilibrium_D4_pos_is_strict_saddle_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, ((699 : ℝ) / 1000) * ((n : ℝ) - 1) ≤ (G.degree v : ℝ))
    {θ : Fin n → ℝ} (heq : FlatEquilibrium.IsEquilibrium G θ)
    (hD4_pos : 0 < (graphMacrostate hn G θ).D4) :
    FlatEquilibrium.IsStrictSaddle G θ := by
  rcases FlatEquilibrium.eq_flat_or_strict_saddle G heq with hflat | hsaddle
  · exfalso
    have h0 := flat_eq_D4_zero_699 hn G hdeg hflat
    linarith
  · exact hsaddle

/-- Re-export of the companion exact enclosure of the `S_7` non-synchronizing threshold `μ_0`
(`0.692907706 < μ_0 < 0.692907707`, leaving a total open gap `< 0.0061` below `699 / 1000`). -/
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
