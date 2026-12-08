import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import KuramotoSync.QuadricCubicSpec
import KuramotoSync.QuadricCubicFlow

/-!
# Quadric–Cubic Saddle Theorem (`QuadricCubicSaddle.lean`)

This module completes the unconditional measure-zero stable-basin theorem for ANY
`d`-dimensional quadric–cubic blow-up (`d = 1 + k₀ + k₂ ∈ {3, 4, 5}`, `k₀, k₂ ∈ {1, 2}`):

  `x'(t) = -M⁻¹ ∇P(x(t)) + O(‖x(t)‖³)`,   `P(s, y) = s * Q(y)`.

Parts 1–4 handle the compact `(d - 3)`-dimensional zero-level quadric `ZSet p M`:
1. **Uniform Hyperbolicity (`ZSet_uniform_hyperbolicity`) & Two-Sided Smooth Slow Clock
   (`slow_clock_orbit`)**:
   On `ZNbhd p M δ_Z`, `c(ω) ≥ c_min > 0` and `√(a c(ω)) - |b(ω)| ≥ lam_min > 0`.
2. **Exact Slow-Clock Equations for `(r, ω, η_+, η_-)`**:
   With `η_±(ω) = √(c(ω)) ω₀ ∓ √a Q(ω)`,
   `dη_+ / dτ = +λ_+(ω) η_+ + N_+(ω) + r H_+(r, ω)`,
   `dη_- / dτ = -λ_-(ω) η_- + N_-(ω) + r H_-(r, ω)`.
3. **Weighted Global Ambient Cone Exclusion (`ZSet_trapped_cone_ineq`)**:
   Using `U(τ) = (Δη_+)²` and `V(τ) = (Δη_-)² + ε_y² ‖Δω‖₂² + M_r² (Δr)²` together with
   `GlobalDynamics.ode_cone_invariance_escape`, proves that for every `ε_y ∈ (0, ε_y_max]`
   there exists `δ > 0` such that all pairs of trajectories staying in `N_δ(ZSet)` satisfy
   `U(0) ≤ V(0)`.
4. **Uniform Local Chart & Compact Subcover (`ZSet_neighborhood_trapped_null`)**:
   At each `ω* ∈ ZSet`, constructs the dimension-agnostic chart `Ψ_fin` via two orthogonal
   `TangentFrame` projections (`F₁` in `Fin (d - 1)`, `F₂` in `Fin (d - 2)`), proves
   expansiveness and cone exclusion (`GlobalDynamics.cone_excluded_set_measure_zero`), and
   covers compact `ZSet` with finitely many balls to obtain `volume (S_Z δ_fin) = 0`.
5. **Master Theorem (`quadric_cubic_saddle_null_basin`)**:
   Combines `{0}`, the finite set `Crit_+ ∪ {±pole}` (`isolated_crit_blowDown_trapped_null`
   + `slow_clock_chart_trajectory_gen`), `ZSet_neighborhood_trapped_null`, and countable
   backward Grönwall (`blowUp_backward_gronwall` + `addHaar_zero_of_expansive_map_to_null`)
   to prove `volume S_loc = 0`.
-/

namespace KuramotoSync.QuadricCubicSaddle

open Matrix MeasureTheory Metric Set Filter
open scoped BigOperators NNReal Topology
open KuramotoSync.GlobalDynamics KuramotoSync.KuramotoODE KuramotoSync.StrictSaddleNull
open KuramotoSync.SquareComponents KuramotoSync.QuadricCubicSpec KuramotoSync.QuadricCubicFlow

/-! ### Part 1: Uniform Hyperbolicity on `ZNbhd` & Smooth Slow-Clock Reparametrization -/

/-- Ellipsoid neighborhood of `ZSet p M`: `ωᵀ M ω = 1`, `|ω 0| ≤ δ`, `|Q(ω)| ≤ δ`. -/
def ZNbhd {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) (δ : ℝ) :
    Set (Fin (1 + k₀ + k₂) → ℝ) :=
  { ω | dotProduct ω (M *ᵥ ω) = 1 ∧ |ω ⟨0, by omega⟩| ≤ δ ∧ |quadForm p ω| ≤ δ }

lemma ellipsoid_isCompact {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmPosDef M) :
    IsCompact { ω : Fin d → ℝ | dotProduct ω (M *ᵥ ω) = 1 } := by
  let R := mkSPDRoot hM
  let Sd : Set (Fin d → ℝ) := { u | dotProduct u u = 1 }
  have hSd_comp : IsCompact Sd := by
    have hcl : IsClosed Sd :=
      isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
        continuous_const
    exact (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset hcl fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact unit_norm_le_one_gen hv
  have hBi_cont : Continuous (fun u : Fin d → ℝ => R.Binv *ᵥ u) := continuous_mulVec R.Binv
  have heq : { ω : Fin d → ℝ | dotProduct ω (M *ᵥ ω) = 1 } = (fun u => R.Binv *ᵥ u) '' Sd := by
    ext ω; constructor
    · intro hω
      refine ⟨R.B *ᵥ ω, ?_, ?_⟩
      · simp only [Sd, mem_setOf_eq, R.dot_B]; exact hω
      · dsimp only; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_setOf_eq, R.dot_Binv_M]; exact hu
  rw [heq]
  exact hSd_comp.image hBi_cont

lemma continuous_quadForm {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) :
    Continuous (quadForm p) := by
  unfold quadForm
  exact continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply _).pow 2)

lemma continuous_gradQ {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) :
    Continuous (gradQ p) := by
  refine continuous_pi fun j => ?_
  unfold gradQ
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte]; exact continuous_const
  · simp only [hj, ↓reduceDIte]; exact continuous_const.mul (continuous_apply j)

lemma continuous_hypB {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) :
    Continuous (hypB p G) := by
  unfold hypB
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp (continuous_gradQ p))

lemma continuous_hypC {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) :
    Continuous (hypC p G) := by
  unfold hypC
  have hG_c : Continuous (fun v : Fin (1 + k₀ + k₂) → ℝ => G *ᵥ v) := continuous_mulVec G
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_gradQ p)).mul
      ((continuous_apply i).comp (hG_c.comp (continuous_gradQ p)))

/-- Compactness of `ZSet p M` yields uniform hyperbolicity constants `c_min > 0`, `lam_min > 0`,
`δ_Z > 0` on the entire neighborhood `ZNbhd p M δ_Z`. -/
lemma ZSet_uniform_hyperbolicity {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M) :
    let G := (mkSPDRoot hM).S
    ∃ c_min lam_min δ_Z : ℝ, 0 < c_min ∧ 0 < lam_min ∧ 0 < δ_Z ∧
      ∀ ω ∈ ZNbhd p M δ_Z,
        c_min ≤ hypC p G ω ∧
        lam_min ≤ Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω| := by
  intro G
  let d : ℕ := 1 + k₀ + k₂
  let E_M : Set (Fin d → ℝ) := { ω | dotProduct ω (M *ᵥ ω) = 1 }
  have hEM_comp : IsCompact E_M := ellipsoid_isCompact hM
  let f_hyp : (Fin d → ℝ) → ℝ := fun ω =>
    min (hypC p G ω) (Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω|)
  have hf_cont : Continuous f_hyp :=
    (continuous_hypC p G).min
      ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_hypC p G))).sub
        (continuous_abs.comp (continuous_hypB p G)))
  have hm0 : ∃ m₀ > 0, ∀ ω ∈ ZSet p M, m₀ ≤ f_hyp ω := by
    rcases (ZSet p M).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun ω hω => by rw [hemp] at hω; exact hω.elim⟩
    · obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := (ZSet_isCompact p hM).exists_isMinOn hne hf_cont.continuousOn
      obtain ⟨_, hc_pos, _, hgap_pos⟩ := ZSet_pointwise_hyperbolic p hM hω₀_mem
      exact ⟨f_hyp ω₀, lt_min hc_pos hgap_pos, fun ω hω => hω₀_min hω⟩
  obtain ⟨m₀, hm0_pos, hf_ge⟩ := hm0
  let K_bad : Set (Fin d → ℝ) := { ω ∈ E_M | f_hyp ω ≤ m₀ / 2 }
  have hKbad_comp : IsCompact K_bad :=
    hEM_comp.of_isClosed_subset (hEM_comp.isClosed.inter (isClosed_le hf_cont continuous_const))
      (fun _ h => h.1)
  let g_dist : (Fin d → ℝ) → ℝ := fun ω => max |ω ⟨0, by omega⟩| |quadForm p ω|
  have hg_cont : Continuous g_dist :=
    (continuous_abs.comp (continuous_apply _)).max (continuous_abs.comp (continuous_quadForm p))
  have hδZ : ∃ δ_Z > 0, ∀ ω ∈ K_bad, δ_Z < g_dist ω := by
    rcases K_bad.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun ω hω => by rw [hemp] at hω; exact hω.elim⟩
    · obtain ⟨ω₁, hω₁_mem, hω₁_min⟩ := hKbad_comp.exists_isMinOn hne hg_cont.continuousOn
      have hg_pos : 0 < g_dist ω₁ := by
        have hnn : 0 ≤ g_dist ω₁ := le_trans (abs_nonneg _) (le_max_left _ _)
        refine lt_of_le_of_ne hnn fun heq => ?_
        have hs0 : ω₁ ⟨0, by omega⟩ = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_left _ _) (le_of_eq heq.symm)) (abs_nonneg _))
        have hq0 : quadForm p ω₁ = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_right _ _) (le_of_eq heq.symm)) (abs_nonneg _))
        have hZ : ω₁ ∈ ZSet p M := ⟨hω₁_mem.1, hs0, hq0⟩
        linarith [hf_ge ω₁ hZ, hω₁_mem.2]
      exact ⟨g_dist ω₁ / 2, half_pos hg_pos, fun ω hω => lt_of_lt_of_le (half_lt_self hg_pos) (hω₁_min hω)⟩
  obtain ⟨δ_Z, hδZ_pos, hKbad_gt⟩ := hδZ
  refine ⟨m₀ / 2, m₀ / 2, δ_Z, half_pos hm0_pos, half_pos hm0_pos, hδZ_pos, fun ω hω => ?_⟩
  have hnot : ω ∉ K_bad := fun hbad => by
    have hlt := hKbad_gt ω hbad
    have hle : g_dist ω ≤ δ_Z := max_le hω.2.1 hω.2.2
    linarith
  have hgt : m₀ / 2 < f_hyp ω := by
    by_contra hle; push Not at hle; exact hnot ⟨hω.1, hle⟩
  exact ⟨le_of_lt (lt_of_lt_of_le hgt (min_le_left _ _)),
    le_of_lt (lt_of_lt_of_le hgt (min_le_right _ _))⟩

/-- Remainder projection `E_ω(r, ω) = rem(r, ω) - ((M ω) · rem(r, ω)) • ω`. -/
def remOmega {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) (r : ℝ) (ω : Fin (1 + k₀ + k₂) → ℝ) :
    Fin (1 + k₀ + k₂) → ℝ :=
  B.rem r ω - (dotProduct (M *ᵥ ω) (B.rem r ω)) • ω

/-- Pure-`ω` slow-clock angular drift `v₀(ω) = -Q(ω)(G e₀) - ω₀(G ∇Q(ω)) + 3 ω₀ Q(ω) ω`. -/
def driftOmega0 {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  -(quadForm p ω) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1) -
    (ω ⟨0, by omega⟩) • (G *ᵥ gradQ p ω) +
    (3 * ω ⟨0, by omega⟩ * quadForm p ω) • ω

/-- Two-sided smooth slow-clock reparametrization of any nonzero trajectory `x(t)` of
`QuadricCubicBlowUp p M F` staying inside the ellipsoid `B.r₀`:
produces `r_τ, ω_τ` defined for all `τ ≥ 0` with `r_τ 0 = r(0)`, `ω_τ 0 = ω(0)`, and exact
slow-clock ODEs for `dr_τ/dτ` and `dω_τ/dτ` at EVERY `τ ≥ 0` (including `τ = 0`). -/
lemma slow_clock_orbit {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) {x : ℝ → Fin (1 + k₀ + k₂) → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0) :
    let R := mkSPDRoot B.hM.1
    let G := R.S
    let r0 := Real.sqrt (dotProduct (R.B *ᵥ x 0) (R.B *ᵥ x 0))
    let ω0 := R.Binv *ᵥ (r0⁻¹ • (R.B *ᵥ x 0))
    ∃ (t_of : ℝ → ℝ),
      t_of 0 = 0 ∧ (∀ τ ≥ 0, 0 ≤ t_of τ) ∧
      let r_τ : ℝ → ℝ := fun τ => Real.sqrt (dotProduct (R.B *ᵥ x (t_of τ)) (R.B *ᵥ x (t_of τ)))
      let ω_τ : ℝ → Fin (1 + k₀ + k₂) → ℝ :=
        fun τ => R.Binv *ᵥ ((r_τ τ)⁻¹ • (R.B *ᵥ x (t_of τ)))
      r_τ 0 = r0 ∧ ω_τ 0 = ω0 ∧
      (∀ τ ≥ 0, 0 < r_τ τ ∧ r_τ τ < B.r₀ ∧ dotProduct (ω_τ τ) (M *ᵥ ω_τ τ) = 1 ∧
        x (t_of τ) = r_τ τ • ω_τ τ) ∧
      (∀ τ ≥ 0, HasDerivAt r_τ
        (r_τ τ * (-3 * ω_τ τ ⟨0, by omega⟩ * quadForm p (ω_τ τ) +
          r_τ τ * dotProduct (M *ᵥ ω_τ τ) (B.rem (r_τ τ) (ω_τ τ)))) τ) ∧
      (∀ τ ≥ 0, HasDerivAt ω_τ
        (driftOmega0 p G (ω_τ τ) + (r_τ τ) • remOmega B (r_τ τ) (ω_τ τ)) τ) := by
  intro R G r0 ω0
  let d : ℕ := 1 + k₀ + k₂
  obtain ⟨C_r, _, _, hCr_pos, _, _, hpol⟩ := blowUp_polar_derivs B
  have hpol_x := hpol x hx_d hx_in hx0
  let r : ℝ → ℝ := fun t => Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
  let u : ℝ → Fin d → ℝ := fun t => (r t)⁻¹ • (R.B *ᵥ x t)
  let ω : ℝ → Fin d → ℝ := fun t => R.Binv *ᵥ u t
  have hr_pos : ∀ t ≥ 0, 0 < r t := fun t ht => (hpol_x t ht).1
  have hr_lt : ∀ t ≥ 0, r t < B.r₀ := fun t ht => (hpol_x t ht).2.1
  have hu_unit : ∀ t ≥ 0, dotProduct (u t) (u t) = 1 := fun t ht => (hpol_x t ht).2.2.1
  have hr_d_raw : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2 :=
    fun t ht => ⟨_, (hpol_x t ht).2.2.2.2.1, (hpol_x t ht).2.2.2.2.2.1⟩
  let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
  have hr_contOn : ContinuousOn r (Ici 0) :=
    fun s hs => (hr_d_raw s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hr_ext_cont : Continuous (fun s => r (max s 0)) :=
    hr_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
  have hτ_d_all : ∀ t : ℝ, HasDerivAt τ (r (max t 0)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hr_ext_cont.intervalIntegrable 0 t)
      (hr_ext_cont.stronglyMeasurableAtFilter _ _) hr_ext_cont.continuousAt
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun t => by
      rw [(hτ_d_all t).deriv]; exact hr_pos (max t 0) (le_max_right t 0)
  have hτ_0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_neg1 : τ (-1) < 0 := by rw [← hτ_0]; exact hτ_mono (by norm_num)
  obtain ⟨_, _, hτ_top⟩ := slow_clock_properties hCr_pos hr_pos hr_d_raw
  have hex_inv : ∀ s > τ (-1), ∃ t > (-1 : ℝ), τ t = s := fun s hs => by
    obtain ⟨t_hi, ht_hi⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτ_top s)
    let b := max 0 t_hi
    have hcont : ContinuousOn τ (Icc (-1) b) := fun t _ => (hτ_d_all t).continuousAt.continuousWithinAt
    have hle_b : (-1 : ℝ) ≤ b := le_trans (by norm_num) (le_max_left 0 t_hi)
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hle_b hcont ⟨le_of_lt hs, ht_hi b (le_max_right 0 t_hi)⟩
    exact ⟨t, lt_of_le_of_ne ht_mem.1 fun h0 => by rw [h0, ht_eq] at hs; exact lt_irrefl _ hs, ht_eq⟩
  let t_of : ℝ → ℝ := fun s => if h : τ (-1) < s then (hex_inv s h).choose else 0
  have ht_of_spec : ∀ s > τ (-1), (-1 : ℝ) < t_of s ∧ τ (t_of s) = s := fun s hs => by
    have hrew : t_of s = (hex_inv s hs).choose := by dsimp only [t_of]; simp [hs]
    rw [hrew]; exact (hex_inv s hs).choose_spec
  have ht_of_inj : ∀ s > τ (-1), ∀ t : ℝ, τ t = s → t_of s = t := fun s hs t heq =>
    hτ_mono.injective ((ht_of_spec s hs).2.trans heq.symm)
  have ht_of_0 : t_of 0 = 0 := ht_of_inj 0 hτ_neg1 0 hτ_0
  have ht_of_nn : ∀ s ≥ 0, 0 ≤ t_of s := fun s hs => by
    obtain ⟨_, hts⟩ := ht_of_spec s (lt_of_lt_of_le hτ_neg1 hs)
    by_contra hlt; push Not at hlt
    have := hτ_mono hlt; rw [hts, hτ_0] at this; linarith
  have ht_of_deriv : ∀ s ≥ 0, HasDerivAt t_of (r (t_of s))⁻¹ s := fun s hs => by
    have hs_gt : τ (-1) < s := lt_of_lt_of_le hτ_neg1 hs
    obtain ⟨_, ht_eq⟩ := ht_of_spec s hs_gt
    have hts_nn : 0 ≤ t_of s := ht_of_nn s hs
    have hf_d : HasDerivAt τ (r (t_of s)) (t_of s) := by
      have := hτ_d_all (t_of s); rwa [max_eq_left hts_nn] at this
    have hf_ne : r (t_of s) ≠ 0 := ne_of_gt (hr_pos (t_of s) hts_nn)
    have hcont_at : ContinuousAt t_of s := by
      rw [Metric.continuousAt_iff]; intro ε hε_pos
      have hlo_lt : τ (t_of s - ε) < s := by
        have h := hτ_mono (show t_of s - ε < t_of s by linarith)
        rwa [ht_eq] at h
      have hhi_gt : s < τ (t_of s + ε) := by
        have h := hτ_mono (show t_of s < t_of s + ε by linarith)
        rwa [ht_eq] at h
      let δ := min (s - τ (t_of s - ε)) (min (τ (t_of s + ε) - s) (s - τ (-1)))
      have hδ1 : δ ≤ s - τ (t_of s - ε) := min_le_left _ _
      have hδ2 : δ ≤ τ (t_of s + ε) - s := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ s - τ (-1) := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨δ, lt_min (by linarith) (lt_min (by linarith) (by linarith)), fun s' hs' => ?_⟩
      rw [Real.dist_eq] at hs' ⊢
      have habs := abs_lt.mp hs'
      have hs'_gt : τ (-1) < s' := by linarith [habs.1, hδ3]
      obtain ⟨_, ht'_eq⟩ := ht_of_spec s' hs'_gt
      have h1 : τ (t_of s - ε) < τ (t_of s') := by rw [ht'_eq]; linarith [habs.1, hδ1]
      have h2 : τ (t_of s') < τ (t_of s + ε) := by rw [ht'_eq]; linarith [habs.2, hδ2]
      rw [abs_lt]; constructor
      · linarith [hτ_mono.lt_iff_lt.mp h1]
      · linarith [hτ_mono.lt_iff_lt.mp h2]
    exact HasDerivAt.of_local_left_inverse hcont_at hf_d hf_ne
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_gt) fun s' hs' => (ht_of_spec s' hs').2)
  refine ⟨t_of, ht_of_0, ht_of_nn, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht_of_0]
  · rw [ht_of_0]
  · intro s hs
    have hts := ht_of_nn s hs
    refine ⟨hr_pos _ hts, hr_lt _ hts, ?_, (hpol_x _ hts).2.2.2.1⟩
    change dotProduct (R.Binv *ᵥ u (t_of s)) (M *ᵥ (R.Binv *ᵥ u (t_of s))) = 1
    rw [R.dot_Binv_M]; exact hu_unit _ hts
  · -- Exact slow-clock derivative of `r_τ`:
    intro s hs
    have hts := ht_of_nn s hs
    have hr_dt := (hpol_x _ hts).2.2.2.2.1
    have hug := (hpol_x _ hts).2.2.2.2.2.2.1
    have hcomp := hr_dt.comp s (ht_of_deriv s hs)
    have hne : r (t_of s) ≠ 0 := ne_of_gt (hr_pos _ hts)
    have hdot_rem : dotProduct (u (t_of s)) (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s))) =
        dotProduct (M *ᵥ ω (t_of s)) (B.rem (r (t_of s)) (ω (t_of s))) := by
      rw [symm_bilin_comm R.hB_symm]
      have hBu : R.B *ᵥ u (t_of s) = M *ᵥ ω (t_of s) := by
        have hMB : R.B * R.B * R.Binv = M * R.Binv := congr_arg (· * R.Binv) R.hB_sq
        rw [Matrix.mul_assoc, R.hB_Binv, Matrix.mul_one] at hMB
        dsimp only [ω]; rw [mulVec_mulVec, ← hMB]
      rw [dotProduct_comm, hBu]
    refine hcomp.congr_deriv ?_
    change r (t_of s) ^ 2 * dotProduct (u (t_of s)) (-R.Binv *ᵥ gradQuadricCubicP p (ω (t_of s)) +
      r (t_of s) • (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s)))) * (r (t_of s))⁻¹ =
      r (t_of s) * (-3 * ω (t_of s) ⟨0, by omega⟩ * quadForm p (ω (t_of s)) +
        r (t_of s) * dotProduct (M *ᵥ ω (t_of s)) (B.rem (r (t_of s)) (ω (t_of s))))
    rw [hug, hdot_rem]; unfold quadricCubicP; field_simp [hne]; dsimp only [r, u, ω, R]; ring
  · -- Exact slow-clock derivative of `ω_τ`:
    intro s hs
    have hts := ht_of_nn s hs
    have hu_dt := (hpol_x _ hts).2.2.2.2.2.2.2.1
    let v_tan : Fin d → ℝ :=
      (-R.Binv *ᵥ gradQuadricCubicP p (ω (t_of s)) + r (t_of s) • (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s)))) -
        dotProduct (u (t_of s)) (-R.Binv *ᵥ gradQuadricCubicP p (ω (t_of s)) +
          r (t_of s) • (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s)))) • u (t_of s)
    have hu_dt' : HasDerivAt u (r (t_of s) • v_tan) (t_of s) := hu_dt
    have hω_comp : HasDerivAt (fun τ' => R.Binv *ᵥ u (t_of τ'))
        (R.Binv *ᵥ ((r (t_of s))⁻¹ • (r (t_of s) • v_tan))) s := by
      rw [hasDerivAt_pi]; intro i
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((hasDerivAt_pi.mp hu_dt' j).comp s (ht_of_deriv s hs)).const_mul (R.Binv i j))).congr_deriv ?_
      change ∑ j : Fin d, R.Binv i j * ((r (t_of s) • v_tan) j * (r (t_of s))⁻¹) =
        ∑ j : Fin d, R.Binv i j * ((r (t_of s))⁻¹ • (r (t_of s) • v_tan)) j
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hne : r (t_of s) ≠ 0 := ne_of_gt (hr_pos _ hts)
    have hinv_cancel : ∀ v : Fin d → ℝ, (r (t_of s))⁻¹ • (r (t_of s) • v) = v := fun v => by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hinv_cancel] at hω_comp
    have hdot_rem : dotProduct (u (t_of s)) (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s))) =
        dotProduct (M *ᵥ ω (t_of s)) (B.rem (r (t_of s)) (ω (t_of s))) := by
      rw [symm_bilin_comm R.hB_symm]
      have hBu : R.B *ᵥ u (t_of s) = M *ᵥ ω (t_of s) := by
        have hMB : R.B * R.B * R.Binv = M * R.Binv := congr_arg (· * R.Binv) R.hB_sq
        rw [Matrix.mul_assoc, R.hB_Binv, Matrix.mul_one] at hMB
        dsimp only [ω]; rw [mulVec_mulVec, ← hMB]
      rw [dotProduct_comm, hBu]
    have hdot_g : dotProduct (u (t_of s)) (-R.Binv *ᵥ gradQuadricCubicP p (ω (t_of s))) =
        -3 * ω (t_of s) ⟨0, by omega⟩ * quadForm p (ω (t_of s)) := by
      rw [neg_mulVec, dotProduct_neg, symm_bilin_comm R.hBinv_symm, dotProduct_comm]
      have h1 : dotProduct (ω (t_of s)) (gradQuadricCubicP p (ω (t_of s))) =
          3 * quadricCubicP p (ω (t_of s)) := quadricCubicP_euler p _
      dsimp only [ω, quadricCubicP] at h1 ⊢; linarith
    have hBinv_B : R.Binv *ᵥ (R.B *ᵥ B.rem (r (t_of s)) (ω (t_of s))) = B.rem (r (t_of s)) (ω (t_of s)) := by
      rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    have hBinv_neg : R.Binv *ᵥ (-R.Binv *ᵥ gradQuadricCubicP p (ω (t_of s))) =
        -(G *ᵥ gradQuadricCubicP p (ω (t_of s))) := by
      dsimp only [G]; rw [neg_mulVec, mulVec_neg, mulVec_mulVec, R.hBinv_sq]
    refine hω_comp.congr_deriv ?_
    dsimp only [v_tan]
    rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, hBinv_B, hBinv_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hdot_g, hdot_rem,
      gradQuadricCubicP_eq_decomp p (ω (t_of s)), mulVec_add, mulVec_smul, mulVec_smul]
    unfold driftOmega0 remOmega
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [ω]; ring

/-! ### Part 2: Exact Slow-Clock Equations for `η_±(ω)` and Global Bounds on `ZNbhd` -/

/-- Expanding coordinate `η_+(ω) = √(c(ω)) ω₀ - √a Q(ω)`. -/
noncomputable def etaPlus {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  Real.sqrt (hypC p G ω) * ω ⟨0, by omega⟩ - Real.sqrt (hypA G) * quadForm p ω

/-- Contracting coordinate `η_-(ω) = √(c(ω)) ω₀ + √a Q(ω)`. -/
noncomputable def etaMinus {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  Real.sqrt (hypC p G ω) * ω ⟨0, by omega⟩ + Real.sqrt (hypA G) * quadForm p ω

/-- Expanding/contracting eigenvalues `λ_±(ω) = √(a c(ω)) ∓ b(ω)`. -/
noncomputable def lamPlus {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  Real.sqrt (hypA G * hypC p G ω) - hypB p G ω

noncomputable def lamMinus {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  Real.sqrt (hypA G * hypC p G ω) + hypB p G ω

/-- Exact quadratic-in-`(s, q)` nonlinear drift `N_±(ω)` in `dη_±/dτ`. -/
noncomputable def nonlinEta {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (sgn : ℝ) (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  (dotProduct (G *ᵥ gradQ p ω) (gradQ p (driftOmega0 p G ω)) / Real.sqrt (hypC p G ω)) *
    ω ⟨0, by omega⟩ +
  Real.sqrt (hypC p G ω) * (3 * (ω ⟨0, by omega⟩) ^ 2 * quadForm p ω) -
  sgn * Real.sqrt (hypA G) * (6 * ω ⟨0, by omega⟩ * (quadForm p ω) ^ 2)

/-- Exact `O(1)` remainder forcing `H_±(r, ω)` in `dη_±/dτ` (`sgn = 1` for `+`, `sgn = -1` for `-`). -/
noncomputable def remEta {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (sgn : ℝ) (r : ℝ) (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  (dotProduct (G *ᵥ gradQ p ω) (gradQ p (remOmega B r ω)) / Real.sqrt (hypC p G ω)) *
    ω ⟨0, by omega⟩ +
  Real.sqrt (hypC p G ω) * remOmega B r ω ⟨0, by omega⟩ -
  sgn * Real.sqrt (hypA G) * dotProduct (gradQ p ω) (remOmega B r ω)

/-- `gradQ p` is linear in `ω`. -/
lemma gradQ_add {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (u v : Fin (1 + k₀ + k₂) → ℝ) :
    gradQ p (u + v) = gradQ p u + gradQ p v := by
  ext j; unfold gradQ
  by_cases hj : j.val = 0
  · simp only [Pi.add_apply, hj, ↓reduceDIte, add_zero]
  · simp only [Pi.add_apply, hj, ↓reduceDIte]; ring

lemma gradQ_smul {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (c : ℝ) (u : Fin (1 + k₀ + k₂) → ℝ) :
    gradQ p (c • u) = c • gradQ p u := by
  ext j; unfold gradQ
  by_cases hj : j.val = 0
  · simp only [Pi.smul_apply, smul_eq_mul, hj, ↓reduceDIte, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, hj, ↓reduceDIte]; ring

/-- Exact derivative of `quadForm p (ω τ)` along any differentiable curve `ω`. -/
lemma hasDerivAt_quadForm {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {ω : ℝ → Fin (1 + k₀ + k₂) → ℝ} {dω : Fin (1 + k₀ + k₂) → ℝ} {τ : ℝ}
    (hω : HasDerivAt ω dω τ) :
    HasDerivAt (fun s => quadForm p (ω s)) (dotProduct (gradQ p (ω τ)) dω) τ := by
  unfold quadForm
  have hsum : HasDerivAt (fun s => ∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω s ⟨1 + i.val, by omega⟩) ^ 2)
      (∑ i : Fin (k₀ + k₂), p.qCoeff i * (2 * ω τ ⟨1 + i.val, by omega⟩ * dω ⟨1 + i.val, by omega⟩)) τ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi := hasDerivAt_pi.mp hω ⟨1 + i.val, by omega⟩
    have hsq : HasDerivAt (fun s => (ω s ⟨1 + i.val, by omega⟩) ^ 2)
        (2 * ω τ ⟨1 + i.val, by omega⟩ * dω ⟨1 + i.val, by omega⟩) τ :=
      (hi.pow 2).congr_deriv (by simp only [Nat.reduceSub, pow_one]; ring)
    exact hsq.const_mul (p.qCoeff i)
  refine hsum.congr_deriv ?_
  -- Match `dotProduct (gradQ p (ω τ)) dω` with the sum over `Fin (k₀ + k₂)`:
  let d : ℕ := 1 + k₀ + k₂
  let s0 : Finset (Fin d) := {⟨0, by omega⟩}
  let s1 : Finset (Fin d) := Finset.univ.image (fun i : Fin (k₀ + k₂) => (⟨1 + i.val, by omega⟩ : Fin d))
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro idx h0 h1
    simp only [s0, Finset.mem_singleton] at h0
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    have := congr_arg Fin.val (hi.trans h0); simp at this
  have hunion : s0 ∪ s1 = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1, Finset.mem_singleton, Finset.mem_image, true_and]
    by_cases hj : j.val = 0
    · left; ext; exact hj
    · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
  symm; unfold dotProduct
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  simp only [gradQ, ↓reduceDIte, zero_mul, zero_add]
  rw [Finset.sum_image (fun a _ b _ hab => by ext; have := congr_arg Fin.val hab; dsimp at this; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 + i.val ≠ 0 := by omega
  have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
  simp only [hne, ↓reduceDIte, hidx]; ring

/-- Exact slow-clock derivatives of `η_+(ω_τ)` and `η_-(ω_τ)`! -/
lemma hasDerivAt_etaPlus_etaMinus {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    {ω : ℝ → Fin (1 + k₀ + k₂) → ℝ} {r : ℝ → ℝ} {τ : ℝ}
    (hω_d : HasDerivAt ω (driftOmega0 p (mkSPDRoot B.hM.1).S (ω τ) +
      (r τ) • remOmega B (r τ) (ω τ)) τ)
    (hc_pos : 0 < hypC p (mkSPDRoot B.hM.1).S (ω τ)) :
    let G := (mkSPDRoot B.hM.1).S
    HasDerivAt (fun s => etaPlus p G (ω s))
      (lamPlus p G (ω τ) * etaPlus p G (ω τ) + nonlinEta p G 1 (ω τ) +
        r τ * remEta B G 1 (r τ) (ω τ)) τ ∧
    HasDerivAt (fun s => etaMinus p G (ω s))
      (-lamMinus p G (ω τ) * etaMinus p G (ω τ) + nonlinEta p G (-1) (ω τ) +
        r τ * remEta B G (-1) (r τ) (ω τ)) τ := by
  intro G
  let d : ℕ := 1 + k₀ + k₂
  let R := mkSPDRoot B.hM.1
  have hG : IsSymmPosDef G := R.S_isSymmPosDef
  have ha_pos : 0 < hypA G := M00_pos hG
  let dω := driftOmega0 p G (ω τ) + (r τ) • remOmega B (r τ) (ω τ)
  let e₀ : Fin d → ℝ := Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1
  -- 1. Derivative of `s(τ) = ω τ 0`:
  have hs_d : HasDerivAt (fun t => ω t ⟨0, by omega⟩) (dω ⟨0, by omega⟩) τ :=
    hasDerivAt_pi.mp hω_d ⟨0, by omega⟩
  have hds_eq : dω ⟨0, by omega⟩ =
      -hypA G * quadForm p (ω τ) - hypB p G (ω τ) * ω τ ⟨0, by omega⟩ +
      3 * (ω τ ⟨0, by omega⟩) ^ 2 * quadForm p (ω τ) +
      r τ * remOmega B (r τ) (ω τ) ⟨0, by omega⟩ := by
    have hGe0 : (G *ᵥ e₀) ⟨0, by omega⟩ = hypA G := by
      simp [e₀, hypA, mulVec_single]
    have hGg0 : (G *ᵥ gradQ p (ω τ)) ⟨0, by omega⟩ = hypB p G (ω τ) := by
      have h1 : (G *ᵥ gradQ p (ω τ)) ⟨0, by omega⟩ = dotProduct e₀ (G *ᵥ gradQ p (ω τ)) := by
        simp [e₀, dotProduct_single_left]
      rw [h1, symm_bilin_comm hG.1, dotProduct_comm]; rfl
    dsimp only [dω, driftOmega0]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hGe0, hGg0]; ring
  -- 2. Derivative of `q(τ) = quadForm p (ω τ)`:
  have hq_d : HasDerivAt (fun t => quadForm p (ω t)) (dotProduct (gradQ p (ω τ)) dω) τ :=
    hasDerivAt_quadForm p hω_d
  have hdq_eq : dotProduct (gradQ p (ω τ)) dω =
      -hypB p G (ω τ) * quadForm p (ω τ) - hypC p G (ω τ) * ω τ ⟨0, by omega⟩ +
      6 * ω τ ⟨0, by omega⟩ * (quadForm p (ω τ)) ^ 2 +
      r τ * dotProduct (gradQ p (ω τ)) (remOmega B (r τ) (ω τ)) := by
    dsimp only [dω, driftOmega0]
    rw [dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    have h1 : dotProduct (gradQ p (ω τ)) (G *ᵥ e₀) = hypB p G (ω τ) := by
      rw [dotProduct_comm]; rfl
    have h2 : dotProduct (gradQ p (ω τ)) (G *ᵥ gradQ p (ω τ)) = hypC p G (ω τ) := rfl
    have h3 : dotProduct (gradQ p (ω τ)) (ω τ) = 2 * quadForm p (ω τ) := by
      rw [dotProduct_comm]; exact dot_gradQ_self p (ω τ)
    rw [h1, h2, h3]; ring
  -- 3. Derivative of `c(τ) = hypC p G (ω τ)`:
  have hgradQ_d : HasDerivAt (fun t => gradQ p (ω t)) (gradQ p dω) τ := by
    rw [hasDerivAt_pi]; intro j
    unfold gradQ
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]; exact hasDerivAt_const τ 0
    · simp only [hj, ↓reduceDIte]
      exact (hasDerivAt_pi.mp hω_d j).const_mul (2 * p.qCoeff ⟨j.val - 1, by omega⟩)
  have hGgradQ_d : HasDerivAt (fun t => G *ᵥ gradQ p (ω t)) (G *ᵥ gradQ p dω) τ := by
    rw [hasDerivAt_pi]; intro i
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.mp hgradQ_d j).const_mul (G i j))
  have hc_d : HasDerivAt (fun t => hypC p G (ω t))
      (2 * dotProduct (G *ᵥ gradQ p (ω τ)) (gradQ p dω)) τ := by
    unfold hypC
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp hgradQ_d i).mul (hasDerivAt_pi.mp hGgradQ_d i)
    refine hsum.congr_deriv ?_
    have h1 : ∑ i : Fin d, (gradQ p dω i * (G *ᵥ gradQ p (ω τ)) i +
        gradQ p (ω τ) i * (G *ᵥ gradQ p dω) i) =
        dotProduct (gradQ p dω) (G *ᵥ gradQ p (ω τ)) +
        dotProduct (gradQ p (ω τ)) (G *ᵥ gradQ p dω) := by
      rw [Finset.sum_add_distrib]; rfl
    rw [h1, symm_bilin_comm hG.1 (gradQ p (ω τ)) (gradQ p dω), dotProduct_comm (gradQ p dω)]
    ring
  have hsqrt_c_d : HasDerivAt (fun t => Real.sqrt (hypC p G (ω t)))
      (dotProduct (G *ᵥ gradQ p (ω τ)) (gradQ p dω) / Real.sqrt (hypC p G (ω τ))) τ := by
    have h1 := hc_d.sqrt (ne_of_gt hc_pos)
    convert h1 using 1
    have hne : Real.sqrt (hypC p G (ω τ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    field_simp [hne]
  have hsqrt_split : dotProduct (G *ᵥ gradQ p (ω τ)) (gradQ p dω) =
      dotProduct (G *ᵥ gradQ p (ω τ)) (gradQ p (driftOmega0 p G (ω τ))) +
      r τ * dotProduct (G *ᵥ gradQ p (ω τ)) (gradQ p (remOmega B (r τ) (ω τ))) := by
    dsimp only [dω]
    rw [gradQ_add, gradQ_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hsq_ac : Real.sqrt (hypA G * hypC p G (ω τ)) = Real.sqrt (hypA G) * Real.sqrt (hypC p G (ω τ)) :=
    Real.sqrt_mul (le_of_lt ha_pos) _
  have hsq_a : Real.sqrt (hypA G) * Real.sqrt (hypA G) = hypA G := Real.mul_self_sqrt (le_of_lt ha_pos)
  have hsq_c : Real.sqrt (hypC p G (ω τ)) * Real.sqrt (hypC p G (ω τ)) = hypC p G (ω τ) :=
    Real.mul_self_sqrt (le_of_lt hc_pos)
  have hsc3 : Real.sqrt (hypC p G (ω τ)) ^ 3 = hypC p G (ω τ) * Real.sqrt (hypC p G (ω τ)) := by
    rw [pow_succ, Real.sq_sqrt (le_of_lt hc_pos)]
  constructor
  · have h1 := (hsqrt_c_d.mul hs_d).sub (hq_d.const_mul (Real.sqrt (hypA G)))
    refine h1.congr_deriv ?_
    unfold lamPlus etaPlus nonlinEta remEta
    rw [hds_eq, hdq_eq, hsqrt_split, hsq_ac]
    have hsc_ne : Real.sqrt (hypC p G (ω τ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    field_simp [hsc_ne]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt ha_pos), Real.sq_sqrt (le_of_lt hc_pos), hsc3]
    dsimp only [G]; ring
  · have h1 := (hsqrt_c_d.mul hs_d).add (hq_d.const_mul (Real.sqrt (hypA G)))
    refine h1.congr_deriv ?_
    unfold lamMinus etaMinus nonlinEta remEta
    rw [hds_eq, hdq_eq, hsqrt_split, hsq_ac]
    have hsc_ne : Real.sqrt (hypC p G (ω τ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    field_simp [hsc_ne]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt ha_pos), Real.sq_sqrt (le_of_lt hc_pos), hsc3]
    dsimp only [G]; ring

/-! ### Part 3: Weighted Global Ambient Cone Exclusion on `ZNbhd` -/

/-- Auxiliary elementary Lipschitz/bound helper for `x ↦ 1 / √x` and `x ↦ √x` on `[c_min, ∞)`. -/
lemma sqrt_lip_on_lower {c_min x₁ x₂ : ℝ} (hc : 0 < c_min) (h1 : c_min ≤ x₁) (h2 : c_min ≤ x₂) :
    |Real.sqrt x₁ - Real.sqrt x₂| ≤ (1 / (2 * Real.sqrt c_min)) * |x₁ - x₂| ∧
    |1 / Real.sqrt x₁ - 1 / Real.sqrt x₂| ≤ (1 / (2 * c_min * Real.sqrt c_min)) * |x₁ - x₂| := by
  have hs1 : Real.sqrt c_min ≤ Real.sqrt x₁ := Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt c_min ≤ Real.sqrt x₂ := Real.sqrt_le_sqrt h2
  have hsc_pos : 0 < Real.sqrt c_min := Real.sqrt_pos.mpr hc
  have hsum_ge : 2 * Real.sqrt c_min ≤ Real.sqrt x₁ + Real.sqrt x₂ := by linarith
  have hprod_ge : c_min ≤ Real.sqrt x₁ * Real.sqrt x₂ := by
    have := mul_le_mul hs1 hs2 (le_of_lt hsc_pos) (by linarith)
    rwa [Real.mul_self_sqrt (le_of_lt hc)] at this
  have hdiff_sq : |Real.sqrt x₁ - Real.sqrt x₂| * (Real.sqrt x₁ + Real.sqrt x₂) = |x₁ - x₂| := by
    rw [← abs_of_pos (show 0 < Real.sqrt x₁ + Real.sqrt x₂ by linarith), ← abs_mul]
    congr 1; nlinarith [Real.mul_self_sqrt (le_trans (le_of_lt hc) h1),
      Real.mul_self_sqrt (le_trans (le_of_lt hc) h2)]
  have hlip1 : |Real.sqrt x₁ - Real.sqrt x₂| ≤ (1 / (2 * Real.sqrt c_min)) * |x₁ - x₂| := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg (Real.sqrt x₁ - Real.sqrt x₂))
    linarith
  have hlip2 : |1 / Real.sqrt x₁ - 1 / Real.sqrt x₂| ≤ (1 / (2 * c_min * Real.sqrt c_min)) * |x₁ - x₂| := by
    have hne1 : Real.sqrt x₁ ≠ 0 := ne_of_gt (lt_of_lt_of_le hsc_pos hs1)
    have hne2 : Real.sqrt x₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le hsc_pos hs2)
    have hrew : 1 / Real.sqrt x₁ - 1 / Real.sqrt x₂ = -(Real.sqrt x₁ - Real.sqrt x₂) / (Real.sqrt x₁ * Real.sqrt x₂) := by
      field_simp [hne1, hne2]; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos (lt_of_lt_of_le hsc_pos hs1) (lt_of_lt_of_le hsc_pos hs2))]
    calc |Real.sqrt x₁ - Real.sqrt x₂| / (Real.sqrt x₁ * Real.sqrt x₂)
        ≤ |Real.sqrt x₁ - Real.sqrt x₂| / c_min :=
          div_le_div_of_nonneg_left (abs_nonneg _) hc hprod_ge
      _ ≤ ((1 / (2 * Real.sqrt c_min)) * |x₁ - x₂|) / c_min :=
          div_le_div_of_nonneg_right hlip1 (le_of_lt hc)
      _ = (1 / (2 * c_min * Real.sqrt c_min)) * |x₁ - x₂| := by field_simp [ne_of_gt hc, ne_of_gt hsc_pos]
  exact ⟨hlip1, hlip2⟩

set_option maxHeartbeats 800000 in
/-- Opaque-parameter bounds for `nonlinEta` and `remEta`, factored out of `ZSet_trapped_step_bounds`
so all matrix/polynomial constants remain opaque during tactic elaboration. -/
private lemma ZSet_nonlin_rem_bounds {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    {G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (ha_pos : 0 < hypA G)
    {c_min δ r₁ r₂ : ℝ} {ω₁ ω₂ : Fin (1 + k₀ + k₂) → ℝ}
    (hc_min : 0 < c_min) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hω1 : ω₁ ∈ ZNbhd p M δ) (hω2 : ω₂ ∈ ZNbhd p M δ)
    (hc1_ge : c_min ≤ hypC p G ω₁) (hc2_ge : c_min ≤ hypC p G ω₂)
    {MBi MG MQ M_gradQ M_GgradQ M_sqC M_invSqC L_sqC L_invSqC M_remW L_remW M_D0 L_D0 : ℝ}
    (hMBi_pos : 0 < MBi) (hMG_pos : 0 < MG) (hMQ_pos : 0 < MQ)
    (hMgradQ_pos : 0 < M_gradQ) (hMGgradQ_pos : 0 < M_GgradQ)
    (hMsqC_pos : 0 < M_sqC) (hMinvSqC_pos : 0 < M_invSqC)
    (hLsqC_pos : 0 < L_sqC) (hLinvSqC_pos : 0 < L_invSqC)
    (hMremW_pos : 0 < M_remW) (hLremW_pos : 0 < L_remW)
    (hMD0_pos : 0 < M_D0) (hLD0_pos : 0 < L_D0)
    (hgradQ_norm : ∀ v : Fin (1 + k₀ + k₂) → ℝ, ‖gradQ p v‖ ≤ 2 * MQ * ‖v‖)
    (hgradQ_sub : ∀ u v : Fin (1 + k₀ + k₂) → ℝ, ‖gradQ p u - gradQ p v‖ ≤ 2 * MQ * ‖u - v‖)
    (hω1_n : ‖ω₁‖ ≤ MBi) (hω2_n : ‖ω₂‖ ≤ MBi)
    (hgrad1 : ‖gradQ p ω₁‖ ≤ M_gradQ) (hgrad2 : ‖gradQ p ω₂‖ ≤ M_gradQ)
    (hGg1 : ‖G *ᵥ gradQ p ω₁‖ ≤ M_GgradQ) (hGg2 : ‖G *ᵥ gradQ p ω₂‖ ≤ M_GgradQ)
    (hGg_diff : ‖G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂‖ ≤ MG * (2 * MQ) * ‖ω₁ - ω₂‖)
    (hsqc1_le : Real.sqrt (hypC p G ω₁) ≤ M_sqC) (hsqc2_le : Real.sqrt (hypC p G ω₂) ≤ M_sqC)
    (hinvsqc1_le : 1 / Real.sqrt (hypC p G ω₁) ≤ M_invSqC) (hinvsqc2_le : 1 / Real.sqrt (hypC p G ω₂) ≤ M_invSqC)
    (hsqC_diff : |Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)| ≤ L_sqC * ‖ω₁ - ω₂‖)
    (hinvSqC_diff : |1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)| ≤ L_invSqC * ‖ω₁ - ω₂‖)
    (hq_diff : |quadForm p ω₁ - quadForm p ω₂| ≤ 2 * MQ * MBi * ‖ω₁ - ω₂‖)
    (hs_diff : |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| ≤ ‖ω₁ - ω₂‖)
    (hremW1_n : ‖remOmega B r₁ ω₁‖ ≤ M_remW)
    (hremW_diff : ‖remOmega B r₁ ω₁ - remOmega B r₂ ω₂‖ ≤ L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖))
    (hD01_n : ‖driftOmega0 p G ω₁‖ ≤ M_D0 * δ)
    (hD0_diff : ‖driftOmega0 p G ω₁ - driftOmega0 p G ω₂‖ ≤ L_D0 * ‖ω₁ - ω₂‖)
    {sgn : ℝ} (hsgn : |sgn| = 1) :
    let d : ℕ := 1 + k₀ + k₂
    let M_A0 : ℝ := (d : ℝ) * M_GgradQ * (2 * MQ * M_D0)
    let L_A0 : ℝ := (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_D0) + M_GgradQ * (2 * MQ * L_D0))
    let C_nl : ℝ := (L_A0 * M_invSqC + M_A0 * L_invSqC + M_A0 * M_invSqC) +
      (L_sqC * 3 + M_sqC * 3 * (2 + 2 * MQ * MBi)) +
      Real.sqrt (hypA G) * 6 * (1 + 2 * 2 * MQ * MBi)
    let M_H : ℝ := (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * M_invSqC * MBi + M_sqC * M_remW +
      Real.sqrt (hypA G) * (d : ℝ) * M_gradQ * M_remW + 1
    let L_H : ℝ := (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW) + M_GgradQ * (2 * MQ * L_remW)) * M_invSqC * MBi +
      (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * (L_invSqC * MBi + M_invSqC) +
      (L_sqC * M_remW + M_sqC * L_remW) +
      Real.sqrt (hypA G) * (d : ℝ) * (2 * MQ * M_remW + M_gradQ * L_remW)
    |nonlinEta p G sgn ω₁ - nonlinEta p G sgn ω₂| ≤ C_nl * δ * ‖ω₁ - ω₂‖ ∧
    |remEta B G sgn r₁ ω₁| ≤ M_H ∧
    |remEta B G sgn r₁ ω₁ - remEta B G sgn r₂ ω₂| ≤ L_H * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
  intro d M_A0 L_A0 C_nl M_H L_H
  have hsq_a_pos : 0 < Real.sqrt (hypA G) := Real.sqrt_pos.mpr ha_pos
  have hMA0_pos : 0 < M_A0 := by positivity
  have hLA0_pos : 0 < L_A0 := by positivity
  -- 1. `nonlinEta` difference:
  let A1 := dotProduct (G *ᵥ gradQ p ω₁) (gradQ p (driftOmega0 p G ω₁))
  let A2 := dotProduct (G *ᵥ gradQ p ω₂) (gradQ p (driftOmega0 p G ω₂))
  have hA1_le : |A1| ≤ M_A0 * δ := by
    have h1 := abs_dotProduct_le (G *ᵥ gradQ p ω₁) (gradQ p (driftOmega0 p G ω₁))
    have h2 : ‖gradQ p (driftOmega0 p G ω₁)‖ ≤ 2 * MQ * (M_D0 * δ) :=
      le_trans (hgradQ_norm _) (mul_le_mul_of_nonneg_left hD01_n (by positivity))
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hGg1 (Nat.cast_nonneg d)) h2 (norm_nonneg _) (by positivity)
    dsimp only [A1, M_A0]; linarith
  have hA_diff : |A1 - A2| ≤ L_A0 * ‖ω₁ - ω₂‖ := by
    have hrew : A1 - A2 = dotProduct (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂) (gradQ p (driftOmega0 p G ω₁)) +
        dotProduct (G *ᵥ gradQ p ω₂) (gradQ p (driftOmega0 p G ω₁) - gradQ p (driftOmega0 p G ω₂)) := by
      dsimp only [A1, A2]; rw [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    have hgd1 : ‖gradQ p (driftOmega0 p G ω₁)‖ ≤ 2 * MQ * M_D0 := by
      have h0 := le_trans (hgradQ_norm _) (mul_le_mul_of_nonneg_left hD01_n (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity : 0 ≤ 2 * MQ * M_D0)
      linarith only [h0, h1]
    have hgd_d : ‖gradQ p (driftOmega0 p G ω₁) - gradQ p (driftOmega0 p G ω₂)‖ ≤ 2 * MQ * L_D0 * ‖ω₁ - ω₂‖ := by
      have := le_trans (hgradQ_sub _ _) (mul_le_mul_of_nonneg_left hD0_diff (by positivity))
      linarith
    have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hGg_diff (Nat.cast_nonneg d)) hgd1 (norm_nonneg _) (by positivity))
    have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hGg2 (Nat.cast_nonneg d)) hgd_d (norm_nonneg _) (by positivity))
    have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
    dsimp only [L_A0]; linarith
  have hnl_diff : |nonlinEta p G sgn ω₁ - nonlinEta p G sgn ω₂| ≤ C_nl * δ * ‖ω₁ - ω₂‖ := by
    let P1 := (A1 - A2) * (1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩ +
      A1 * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩ +
      A1 * (1 / Real.sqrt (hypC p G ω₁)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)
    let P2 := (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (3 * (ω₁ ⟨0, by omega⟩) ^ 2 * quadForm p ω₁) +
      Real.sqrt (hypC p G ω₂) * 3 * ((ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * (ω₁ ⟨0, by omega⟩ + ω₂ ⟨0, by omega⟩) * quadForm p ω₁ +
        (ω₂ ⟨0, by omega⟩) ^ 2 * (quadForm p ω₁ - quadForm p ω₂))
    let P3 := sgn * Real.sqrt (hypA G) * 6 * ((ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * (quadForm p ω₁) ^ 2 +
      ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂) * (quadForm p ω₁ + quadForm p ω₂))
    have hrew : nonlinEta p G sgn ω₁ - nonlinEta p G sgn ω₂ = (P1 + P2) - P3 := by
      unfold nonlinEta; dsimp only [P1, P2, P3, A1, A2]; ring
    rw [hrew]
    have hpart1 : |P1| ≤ (L_A0 * M_invSqC + M_A0 * L_invSqC + M_A0 * M_invSqC) * δ * ‖ω₁ - ω₂‖ := by
      let t1 := (A1 - A2) * (1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩
      let t2 := A1 * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩
      let t3 := A1 * (1 / Real.sqrt (hypC p G ω₁)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)
      have ht1 : |t1| ≤ L_A0 * M_invSqC * δ * ‖ω₁ - ω₂‖ := by
        dsimp only [t1]; rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc2_ge)))]
        have h1 := mul_le_mul (mul_le_mul hA_diff hinvsqc2_le (by positivity) (by positivity)) hω2.2.1 (abs_nonneg _) (by positivity)
        linarith only [h1]
      have ht2 : |t2| ≤ M_A0 * L_invSqC * δ * ‖ω₁ - ω₂‖ := by
        dsimp only [t2]; rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (mul_le_mul hA1_le hinvSqC_diff (abs_nonneg _) (by positivity)) (le_trans hω2.2.1 hδ_le1) (abs_nonneg _) (by positivity)
        linarith only [h1]
      have ht3 : |t3| ≤ M_A0 * M_invSqC * δ * ‖ω₁ - ω₂‖ := by
        dsimp only [t3]; rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc1_ge)))]
        have h1 := mul_le_mul (mul_le_mul hA1_le hinvsqc1_le (by positivity) (by positivity)) hs_diff (abs_nonneg _) (by positivity)
        linarith only [h1]
      change |(t1 + t2) + t3| ≤ _
      linarith only [abs_add_le (t1 + t2) t3, abs_add_le t1 t2, ht1, ht2, ht3]
    have hpart2 : |P2| ≤ (L_sqC * 3 + M_sqC * 3 * (2 + 2 * MQ * MBi)) * δ * ‖ω₁ - ω₂‖ := by
      have ht1 : |(Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (3 * (ω₁ ⟨0, by omega⟩) ^ 2 * quadForm p ω₁)| ≤
          L_sqC * 3 * δ * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
        have hsq : |ω₁ ⟨0, by omega⟩| ^ 2 ≤ 1 := by
          have hle1 : |ω₁ ⟨0, by omega⟩| ≤ 1 := le_trans hω1.2.1 hδ_le1
          nlinarith only [hle1, abs_nonneg (ω₁ ⟨0, by omega⟩)]
        have h3 : 3 * |ω₁ ⟨0, by omega⟩| ^ 2 * |quadForm p ω₁| ≤ 3 * δ := by
          have h0 := mul_le_mul hsq hω1.2.2 (abs_nonneg _) zero_le_one
          linarith only [h0]
        have h1 := mul_le_mul hsqC_diff h3 (by positivity) (by positivity); linarith only [h1]
      have ht2 : |Real.sqrt (hypC p G ω₂) * 3 * ((ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * (ω₁ ⟨0, by omega⟩ + ω₂ ⟨0, by omega⟩) * quadForm p ω₁ +
          (ω₂ ⟨0, by omega⟩) ^ 2 * (quadForm p ω₁ - quadForm p ω₂))| ≤
          M_sqC * 3 * (2 + 2 * MQ * MBi) * δ * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (hypC p G ω₂) * 3)]
        have ha : |(ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * (ω₁ ⟨0, by omega⟩ + ω₂ ⟨0, by omega⟩) * quadForm p ω₁| ≤ 2 * δ * ‖ω₁ - ω₂‖ := by
          rw [abs_mul, abs_mul]
          have hsum : |ω₁ ⟨0, by omega⟩ + ω₂ ⟨0, by omega⟩| ≤ 2 := by
            linarith only [abs_add_le (ω₁ ⟨0, by omega⟩) (ω₂ ⟨0, by omega⟩), hω1.2.1, hω2.2.1, hδ_le1]
          have h1 := mul_le_mul (mul_le_mul hs_diff hsum (abs_nonneg _) (norm_nonneg _)) hω1.2.2 (abs_nonneg _) (by positivity)
          linarith only [h1]
        have hb : |(ω₂ ⟨0, by omega⟩) ^ 2 * (quadForm p ω₁ - quadForm p ω₂)| ≤ 2 * MQ * MBi * δ * ‖ω₁ - ω₂‖ := by
          rw [abs_mul, abs_pow]
          have hsq : |ω₂ ⟨0, by omega⟩| ^ 2 ≤ δ := by
            have hle1 : |ω₂ ⟨0, by omega⟩| ≤ 1 := le_trans hω2.2.1 hδ_le1
            nlinarith only [hω2.2.1, hle1, abs_nonneg (ω₂ ⟨0, by omega⟩)]
          have h1 := mul_le_mul hsq hq_diff (abs_nonneg _) (le_of_lt hδ_pos); linarith only [h1]
        have hsum := le_trans (abs_add_le _ _) (add_le_add ha hb)
        have hmul := mul_le_mul (by linarith only [hsqc2_le] : Real.sqrt (hypC p G ω₂) * 3 ≤ M_sqC * 3) hsum (abs_nonneg _) (by positivity)
        linarith only [hmul]
      exact le_trans (abs_add_le _ _) (by linarith only [ht1, ht2])
    have hpart3 : |P3| ≤ Real.sqrt (hypA G) * 6 * (1 + 2 * 2 * MQ * MBi) * δ * ‖ω₁ - ω₂‖ := by
      dsimp only [P3]
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hsq_a_pos, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have ha : |(ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * (quadForm p ω₁) ^ 2| ≤ δ * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_pow]
        have hsq : |quadForm p ω₁| ^ 2 ≤ δ := by
          have hle1 : |quadForm p ω₁| ≤ 1 := le_trans hω1.2.2 hδ_le1
          nlinarith only [hω1.2.2, hle1, abs_nonneg (quadForm p ω₁)]
        have h1 := mul_le_mul hs_diff hsq (sq_nonneg _) (norm_nonneg _); linarith only [h1]
      have hb : |ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂) * (quadForm p ω₁ + quadForm p ω₂)| ≤
          2 * 2 * MQ * MBi * δ * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_mul]
        have hsum : |quadForm p ω₁ + quadForm p ω₂| ≤ 2 := by
          linarith only [abs_add_le (quadForm p ω₁) (quadForm p ω₂), hω1.2.2, hω2.2.2, hδ_le1]
        have h1 := mul_le_mul (mul_le_mul hω2.2.1 hq_diff (abs_nonneg _) (le_of_lt hδ_pos)) hsum (abs_nonneg _) (by positivity)
        linarith only [h1]
      have hsum := le_trans (abs_add_le _ _) (add_le_add ha hb)
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Real.sqrt (hypA G) * 6)
      linarith only [hmul]
    dsimp only [C_nl]
    linarith only [abs_sub (P1 + P2) P3, abs_add_le P1 P2, hpart1, hpart2, hpart3]
  -- 2. `|remEta r₁ ω₁| ≤ M_H`:
  let B1 := dotProduct (G *ᵥ gradQ p ω₁) (gradQ p (remOmega B r₁ ω₁))
  let B2 := dotProduct (G *ᵥ gradQ p ω₂) (gradQ p (remOmega B r₂ ω₂))
  have hB1_le : |B1| ≤ (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) := by
    have h1 := abs_dotProduct_le (G *ᵥ gradQ p ω₁) (gradQ p (remOmega B r₁ ω₁))
    have h2 : ‖gradQ p (remOmega B r₁ ω₁)‖ ≤ 2 * MQ * M_remW :=
      le_trans (hgradQ_norm _) (mul_le_mul_of_nonneg_left hremW1_n (by positivity))
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hGg1 (Nat.cast_nonneg d)) h2 (norm_nonneg _) (by positivity)
    dsimp only [B1]; linarith only [h1, h3]
  have hH1_le : |remEta B G sgn r₁ ω₁| ≤ M_H := by
    let Q1 := B1 / Real.sqrt (hypC p G ω₁) * ω₁ ⟨0, by omega⟩
    let Q2 := Real.sqrt (hypC p G ω₁) * remOmega B r₁ ω₁ ⟨0, by omega⟩
    let Q3 := sgn * Real.sqrt (hypA G) * dotProduct (gradQ p ω₁) (remOmega B r₁ ω₁)
    have hrew : remEta B G sgn r₁ ω₁ = (Q1 + Q2) - Q3 := by unfold remEta; rfl
    rw [hrew]
    have ht1 : |Q1| ≤ (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * M_invSqC * MBi := by
      dsimp only [Q1]; rw [div_eq_mul_one_div, abs_mul, abs_mul, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc1_ge)))]
      have hs1 : |ω₁ ⟨0, by omega⟩| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₁ _) hω1_n
      exact mul_le_mul (mul_le_mul hB1_le hinvsqc1_le (by positivity) (by positivity)) hs1 (abs_nonneg _) (by positivity)
    have ht2 : |Q2| ≤ M_sqC * M_remW := by
      dsimp only [Q2]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hr0 : |remOmega B r₁ ω₁ ⟨0, by omega⟩| ≤ M_remW := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (remOmega B r₁ ω₁) _) hremW1_n
      exact mul_le_mul hsqc1_le hr0 (abs_nonneg _) (by positivity)
    have ht3 : |Q3| ≤ Real.sqrt (hypA G) * (d : ℝ) * M_gradQ * M_remW := by
      dsimp only [Q3]; rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hsq_a_pos]
      have hcs := le_trans (abs_dotProduct_le (gradQ p ω₁) (remOmega B r₁ ω₁))
        (mul_le_mul (mul_le_mul_of_nonneg_left hgrad1 (Nat.cast_nonneg d)) hremW1_n (norm_nonneg _) (by positivity))
      have h0 := mul_le_mul_of_nonneg_left hcs (le_of_lt hsq_a_pos); linarith only [h0]
    dsimp only [M_H]; linarith only [abs_sub (Q1 + Q2) Q3, abs_add_le Q1 Q2, ht1, ht2, ht3]
  -- 3. `|remEta r₁ ω₁ - remEta r₂ ω₂| ≤ L_H * (|r₁ - r₂| + ‖ω₁ - ω₂‖)`:
  have hB_diff2 : |B1 - B2| ≤ (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW) + M_GgradQ * (2 * MQ * L_remW)) *
      (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
    have hrew : B1 - B2 = dotProduct (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂) (gradQ p (remOmega B r₁ ω₁)) +
        dotProduct (G *ᵥ gradQ p ω₂) (gradQ p (remOmega B r₁ ω₁) - gradQ p (remOmega B r₂ ω₂)) := by
      dsimp only [B1, B2]; rw [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    have hgr1 : ‖gradQ p (remOmega B r₁ ω₁)‖ ≤ 2 * MQ * M_remW :=
      le_trans (hgradQ_norm _) (mul_le_mul_of_nonneg_left hremW1_n (by positivity))
    have hgr_d : ‖gradQ p (remOmega B r₁ ω₁) - gradQ p (remOmega B r₂ ω₂)‖ ≤ 2 * MQ * L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      have h0 := le_trans (hgradQ_sub _ _) (mul_le_mul_of_nonneg_left hremW_diff (by positivity)); linarith only [h0]
    have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hGg_diff (Nat.cast_nonneg d)) hgr1 (norm_nonneg _) (by positivity))
    have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hGg2 (Nat.cast_nonneg d)) hgr_d (norm_nonneg _) (by positivity))
    have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hM_nn : 0 ≤ (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW)) := by positivity
    dsimp only [d] at hM_nn ⊢; nlinarith only [htri, hM_nn, abs_nonneg (r₁ - r₂), norm_nonneg (ω₁ - ω₂)]
  have hH_diff : |remEta B G sgn r₁ ω₁ - remEta B G sgn r₂ ω₂| ≤ L_H * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
    let R1 := (B1 - B2) * (1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩ +
      B1 * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩ +
      B1 * (1 / Real.sqrt (hypC p G ω₁)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)
    let R2 := (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * remOmega B r₁ ω₁ ⟨0, by omega⟩ +
      Real.sqrt (hypC p G ω₂) * (remOmega B r₁ ω₁ ⟨0, by omega⟩ - remOmega B r₂ ω₂ ⟨0, by omega⟩)
    let R3 := sgn * Real.sqrt (hypA G) * (dotProduct (gradQ p ω₁ - gradQ p ω₂) (remOmega B r₁ ω₁) +
      dotProduct (gradQ p ω₂) (remOmega B r₁ ω₁ - remOmega B r₂ ω₂))
    have hrew : remEta B G sgn r₁ ω₁ - remEta B G sgn r₂ ω₂ = (R1 + R2) - R3 := by
      unfold remEta; dsimp only [R1, R2, R3, B1, B2]; rw [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    have hs2 : |ω₂ ⟨0, by omega⟩| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₂ _) hω2_n
    have hr0_1 : |remOmega B r₁ ω₁ ⟨0, by omega⟩| ≤ M_remW := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (remOmega B r₁ ω₁) _) hremW1_n
    have hr0_d : |remOmega B r₁ ω₁ ⟨0, by omega⟩ - remOmega B r₂ ω₂ ⟨0, by omega⟩| ≤ L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖) :=
      le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (remOmega B r₁ ω₁ - remOmega B r₂ ω₂) _) hremW_diff
    have hp1 : |R1| ≤ ((d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW) + M_GgradQ * (2 * MQ * L_remW)) * M_invSqC * MBi +
        (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * (L_invSqC * MBi + M_invSqC)) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      let t1 := (B1 - B2) * (1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩
      let t2 := B1 * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)) * ω₂ ⟨0, by omega⟩
      let t3 := B1 * (1 / Real.sqrt (hypC p G ω₁)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)
      have ht1 : |t1| ≤ (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW) + M_GgradQ * (2 * MQ * L_remW)) * M_invSqC * MBi * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        dsimp only [t1]; rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc2_ge)))]
        have h1 := mul_le_mul (mul_le_mul hB_diff2 hinvsqc2_le (by positivity) (by positivity)) hs2 (abs_nonneg _) (by positivity)
        linarith only [h1]
      have ht2 : |t2| ≤ (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * (L_invSqC * MBi) * ‖ω₁ - ω₂‖ := by
        dsimp only [t2]; rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (mul_le_mul hB1_le hinvSqC_diff (abs_nonneg _) (by positivity)) hs2 (abs_nonneg _) (by positivity)
        linarith only [h1]
      have ht3 : |t3| ≤ (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * M_invSqC * ‖ω₁ - ω₂‖ := by
        dsimp only [t3]; rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc1_ge)))]
        have h1 := mul_le_mul (mul_le_mul hB1_le hinvsqc1_le (by positivity) (by positivity)) hs_diff (abs_nonneg _) (by positivity)
        linarith only [h1]
      have hnn : 0 ≤ (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * (L_invSqC * MBi + M_invSqC) := by positivity
      change |(t1 + t2) + t3| ≤ _
      nlinarith only [abs_add_le (t1 + t2) t3, abs_add_le t1 t2, ht1, ht2, ht3, hnn, abs_nonneg (r₁ - r₂)]
    have hp2 : |R2| ≤ (L_sqC * M_remW + M_sqC * L_remW) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      have ht1 : |(Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * remOmega B r₁ ω₁ ⟨0, by omega⟩| ≤
          L_sqC * M_remW * ‖ω₁ - ω₂‖ := by
        rw [abs_mul]; have h0 := mul_le_mul hsqC_diff hr0_1 (abs_nonneg _) (by positivity); linarith only [h0]
      have ht2 : |Real.sqrt (hypC p G ω₂) * (remOmega B r₁ ω₁ ⟨0, by omega⟩ - remOmega B r₂ ω₂ ⟨0, by omega⟩)| ≤
          M_sqC * L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h0 := mul_le_mul hsqc2_le hr0_d (abs_nonneg _) (by positivity); linarith only [h0]
      have htri := le_trans (abs_add_le _ _) (add_le_add ht1 ht2)
      have hnn : 0 ≤ L_sqC * M_remW := by positivity
      nlinarith only [htri, hnn, abs_nonneg (r₁ - r₂)]
    have hp3 : |R3| ≤ Real.sqrt (hypA G) * (d : ℝ) * (2 * MQ * M_remW + M_gradQ * L_remW) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      dsimp only [R3]; rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hsq_a_pos]
      have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left (hgradQ_sub ω₁ ω₂) (Nat.cast_nonneg d)) hremW1_n (norm_nonneg _) (by positivity))
      have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hgrad2 (Nat.cast_nonneg d)) hremW_diff (norm_nonneg _) (by positivity))
      have hsum := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      have hnn : 0 ≤ Real.sqrt (hypA G) * (d : ℝ) * (2 * MQ * M_remW) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hsq_a_pos)
      dsimp only [d] at hnn ⊢; nlinarith only [hmul, hnn, abs_nonneg (r₁ - r₂)]
    dsimp only [L_H]
    linarith only [abs_sub (R1 + R2) R3, abs_add_le R1 R2, hp1, hp2, hp3]
  exact ⟨hnl_diff, hH1_le, hH_diff⟩

set_option maxHeartbeats 2400000 in
/-- Uniform algebraic drift & Lipschitz bounds on `ZNbhd p M δ` (`δ ≤ δ₀`), factored out
of `ZSet_trapped_cone_ineq` to keep kernel checking fast and modular. -/
private lemma ZSet_trapped_step_bounds {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) :
    let R := mkSPDRoot B.hM.1
    let G := R.S
    ∃ (c_min lam_min δ_Z δ₀ M_sqC M_H C_1 C_lin C_2 M_E C_r2 : ℝ),
      0 < c_min ∧ 0 < lam_min ∧ 0 < δ_Z ∧ 0 < δ₀ ∧ δ₀ < B.r₀ ∧ δ₀ ≤ δ_Z ∧
      0 < M_sqC ∧ 0 < M_H ∧ 0 < C_1 ∧ 0 < C_lin ∧ 0 < C_2 ∧ 0 < M_E ∧ 0 < C_r2 ∧
      (∀ ω ∈ ZNbhd p M δ_Z, c_min ≤ hypC p G ω ∧ Real.sqrt (hypC p G ω) ≤ M_sqC ∧
        lam_min ≤ Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω|) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin (1 + k₀ + k₂) → ℝ},
          0 < r₁ → r₁ < δ → 0 < r₂ → r₂ < δ →
          ω₁ ∈ ZNbhd p M δ → ω₂ ∈ ZNbhd p M δ →
          (|(lamPlus p G ω₁ - lamPlus p G ω₂) * etaPlus p G ω₂ +
              (nonlinEta p G 1 ω₁ - nonlinEta p G 1 ω₂) +
              (r₁ - r₂) * remEta B G 1 r₁ ω₁ +
              r₂ * (remEta B G 1 r₁ ω₁ - remEta B G 1 r₂ ω₂)| ≤
            C_1 * δ * ‖ω₁ - ω₂‖ + (M_H + C_1 * δ) * |r₁ - r₂|) ∧
          (|-(lamMinus p G ω₁ - lamMinus p G ω₂) * etaMinus p G ω₂ +
              (nonlinEta p G (-1) ω₁ - nonlinEta p G (-1) ω₂) +
              (r₁ - r₂) * remEta B G (-1) r₁ ω₁ +
              r₂ * (remEta B G (-1) r₁ ω₁ - remEta B G (-1) r₂ ω₂)| ≤
            C_1 * δ * ‖ω₁ - ω₂‖ + (M_H + C_1 * δ) * |r₁ - r₂|) ∧
          (‖(driftOmega0 p G ω₁ + r₁ • remOmega B r₁ ω₁) - (driftOmega0 p G ω₂ + r₂ • remOmega B r₂ ω₂)‖ ≤
            C_lin * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) +
            C_2 * δ * ‖ω₁ - ω₂‖ + M_E * |r₁ - r₂|) ∧
          (|r₁ * (-3 * ω₁ ⟨0, by omega⟩ * quadForm p ω₁ + r₁ * dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)) -
              r₂ * (-3 * ω₂ ⟨0, by omega⟩ * quadForm p ω₂ + r₂ * dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂))| ≤
            C_r2 * δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
  intro R G
  let d : ℕ := 1 + k₀ + k₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hG : IsSymmPosDef G := R.S_isSymmPosDef
  have ha_pos : 0 < hypA G := M00_pos hG
  have hsq_a_pos : 0 < Real.sqrt (hypA G) := Real.sqrt_pos.mpr ha_pos
  obtain ⟨c_min, lam_min, δ_Z, hc_min, hlam_min, hδZ_pos, hZ_hyp⟩ := ZSet_uniform_hyperbolicity p B.hM.1
  have hsq_cmin_pos : 0 < Real.sqrt c_min := Real.sqrt_pos.mpr hc_min
  -- Uniform polynomial/matrix bounds on the compact ellipsoid `E_M`:
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  let MM : ℝ := ∑ i : Fin d, ∑ j : Fin d, |M i j| + 1
  let MG : ℝ := ∑ i : Fin d, ∑ j : Fin d, |G i j| + 1
  let MQ : ℝ := ∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1
  have hMBi_pos : 0 < MBi := by positivity
  have hMM_pos : 0 < MM := by positivity
  have hMG_pos : 0 < MG := by positivity
  have hMQ_pos : 0 < MQ := by positivity
  have hMrem_nn : 0 ≤ B.M_rem := B.hM_rem
  have hLrem_nn : 0 ≤ B.L_rem := B.hL_rem
  have hω_norm : ∀ ω : Fin d → ℝ, dotProduct ω (M *ᵥ ω) = 1 → ‖ω‖ ≤ MBi := fun ω hω => by
    have hu : dotProduct (R.B *ᵥ ω) (R.B *ᵥ ω) = 1 := by rw [R.dot_B]; exact hω
    have h1 : ω = R.Binv *ᵥ (R.B *ᵥ ω) := by rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    rw [h1]
    have h2 := mulVec_norm_le R.Binv (R.B *ᵥ ω)
    have h3 : ‖R.B *ᵥ ω‖ ≤ 1 := unit_norm_le_one_gen hu
    exact le_trans h2 (by simpa [mul_one] using mul_le_mul_of_nonneg_left h3 (le_of_lt hMBi_pos))
  have hgradQ_norm : ∀ v : Fin d → ℝ, ‖gradQ p v‖ ≤ 2 * MQ * ‖v‖ := fun v => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    simp only [gradQ, Real.norm_eq_abs]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, abs_zero]; positivity
    · simp only [hj, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hq : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
        have hmem := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨j.val - 1, by omega⟩)
        dsimp only [MQ]; linarith
      have hv : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      have hmul := mul_le_mul hq hv (abs_nonneg _) (le_of_lt hMQ_pos)
      linarith
  have hgradQ_sub : ∀ u v : Fin d → ℝ, ‖gradQ p u - gradQ p v‖ ≤ 2 * MQ * ‖u - v‖ := fun u v => by
    have hrew : gradQ p u - gradQ p v = gradQ p (u - v) := by
      have := gradQ_add p (u - v) v; rw [sub_add_cancel] at this; ext j; have hj := congr_fun this j; simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith
    rw [hrew]; exact hgradQ_norm (u - v)
  -- Uniform bounds & Lipschitz constants on `ZNbhd p M δ` (`δ ≤ min δ_Z (min 1 (B.r₀ / 2))`):
  let δ₀ : ℝ := min δ_Z (min 1 (B.r₀ / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min hδZ_pos (lt_min one_pos (half_pos B.hr₀))
  have hδ₀_leZ : δ₀ ≤ δ_Z := min_le_left _ _
  have hδ₀_le1 : δ₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₀_r0 : δ₀ < B.r₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self B.hr₀)
  -- Bounds for `hypC`, `hypB`, `√c`, `1/√c`, `lamPlus/Minus`, `driftOmega0`, `remOmega`, `nonlinEta`, `remEta`:
  let M_gradQ : ℝ := 2 * MQ * MBi
  have hMgradQ_pos : 0 < M_gradQ := by positivity
  let M_C : ℝ := (d : ℝ) * M_gradQ * (MG * M_gradQ) + 1
  have hMC_pos : 0 < M_C := by positivity
  let L_C : ℝ := 2 * (d : ℝ) * MG * (2 * MQ) * M_gradQ + 1
  have hLC_pos : 0 < L_C := by positivity
  let L_B : ℝ := (d : ℝ) * MG * (2 * MQ) + 1
  have hLB_pos : 0 < L_B := by positivity
  let L_sqC : ℝ := (1 / (2 * Real.sqrt c_min)) * L_C + 1
  have hLsqC_pos : 0 < L_sqC := by positivity
  let L_invSqC : ℝ := (1 / (2 * c_min * Real.sqrt c_min)) * L_C + 1
  have hLinvSqC_pos : 0 < L_invSqC := by positivity
  let M_sqC : ℝ := Real.sqrt M_C + 1
  have hMsqC_pos : 0 < M_sqC := by positivity
  let M_invSqC : ℝ := 1 / Real.sqrt c_min + 1
  have hMinvSqC_pos : 0 < M_invSqC := by positivity
  let M_e0 : ℝ := MG + 1
  let M_GgradQ : ℝ := MG * M_gradQ + 1
  have hMGgradQ_pos : 0 < M_GgradQ := by positivity
  let M_remW : ℝ := B.M_rem + (d : ℝ) * MM * MBi * B.M_rem * MBi + 1
  have hMremW_pos : 0 < M_remW := by positivity
  let L_remW : ℝ := B.L_rem + (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * MBi + (d : ℝ) * MM * MBi * B.M_rem + 1
  have hLremW_pos : 0 < L_remW := by positivity
  let M_H : ℝ := (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * M_invSqC * MBi + M_sqC * M_remW + Real.sqrt (hypA G) * (d : ℝ) * M_gradQ * M_remW + 1
  have hMH_pos : 0 < M_H := by positivity
  let L_lam : ℝ := Real.sqrt (hypA G) * L_sqC + L_B
  have hLlam_pos : 0 < L_lam := by positivity
  let M_eta : ℝ := M_sqC + Real.sqrt (hypA G)
  have hMeta_pos : 0 < M_eta := by positivity
  let M_D0 : ℝ := MG + M_GgradQ + 3 * MBi + 1
  have hMD0_pos : 0 < M_D0 := by positivity
  let L_D0 : ℝ := MG * (2 * MQ * MBi) + M_GgradQ + MG * (2 * MQ) + 3 * (MBi + 2 * MQ * MBi * MBi + MBi) + 1
  have hLD0_pos : 0 < L_D0 := by positivity
  let M_A0 : ℝ := (d : ℝ) * M_GgradQ * (2 * MQ * M_D0)
  have hMA0_pos : 0 < M_A0 := by positivity
  let L_A0 : ℝ := (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_D0) + M_GgradQ * (2 * MQ * L_D0))
  have hLA0_pos : 0 < L_A0 := by positivity
  let C_nl : ℝ := (L_A0 * M_invSqC + M_A0 * L_invSqC + M_A0 * M_invSqC) +
    (L_sqC * 3 + M_sqC * 3 * (2 + 2 * MQ * MBi)) +
    Real.sqrt (hypA G) * 6 * (1 + 2 * 2 * MQ * MBi)
  have hCnl_pos : 0 < C_nl := by positivity
  let L_H : ℝ := (d : ℝ) * (MG * (2 * MQ) * (2 * MQ * M_remW) + M_GgradQ * (2 * MQ * L_remW)) * M_invSqC * MBi +
    (d : ℝ) * M_GgradQ * (2 * MQ * M_remW) * (L_invSqC * MBi + M_invSqC) +
    (L_sqC * M_remW + M_sqC * L_remW) +
    Real.sqrt (hypA G) * (d : ℝ) * (2 * MQ * M_remW + M_gradQ * L_remW)
  have hLH_pos : 0 < L_H := by positivity
  let C_1 : ℝ := L_lam * M_eta + C_nl + L_H + 1
  let C_lin : ℝ := MG / (2 * Real.sqrt (hypA G)) + M_GgradQ / (2 * Real.sqrt c_min) + 1
  let C_2 : ℝ := M_GgradQ * (M_sqC + Real.sqrt (hypA G)) * L_invSqC + MG * (2 * MQ) +
    3 * (MBi + 2 * MQ * MBi * MBi + MBi) + L_remW + 1
  let M_E : ℝ := M_remW + L_remW + 1
  let C_r2 : ℝ := 3 + (d : ℝ) * MM * MBi * B.M_rem + 3 * (1 + 2 * MQ * MBi) +
    (d : ℝ) * MM * MBi * B.M_rem + (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) + 1
  have hZ_hyp' : ∀ ω ∈ ZNbhd p M δ_Z, c_min ≤ hypC p G ω ∧ Real.sqrt (hypC p G ω) ≤ M_sqC ∧
      lam_min ≤ Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω| := fun ω hω => by
    have h1 := hZ_hyp ω hω
    have hωn : ‖ω‖ ≤ MBi := hω_norm ω hω.1
    have hg : ‖gradQ p ω‖ ≤ M_gradQ := le_trans (hgradQ_norm ω) (mul_le_mul_of_nonneg_left hωn (by positivity))
    have hGg : ‖G *ᵥ gradQ p ω‖ ≤ MG * M_gradQ := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hg (by positivity))
    have hc : hypC p G ω ≤ M_C := by
      have ha := le_trans (le_abs_self _) (abs_dotProduct_le (gradQ p ω) (G *ᵥ gradQ p ω))
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg d)) hGg (norm_nonneg _) (by positivity)
      dsimp only [hypC, M_C]; linarith only [ha, hb]
    exact ⟨h1.1, by dsimp only [M_sqC]; linarith only [Real.sqrt_le_sqrt hc], h1.2⟩
  refine ⟨c_min, lam_min, δ_Z, δ₀, M_sqC, M_H, C_1, C_lin, C_2, M_E, C_r2,
    hc_min, hlam_min, hδZ_pos, hδ₀_pos, hδ₀_r0, hδ₀_leZ, hMsqC_pos, hMH_pos,
    by positivity, by positivity, by positivity, by positivity, by positivity, hZ_hyp', ?_⟩
  · intro δ hδ_pos hδ_le r₁ r₂ ω₁ ω₂ hr1_pos hr1_lt hr2_pos hr2_lt hω1 hω2
    have hδ_le1 : δ ≤ 1 := le_trans hδ_le hδ₀_le1
    have hω1_Z : ω₁ ∈ ZNbhd p M δ_Z := ⟨hω1.1, le_trans hω1.2.1 (le_trans hδ_le hδ₀_leZ), le_trans hω1.2.2 (le_trans hδ_le hδ₀_leZ)⟩
    have hω2_Z : ω₂ ∈ ZNbhd p M δ_Z := ⟨hω2.1, le_trans hω2.2.1 (le_trans hδ_le hδ₀_leZ), le_trans hω2.2.2 (le_trans hδ_le hδ₀_leZ)⟩
    have hc1_ge : c_min ≤ hypC p G ω₁ := (hZ_hyp ω₁ hω1_Z).1
    have hc2_ge : c_min ≤ hypC p G ω₂ := (hZ_hyp ω₂ hω2_Z).1
    have hω1_n : ‖ω₁‖ ≤ MBi := hω_norm ω₁ hω1.1
    have hω2_n : ‖ω₂‖ ≤ MBi := hω_norm ω₂ hω2.1
    have hr1_r0 : r₁ < B.r₀ := lt_of_lt_of_le hr1_lt (le_trans hδ_le (le_of_lt hδ₀_r0))
    have hr2_r0 : r₂ < B.r₀ := lt_of_lt_of_le hr2_lt (le_trans hδ_le (le_of_lt hδ₀_r0))
    have hgrad1 : ‖gradQ p ω₁‖ ≤ M_gradQ := le_trans (hgradQ_norm ω₁) (mul_le_mul_of_nonneg_left hω1_n (by positivity))
    have hgrad2 : ‖gradQ p ω₂‖ ≤ M_gradQ := le_trans (hgradQ_norm ω₂) (mul_le_mul_of_nonneg_left hω2_n (by positivity))
    have hGg1 : ‖G *ᵥ gradQ p ω₁‖ ≤ M_GgradQ := by
      have := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgrad1 (by positivity : 0 ≤ MG))
      dsimp only [M_GgradQ]; linarith
    have hGg2 : ‖G *ᵥ gradQ p ω₂‖ ≤ M_GgradQ := by
      have := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgrad2 (by positivity : 0 ≤ MG))
      dsimp only [M_GgradQ]; linarith
    have hGg_diff : ‖G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂‖ ≤ MG * (2 * MQ) * ‖ω₁ - ω₂‖ := by
      rw [← mulVec_sub]
      calc ‖G *ᵥ (gradQ p ω₁ - gradQ p ω₂)‖ ≤ MG * ‖gradQ p ω₁ - gradQ p ω₂‖ := mulVec_norm_le G _
        _ ≤ MG * (2 * MQ * ‖ω₁ - ω₂‖) := mul_le_mul_of_nonneg_left (hgradQ_sub ω₁ ω₂) (by positivity)
        _ = _ := by ring
    have hc1_le : hypC p G ω₁ ≤ M_C := by
      have h1 := le_trans (le_abs_self _) (abs_dotProduct_le (gradQ p ω₁) (G *ᵥ gradQ p ω₁))
      have h2 : ‖G *ᵥ gradQ p ω₁‖ ≤ MG * M_gradQ := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgrad1 (by positivity))
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hgrad1 (Nat.cast_nonneg d)) h2 (norm_nonneg _) (by positivity)
      dsimp only [hypC, M_C]; linarith
    have hc2_le : hypC p G ω₂ ≤ M_C := by
      have h1 := le_trans (le_abs_self _) (abs_dotProduct_le (gradQ p ω₂) (G *ᵥ gradQ p ω₂))
      have h2 : ‖G *ᵥ gradQ p ω₂‖ ≤ MG * M_gradQ := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgrad2 (by positivity))
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hgrad2 (Nat.cast_nonneg d)) h2 (norm_nonneg _) (by positivity)
      dsimp only [hypC, M_C]; linarith
    have hsqc1_le : Real.sqrt (hypC p G ω₁) ≤ M_sqC := by dsimp only [M_sqC]; linarith [Real.sqrt_le_sqrt hc1_le]
    have hsqc2_le : Real.sqrt (hypC p G ω₂) ≤ M_sqC := by dsimp only [M_sqC]; linarith [Real.sqrt_le_sqrt hc2_le]
    have hinvsqc1_le : 1 / Real.sqrt (hypC p G ω₁) ≤ M_invSqC := by
      have := div_le_div_of_nonneg_left zero_le_one hsq_cmin_pos (Real.sqrt_le_sqrt hc1_ge)
      dsimp only [M_invSqC]; linarith
    have hinvsqc2_le : 1 / Real.sqrt (hypC p G ω₂) ≤ M_invSqC := by
      have := div_le_div_of_nonneg_left zero_le_one hsq_cmin_pos (Real.sqrt_le_sqrt hc2_ge)
      dsimp only [M_invSqC]; linarith
    have hC_diff : |hypC p G ω₁ - hypC p G ω₂| ≤ L_C * ‖ω₁ - ω₂‖ := by
      have hrew : hypC p G ω₁ - hypC p G ω₂ =
          dotProduct (gradQ p ω₁ - gradQ p ω₂) (G *ᵥ gradQ p ω₁) +
          dotProduct (gradQ p ω₂) (G *ᵥ (gradQ p ω₁ - gradQ p ω₂)) := by
        unfold hypC; rw [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
      rw [hrew]
      have hGg1' : ‖G *ᵥ gradQ p ω₁‖ ≤ MG * M_gradQ := le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgrad1 (by positivity))
      have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left (hgradQ_sub ω₁ ω₂) (Nat.cast_nonneg d)) hGg1' (norm_nonneg _) (by positivity))
      have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hgrad2 (Nat.cast_nonneg d))
        (le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left (hgradQ_sub ω₁ ω₂) (by positivity))) (norm_nonneg _) (by positivity))
      have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      dsimp only [L_C]; nlinarith only [htri, norm_nonneg (ω₁ - ω₂)]
    have hB_diff : |hypB p G ω₁ - hypB p G ω₂| ≤ L_B * ‖ω₁ - ω₂‖ := by
      have hrew : hypB p G ω₁ - hypB p G ω₂ =
          dotProduct (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1) (gradQ p ω₁ - gradQ p ω₂) := by
        unfold hypB; rw [dotProduct_sub]
      rw [hrew]
      have he0_n : ‖G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)‖ ≤ MG := by
        have h1 : ‖Pi.single (M := fun _ => ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ ≤ 1 := by
          have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
          rw [h0, pi_norm_le_iff_of_nonneg zero_le_one]; intro j
          by_cases hj : j = 0
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        exact le_trans (mulVec_norm_le G _) (by simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ MG))
      have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left he0_n (Nat.cast_nonneg d)) (hgradQ_sub ω₁ ω₂) (norm_nonneg _) (by positivity))
      dsimp only [L_B]; nlinarith only [h1, norm_nonneg (ω₁ - ω₂)]
    obtain ⟨hsqc_lip, hinvsqc_lip⟩ := sqrt_lip_on_lower hc_min hc1_ge hc2_ge
    have hsqC_diff : |Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)| ≤ L_sqC * ‖ω₁ - ω₂‖ := by
      have h := le_trans hsqc_lip (mul_le_mul_of_nonneg_left hC_diff (by positivity))
      dsimp only [L_sqC]; nlinarith only [h, norm_nonneg (ω₁ - ω₂)]
    have hinvSqC_diff : |1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)| ≤ L_invSqC * ‖ω₁ - ω₂‖ := by
      have h := le_trans hinvsqc_lip (mul_le_mul_of_nonneg_left hC_diff (by positivity))
      dsimp only [L_invSqC]; nlinarith only [h, norm_nonneg (ω₁ - ω₂)]
    have hq_diff : |quadForm p ω₁ - quadForm p ω₂| ≤ 2 * MQ * MBi * ‖ω₁ - ω₂‖ := by
      have hrew : quadForm p ω₁ - quadForm p ω₂ =
          ∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
            (ω₁ ⟨1 + i.val, by omega⟩ + ω₂ ⟨1 + i.val, by omega⟩) := by
        unfold quadForm; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      calc |∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
              (ω₁ ⟨1 + i.val, by omega⟩ + ω₂ ⟨1 + i.val, by omega⟩)|
          ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
              (ω₁ ⟨1 + i.val, by omega⟩ + ω₂ ⟨1 + i.val, by omega⟩)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| * (‖ω₁ - ω₂‖ * (2 * MBi)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hd1 : |ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩| ≤ ‖ω₁ - ω₂‖ := by
              simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) _
            have hs1 : |ω₁ ⟨1 + i.val, by omega⟩ + ω₂ ⟨1 + i.val, by omega⟩| ≤ 2 * MBi := by
              have h1 : |ω₁ ⟨1 + i.val, by omega⟩| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₁ _) hω1_n
              have h2 : |ω₂ ⟨1 + i.val, by omega⟩| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₂ _) hω2_n
              linarith [abs_add_le (ω₁ ⟨1 + i.val, by omega⟩) (ω₂ ⟨1 + i.val, by omega⟩)]
            exact mul_le_mul hd1 hs1 (abs_nonneg _) (norm_nonneg _)
        _ = (∑ i : Fin (k₀ + k₂), |p.qCoeff i|) * (‖ω₁ - ω₂‖ * (2 * MBi)) := by rw [← Finset.sum_mul]
        _ ≤ MQ * (‖ω₁ - ω₂‖ * (2 * MBi)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [MQ]; linarith) (by positivity)
        _ = 2 * MQ * MBi * ‖ω₁ - ω₂‖ := by ring
    have hs_diff : |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| ≤ ‖ω₁ - ω₂‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) _
    -- Bounds on `remOmega` and its difference:
    have hrem1_n : ‖B.rem r₁ ω₁‖ ≤ B.M_rem := B.hrem_bound (le_of_lt hr1_pos) hr1_r0 hω1.1
    have hrem2_n : ‖B.rem r₂ ω₂‖ ≤ B.M_rem := B.hrem_bound (le_of_lt hr2_pos) hr2_r0 hω2.1
    have hrem_diff : ‖B.rem r₁ ω₁ - B.rem r₂ ω₂‖ ≤ B.L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖) :=
      B.hrem_lip (le_of_lt hr1_pos) hr1_r0 (le_of_lt hr2_pos) hr2_r0 hω1.1 hω2.1
    have hMω1_n : ‖M *ᵥ ω₁‖ ≤ MM * MBi := le_trans (mulVec_norm_le M _) (mul_le_mul_of_nonneg_left hω1_n (by positivity))
    have hMω_diff : ‖M *ᵥ ω₁ - M *ᵥ ω₂‖ ≤ MM * ‖ω₁ - ω₂‖ := by rw [← mulVec_sub]; exact mulVec_norm_le M _
    have hdotM1 : |dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)| ≤ (d : ℝ) * MM * MBi * B.M_rem := by
      have h1 := abs_dotProduct_le (M *ᵥ ω₁) (B.rem r₁ ω₁)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hMω1_n (Nat.cast_nonneg d)) hrem1_n (norm_nonneg _) (by positivity)
      linarith
    have hdotM_diff : |dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)| ≤
        (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      have hrew : dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂) =
          dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁ - B.rem r₂ ω₂) + dotProduct (M *ᵥ ω₁ - M *ᵥ ω₂) (B.rem r₂ ω₂) := by
        rw [dotProduct_sub, sub_dotProduct]; ring
      rw [hrew]
      have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hMω1_n (Nat.cast_nonneg d)) hrem_diff (norm_nonneg _) (by positivity))
      have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hMω_diff (Nat.cast_nonneg d)) hrem2_n (norm_nonneg _) (by positivity))
      have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      have hnn : 0 ≤ (d : ℝ) * MM * B.M_rem := by have := B.hM_rem; positivity
      have hle_sum : (d : ℝ) * (MM * MBi) * (B.L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) + (d : ℝ) * (MM * ‖ω₁ - ω₂‖) * B.M_rem ≤
          (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        nlinarith only [hnn, abs_nonneg (r₁ - r₂)]
      dsimp only [d] at hle_sum ⊢; linarith only [htri, hle_sum]
    have hremW1_n : ‖remOmega B r₁ ω₁‖ ≤ M_remW := by
      unfold remOmega
      have h1 : ‖dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) • ω₁‖ ≤ (d : ℝ) * MM * MBi * B.M_rem * MBi := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdotM1 hω1_n (norm_nonneg _) (by have := B.hM_rem; positivity)
      have h2 := le_trans (norm_sub_le _ _) (add_le_add hrem1_n h1)
      dsimp only [M_remW]; linarith
    have hremW_diff : ‖remOmega B r₁ ω₁ - remOmega B r₂ ω₂‖ ≤ L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      have hrew : remOmega B r₁ ω₁ - remOmega B r₂ ω₂ =
          (B.rem r₁ ω₁ - B.rem r₂ ω₂) -
          (dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)) • ω₂ -
          (dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)) • (ω₁ - ω₂) := by
        unfold remOmega; ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      have h2 : ‖(dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)) • ω₂‖ ≤
          (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) * MBi := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdotM_diff hω2_n (norm_nonneg _) (by have := B.hM_rem; have := B.hL_rem; positivity)
      have h3 : ‖(dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)) • (ω₁ - ω₂)‖ ≤
          (d : ℝ) * MM * MBi * B.M_rem * ‖ω₁ - ω₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hdotM1 le_rfl (norm_nonneg _) (by have := B.hM_rem; positivity)
      have htri1 := norm_sub_le ((B.rem r₁ ω₁ - B.rem r₂ ω₂) - (dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)) • ω₂) ((dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)) • (ω₁ - ω₂))
      have htri2 := norm_sub_le (B.rem r₁ ω₁ - B.rem r₂ ω₂) ((dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)) • ω₂)
      have hnn : 0 ≤ (d : ℝ) * MM * MBi * B.M_rem := by have := B.hM_rem; positivity
      have hle_sum : B.L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖) +
          (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) * MBi +
          (d : ℝ) * MM * MBi * B.M_rem * ‖ω₁ - ω₂‖ ≤ L_remW * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        dsimp only [L_remW]; nlinarith only [hnn, abs_nonneg (r₁ - r₂), norm_nonneg (ω₁ - ω₂)]
      linarith only [htri1, htri2, hrem_diff, h2, h3, hle_sum]
    -- Bounds on `driftOmega0` (`‖v₀‖ ≤ M_D0 * δ` and `‖v₀(ω₁) - v₀(ω₂)‖ ≤ L_D0 * ‖ω₁ - ω₂‖`):
    have hGe0_n : ‖G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)‖ ≤ MG := by
      have h1 : ‖Pi.single (M := fun _ => ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ ≤ 1 := by
        have h0 : (⟨0, by omega⟩ : Fin d) = 0 := rfl
        rw [h0, pi_norm_le_iff_of_nonneg zero_le_one]; intro j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      exact le_trans (mulVec_norm_le G _) (by simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ MG))
    have hD01_n : ‖driftOmega0 p G ω₁‖ ≤ M_D0 * δ := by
      unfold driftOmega0
      have h1 : ‖(-(quadForm p ω₁)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ))‖ ≤ MG * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        have := mul_le_mul hω1.2.2 hGe0_n (norm_nonneg _) (le_of_lt hδ_pos); linarith
      have h2 : ‖(ω₁ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁)‖ ≤ M_GgradQ * δ := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul hω1.2.1 hGg1 (norm_nonneg _) (le_of_lt hδ_pos); linarith
      have h3 : ‖(3 * ω₁ ⟨0, by omega⟩ * quadForm p ω₁) • ω₁‖ ≤ 3 * MBi * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hsq : |ω₁ ⟨0, by omega⟩| * |quadForm p ω₁| ≤ δ := by
          have := mul_le_mul hω1.2.1 (le_trans hω1.2.2 hδ_le1) (abs_nonneg _) (le_of_lt hδ_pos); linarith only [this]
        have := mul_le_mul (by linarith only [hsq] : 3 * |ω₁ ⟨0, by omega⟩| * |quadForm p ω₁| ≤ 3 * δ) hω1_n (norm_nonneg _) (by positivity)
        linarith only [this]
      have htri1 := norm_add_le ((-(quadForm p ω₁)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁)) ((3 * ω₁ ⟨0, by omega⟩ * quadForm p ω₁) • ω₁)
      have htri2 := norm_sub_le ((-(quadForm p ω₁)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)))
        ((ω₁ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁))
      have hle_sum : MG * δ + M_GgradQ * δ + 3 * MBi * δ ≤ M_D0 * δ := by
        dsimp only [M_D0]; linarith only [hδ_pos]
      linarith only [htri1, htri2, h1, h2, h3, hle_sum]
    have hD0_diff_raw : ‖driftOmega0 p G ω₁ - driftOmega0 p G ω₂‖ ≤
        MG * |quadForm p ω₁ - quadForm p ω₂| + M_GgradQ * |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| +
        (MG * (2 * MQ) + 3 * (MBi + 2 * MQ * MBi * MBi + MBi)) * δ * ‖ω₁ - ω₂‖ := by
      have hrew : driftOmega0 p G ω₁ - driftOmega0 p G ω₂ =
          (-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁) -
          (ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂) +
          (3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁) • ω₁ +
          (3 * ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂)) • ω₁ +
          (3 * ω₂ ⟨0, by omega⟩ * quadForm p ω₂) • (ω₁ - ω₂) := by
        unfold driftOmega0; ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      have ht1 : ‖(-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ))‖ ≤
          MG * |quadForm p ω₁ - quadForm p ω₂| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        have := mul_le_mul_of_nonneg_left hGe0_n (abs_nonneg (quadForm p ω₁ - quadForm p ω₂)); linarith
      have ht2 : ‖(ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁)‖ ≤
          M_GgradQ * |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left hGg1 (abs_nonneg (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)); linarith
      have ht3 : ‖(ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂)‖ ≤
          MG * (2 * MQ) * δ * ‖ω₁ - ω₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul hω2.2.1 hGg_diff (norm_nonneg _) (le_of_lt hδ_pos); linarith
      have ht4 : ‖(3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁) • ω₁‖ ≤
          3 * MBi * δ * ‖ω₁ - ω₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hs_diff hω1.2.2 (abs_nonneg _) (norm_nonneg _)) (by norm_num : (0 : ℝ) ≤ 3)) hω1_n (norm_nonneg _) (by positivity)
        linarith
      have ht5 : ‖(3 * ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂)) • ω₁‖ ≤
          3 * (2 * MQ * MBi * MBi) * δ * ‖ω₁ - ω₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hω2.2.1 hq_diff (abs_nonneg _) (le_of_lt hδ_pos)) (by norm_num : (0 : ℝ) ≤ 3)) hω1_n (norm_nonneg _) (by positivity)
        linarith
      have ht6 : ‖(3 * ω₂ ⟨0, by omega⟩ * quadForm p ω₂) • (ω₁ - ω₂)‖ ≤
          3 * MBi * δ * ‖ω₁ - ω₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hsq : |ω₂ ⟨0, by omega⟩| * |quadForm p ω₂| ≤ δ := by
          have := mul_le_mul hω2.2.1 (le_trans hω2.2.2 hδ_le1) (abs_nonneg _) (le_of_lt hδ_pos); linarith only [this]
        have h1 := mul_le_mul_of_nonneg_right (show 3 * |ω₂ ⟨0, by omega⟩| * |quadForm p ω₂| ≤ 3 * δ by linarith only [hsq]) (norm_nonneg (ω₁ - ω₂))
        have hMBi1 : (1 : ℝ) ≤ MBi := by dsimp only [MBi]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (R.Binv i j)]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMBi1 (by norm_num : (0 : ℝ) ≤ 3)) (mul_nonneg (le_of_lt hδ_pos) (norm_nonneg (ω₁ - ω₂)))
        linarith only [h1, h2]
      have htri1 := norm_add_le ((-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁) -
          (ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂) +
          (3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁) • ω₁ +
          (3 * ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂)) • ω₁)
        ((3 * ω₂ ⟨0, by omega⟩ * quadForm p ω₂) • (ω₁ - ω₂))
      have htri2 := norm_add_le ((-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁) -
          (ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂) +
          (3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁) • ω₁)
        ((3 * ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂)) • ω₁)
      have htri3 := norm_add_le ((-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁) -
          (ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂))
        ((3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁) • ω₁)
      have htri4 := norm_sub_le ((-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)) -
          (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁))
        ((ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁ - G *ᵥ gradQ p ω₂))
      have htri5 := norm_sub_le ((-(quadForm p ω₁ - quadForm p ω₂)) • (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ (1 : ℝ)))
        ((ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) • (G *ᵥ gradQ p ω₁))
      linarith only [htri1, htri2, htri3, htri4, htri5, ht1, ht2, ht3, ht4, ht5, ht6]
    have hD0_diff : ‖driftOmega0 p G ω₁ - driftOmega0 p G ω₂‖ ≤ L_D0 * ‖ω₁ - ω₂‖ := by
      have h1 := mul_le_mul_of_nonneg_left hq_diff (le_of_lt hMG_pos)
      have h2 := mul_le_mul_of_nonneg_left hs_diff (by positivity : 0 ≤ M_GgradQ)
      have h3 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity : 0 ≤ MG * (2 * MQ) + 3 * (MBi + 2 * MQ * MBi * MBi + MBi))
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (ω₁ - ω₂))
      dsimp only [L_D0]; nlinarith only [hD0_diff_raw, h1, h2, h4, norm_nonneg (ω₁ - ω₂)]
    -- Common helper for `sgn ∈ {1, -1}` (`|sgn| = 1`):
    have hη_bound : ∀ sgn : ℝ, |sgn| = 1 →
        |nonlinEta p G sgn ω₁ - nonlinEta p G sgn ω₂| ≤ C_nl * δ * ‖ω₁ - ω₂‖ ∧
        |remEta B G sgn r₁ ω₁| ≤ M_H ∧
        |remEta B G sgn r₁ ω₁ - remEta B G sgn r₂ ω₂| ≤ L_H * (|r₁ - r₂| + ‖ω₁ - ω₂‖) :=
      fun sgn hsgn => ZSet_nonlin_rem_bounds B ha_pos hc_min hδ_pos hδ_le1 hω1 hω2 hc1_ge hc2_ge
        hMBi_pos hMG_pos hMQ_pos hMgradQ_pos hMGgradQ_pos hMsqC_pos hMinvSqC_pos
        hLsqC_pos hLinvSqC_pos hMremW_pos hLremW_pos hMD0_pos hLD0_pos
        hgradQ_norm hgradQ_sub hω1_n hω2_n hgrad1 hgrad2 hGg1 hGg2 hGg_diff
        hsqc1_le hsqc2_le hinvsqc1_le hinvsqc2_le hsqC_diff hinvSqC_diff
        hq_diff hs_diff hremW1_n hremW_diff hD01_n hD0_diff hsgn
    -- Bounds on `lamPlus/Minus` differences and `|etaPlus/Minus ω₂|`:
    have hlamP_diff : |lamPlus p G ω₁ - lamPlus p G ω₂| ≤ L_lam * ‖ω₁ - ω₂‖ := by
      unfold lamPlus
      rw [Real.sqrt_mul (le_of_lt ha_pos), Real.sqrt_mul (le_of_lt ha_pos)]
      have hrew : Real.sqrt (hypA G) * Real.sqrt (hypC p G ω₁) - hypB p G ω₁ -
          (Real.sqrt (hypA G) * Real.sqrt (hypC p G ω₂) - hypB p G ω₂) =
          Real.sqrt (hypA G) * (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) - (hypB p G ω₁ - hypB p G ω₂) := by ring
      rw [hrew]
      have h1 : |Real.sqrt (hypA G) * (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂))| ≤ Real.sqrt (hypA G) * L_sqC * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; have := mul_le_mul_of_nonneg_left hsqC_diff (le_of_lt hsq_a_pos); linarith
      have htri := le_trans (abs_sub _ _) (add_le_add h1 hB_diff)
      dsimp only [L_lam]; linarith
    have hlamM_diff : |lamMinus p G ω₁ - lamMinus p G ω₂| ≤ L_lam * ‖ω₁ - ω₂‖ := by
      unfold lamMinus
      rw [Real.sqrt_mul (le_of_lt ha_pos), Real.sqrt_mul (le_of_lt ha_pos)]
      have hrew : Real.sqrt (hypA G) * Real.sqrt (hypC p G ω₁) + hypB p G ω₁ -
          (Real.sqrt (hypA G) * Real.sqrt (hypC p G ω₂) + hypB p G ω₂) =
          Real.sqrt (hypA G) * (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) + (hypB p G ω₁ - hypB p G ω₂) := by ring
      rw [hrew]
      have h1 : |Real.sqrt (hypA G) * (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂))| ≤ Real.sqrt (hypA G) * L_sqC * ‖ω₁ - ω₂‖ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; have := mul_le_mul_of_nonneg_left hsqC_diff (le_of_lt hsq_a_pos); linarith
      have htri := le_trans (abs_add_le _ _) (add_le_add h1 hB_diff)
      dsimp only [L_lam]; linarith
    have hetaP2_le : |etaPlus p G ω₂| ≤ M_eta * δ := by
      unfold etaPlus
      have h1 : |Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩| ≤ M_sqC * δ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_mul hsqc2_le hω2.2.1 (abs_nonneg _) (by positivity)
      have h2 : |Real.sqrt (hypA G) * quadForm p ω₂| ≤ Real.sqrt (hypA G) * δ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; exact mul_le_mul_of_nonneg_left hω2.2.2 (le_of_lt hsq_a_pos)
      have := le_trans (abs_sub _ _) (add_le_add h1 h2); dsimp only [M_eta]; linarith
    have hetaM2_le : |etaMinus p G ω₂| ≤ M_eta * δ := by
      unfold etaMinus
      have h1 : |Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩| ≤ M_sqC * δ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_mul hsqc2_le hω2.2.1 (abs_nonneg _) (by positivity)
      have h2 : |Real.sqrt (hypA G) * quadForm p ω₂| ≤ Real.sqrt (hypA G) * δ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; exact mul_le_mul_of_nonneg_left hω2.2.2 (le_of_lt hsq_a_pos)
      have := le_trans (abs_add_le _ _) (add_le_add h1 h2); dsimp only [M_eta]; linarith
    obtain ⟨hnlP, hHP, hHdP⟩ := hη_bound 1 (by norm_num)
    obtain ⟨hnlM, hHM, hHdM⟩ := hη_bound (-1) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1a) `etaPlus` drift difference:
      let t1P := (lamPlus p G ω₁ - lamPlus p G ω₂) * etaPlus p G ω₂
      let t2P := nonlinEta p G 1 ω₁ - nonlinEta p G 1 ω₂
      let t3P := (r₁ - r₂) * remEta B G 1 r₁ ω₁
      let t4P := r₂ * (remEta B G 1 r₁ ω₁ - remEta B G 1 r₂ ω₂)
      have ht1 : |t1P| ≤ L_lam * M_eta * δ * ‖ω₁ - ω₂‖ := by
        dsimp only [t1P]; rw [abs_mul]
        have h0 := mul_le_mul hlamP_diff hetaP2_le (abs_nonneg _) (by positivity)
        linarith only [h0]
      have ht3 : |t3P| ≤ M_H * |r₁ - r₂| := by
        dsimp only [t3P]; rw [abs_mul]
        have h0 := mul_le_mul_of_nonneg_left hHP (abs_nonneg (r₁ - r₂))
        linarith only [h0]
      have ht4 : |t4P| ≤ L_H * δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        dsimp only [t4P]; rw [abs_mul, abs_of_pos hr2_pos]
        have h0 := mul_le_mul (le_of_lt hr2_lt) hHdP (abs_nonneg _) (le_of_lt hδ_pos)
        linarith only [h0]
      have ht2 : |t2P| ≤ C_nl * δ * ‖ω₁ - ω₂‖ := hnlP
      have hnn1 : 0 ≤ (L_lam * M_eta + C_nl + 1) * δ := by positivity
      have hex1 : 0 ≤ δ * ‖ω₁ - ω₂‖ := mul_nonneg (le_of_lt hδ_pos) (norm_nonneg (ω₁ - ω₂))
      have hex2 : 0 ≤ (L_lam * M_eta + C_nl + 1) * δ * |r₁ - r₂| := mul_nonneg hnn1 (abs_nonneg (r₁ - r₂))
      change |((t1P + t2P) + t3P) + t4P| ≤ _
      dsimp only [C_1]
      linarith only [abs_add_le ((t1P + t2P) + t3P) t4P, abs_add_le (t1P + t2P) t3P, abs_add_le t1P t2P,
        ht1, ht2, ht3, ht4, hex1, hex2]
    · -- (1b) `etaMinus` drift difference:
      let t1M := -(lamMinus p G ω₁ - lamMinus p G ω₂) * etaMinus p G ω₂
      let t2M := nonlinEta p G (-1) ω₁ - nonlinEta p G (-1) ω₂
      let t3M := (r₁ - r₂) * remEta B G (-1) r₁ ω₁
      let t4M := r₂ * (remEta B G (-1) r₁ ω₁ - remEta B G (-1) r₂ ω₂)
      have ht1 : |t1M| ≤ L_lam * M_eta * δ * ‖ω₁ - ω₂‖ := by
        dsimp only [t1M]; rw [neg_mul, abs_neg, abs_mul]
        have h0 := mul_le_mul hlamM_diff hetaM2_le (abs_nonneg _) (by positivity)
        linarith only [h0]
      have ht3 : |t3M| ≤ M_H * |r₁ - r₂| := by
        dsimp only [t3M]; rw [abs_mul]
        have h0 := mul_le_mul_of_nonneg_left hHM (abs_nonneg (r₁ - r₂))
        linarith only [h0]
      have ht4 : |t4M| ≤ L_H * δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        dsimp only [t4M]; rw [abs_mul, abs_of_pos hr2_pos]
        have h0 := mul_le_mul (le_of_lt hr2_lt) hHdM (abs_nonneg _) (le_of_lt hδ_pos)
        linarith only [h0]
      have ht2 : |t2M| ≤ C_nl * δ * ‖ω₁ - ω₂‖ := hnlM
      have hnn1 : 0 ≤ (L_lam * M_eta + C_nl + 1) * δ := by positivity
      have hex1 : 0 ≤ δ * ‖ω₁ - ω₂‖ := mul_nonneg (le_of_lt hδ_pos) (norm_nonneg (ω₁ - ω₂))
      have hex2 : 0 ≤ (L_lam * M_eta + C_nl + 1) * δ * |r₁ - r₂| := mul_nonneg hnn1 (abs_nonneg (r₁ - r₂))
      change |((t1M + t2M) + t3M) + t4M| ≤ _
      dsimp only [C_1]
      linarith only [abs_add_le ((t1M + t2M) + t3M) t4M, abs_add_le (t1M + t2M) t3M, abs_add_le t1M t2M,
        ht1, ht2, ht3, ht4, hex1, hex2]
    · -- (2) `dω/dτ` difference in terms of `|Δη_+| + |Δη_-|`, `δ ‖Δω‖`, `|Δr|`:
      have hΔq_le : |quadForm p ω₁ - quadForm p ω₂| ≤
          (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt (hypA G)) := by
        have hid : quadForm p ω₁ - quadForm p ω₂ =
            ((etaMinus p G ω₁ - etaMinus p G ω₂) - (etaPlus p G ω₁ - etaPlus p G ω₂)) / (2 * Real.sqrt (hypA G)) := by
          unfold etaPlus etaMinus; field_simp [ne_of_gt hsq_a_pos]; ring
        rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (hypA G))]
        exact div_le_div_of_nonneg_right (by rw [add_comm]; exact abs_sub _ _) (by positivity)
      have hΔs_le : |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| ≤
          (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt c_min) +
          (M_sqC + Real.sqrt (hypA G)) * L_invSqC * δ * ‖ω₁ - ω₂‖ := by
        have hsc1_ne : Real.sqrt (hypC p G ω₁) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc1_ge))
        have hsc2_ne : Real.sqrt (hypC p G ω₂) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hc_min hc2_ge))
        have hs1_eq : ω₁ ⟨0, by omega⟩ = (etaPlus p G ω₁ + etaMinus p G ω₁) / (2 * Real.sqrt (hypC p G ω₁)) := by
          unfold etaPlus etaMinus; field_simp [hsc1_ne]; ring
        have hs2_eq : ω₂ ⟨0, by omega⟩ = (etaPlus p G ω₂ + etaMinus p G ω₂) / (2 * Real.sqrt (hypC p G ω₂)) := by
          unfold etaPlus etaMinus; field_simp [hsc2_ne]; ring
        have hrew : ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩ =
            ((etaPlus p G ω₁ - etaPlus p G ω₂) + (etaMinus p G ω₁ - etaMinus p G ω₂)) / (2 * Real.sqrt (hypC p G ω₁)) +
            ((etaPlus p G ω₂ + etaMinus p G ω₂) / 2) * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂)) := by
          rw [hs1_eq, hs2_eq]; field_simp [hsc1_ne, hsc2_ne]; ring
        rw [hrew]
        have ha : |((etaPlus p G ω₁ - etaPlus p G ω₂) + (etaMinus p G ω₁ - etaMinus p G ω₂)) / (2 * Real.sqrt (hypC p G ω₁))| ≤
            (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt c_min) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (hypC p G ω₁))]
          calc |(etaPlus p G ω₁ - etaPlus p G ω₂) + (etaMinus p G ω₁ - etaMinus p G ω₂)| / (2 * Real.sqrt (hypC p G ω₁))
              ≤ (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt (hypC p G ω₁)) :=
                div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
            _ ≤ (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt c_min) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Real.sqrt_le_sqrt hc1_ge])
        have hb : |((etaPlus p G ω₂ + etaMinus p G ω₂) / 2) * (1 / Real.sqrt (hypC p G ω₁) - 1 / Real.sqrt (hypC p G ω₂))| ≤
            (M_sqC + Real.sqrt (hypA G)) * L_invSqC * δ * ‖ω₁ - ω₂‖ := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsum2 : |etaPlus p G ω₂ + etaMinus p G ω₂| / 2 ≤ M_eta * δ := by
            have h0 := le_trans (abs_add_le (etaPlus p G ω₂) (etaMinus p G ω₂)) (add_le_add hetaP2_le hetaM2_le)
            linarith only [h0]
          have h1 := mul_le_mul hsum2 hinvSqC_diff (abs_nonneg _) (by positivity)
          dsimp only [M_eta] at h1; linarith only [h1]
        exact le_trans (abs_add_le _ _) (add_le_add ha hb)
      have hrW_diff : ‖r₁ • remOmega B r₁ ω₁ - r₂ • remOmega B r₂ ω₂‖ ≤
          (M_remW + L_remW) * |r₁ - r₂| + L_remW * δ * ‖ω₁ - ω₂‖ := by
        have hrew : r₁ • remOmega B r₁ ω₁ - r₂ • remOmega B r₂ ω₂ =
            (r₁ - r₂) • remOmega B r₁ ω₁ + r₂ • (remOmega B r₁ ω₁ - remOmega B r₂ ω₂) := by
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        have h1 : ‖(r₁ - r₂) • remOmega B r₁ ω₁‖ ≤ M_remW * |r₁ - r₂| := by
          rw [norm_smul, Real.norm_eq_abs]; have h0 := mul_le_mul_of_nonneg_left hremW1_n (abs_nonneg (r₁ - r₂)); linarith only [h0]
        have h2 : ‖r₂ • (remOmega B r₁ ω₁ - remOmega B r₂ ω₂)‖ ≤ L_remW * δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr2_pos]
          have h0 := mul_le_mul (le_of_lt hr2_lt) hremW_diff (norm_nonneg _) (le_of_lt hδ_pos); linarith only [h0]
        have htri := le_trans (norm_add_le _ _) (add_le_add h1 h2)
        have hLδ : L_remW * δ * |r₁ - r₂| ≤ L_remW * |r₁ - r₂| :=
          mul_le_mul_of_nonneg_right (by simpa [mul_one] using mul_le_mul_of_nonneg_left hδ_le1 (le_of_lt hLremW_pos)) (abs_nonneg _)
        linarith only [htri, hLδ]
      have hrew_tot : (driftOmega0 p G ω₁ + r₁ • remOmega B r₁ ω₁) - (driftOmega0 p G ω₂ + r₂ • remOmega B r₂ ω₂) =
          (driftOmega0 p G ω₁ - driftOmega0 p G ω₂) + (r₁ • remOmega B r₁ ω₁ - r₂ • remOmega B r₂ ω₂) := by
        ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hrew_tot]
      have htri := le_trans (norm_add_le _ _) (add_le_add hD0_diff_raw hrW_diff)
      have h1 := mul_le_mul_of_nonneg_left hΔq_le (le_of_lt hMG_pos)
      have h2 := mul_le_mul_of_nonneg_left hΔs_le (by positivity : 0 ≤ M_GgradQ)
      have hdiv1 : MG * ((|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt (hypA G))) =
          (MG / (2 * Real.sqrt (hypA G))) * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) := by ring
      have hdiv2 : M_GgradQ * ((|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) / (2 * Real.sqrt c_min)) =
          (M_GgradQ / (2 * Real.sqrt c_min)) * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂|) := by ring
      have hex_η : 0 ≤ |etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hex_ω : 0 ≤ δ * ‖ω₁ - ω₂‖ := mul_nonneg (le_of_lt hδ_pos) (norm_nonneg (ω₁ - ω₂))
      have hex_r : 0 ≤ |r₁ - r₂| := abs_nonneg (r₁ - r₂)
      dsimp only [C_lin, C_2, M_E]
      linarith only [htri, h1, h2, hdiv1, hdiv2, hex_η, hex_ω, hex_r]
    · -- (3) `dr/dτ` difference:
      let g1 := -3 * ω₁ ⟨0, by omega⟩ * quadForm p ω₁ + r₁ * dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)
      let g2 := -3 * ω₂ ⟨0, by omega⟩ * quadForm p ω₂ + r₂ * dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂)
      have hrew : r₁ * g1 - r₂ * g2 = (r₁ - r₂) * g1 + r₂ * (g1 - g2) := by ring
      change |r₁ * g1 - r₂ * g2| ≤ _
      rw [hrew]
      have hg1_le : |g1| ≤ (3 + (d : ℝ) * MM * MBi * B.M_rem) * δ := by
        dsimp only [g1]
        have h1 : |-3 * ω₁ ⟨0, by omega⟩ * quadForm p ω₁| ≤ 3 * δ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have h0 := mul_le_mul hω1.2.1 (le_trans hω1.2.2 hδ_le1) (abs_nonneg _) (le_of_lt hδ_pos)
          linarith only [h0]
        have h2 : |r₁ * dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)| ≤ (d : ℝ) * MM * MBi * B.M_rem * δ := by
          rw [abs_mul, abs_of_pos hr1_pos]
          have h0 := mul_le_mul (le_of_lt hr1_lt) hdotM1 (abs_nonneg _) (le_of_lt hδ_pos); linarith only [h0]
        exact le_trans (abs_add_le _ _) (by linarith only [h1, h2])
      have hg_diff : |g1 - g2| ≤ (3 * (1 + 2 * MQ * MBi) + (d : ℝ) * MM * MBi * B.M_rem +
          (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem)) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        let u1 := -3 * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) * quadForm p ω₁
        let u2 := 3 * ω₂ ⟨0, by omega⟩ * (quadForm p ω₁ - quadForm p ω₂)
        let u3 := (r₁ - r₂) * dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁)
        let u4 := r₂ * (dotProduct (M *ᵥ ω₁) (B.rem r₁ ω₁) - dotProduct (M *ᵥ ω₂) (B.rem r₂ ω₂))
        have hrew2 : g1 - g2 = ((u1 - u2) + u3) + u4 := by
          dsimp only [g1, g2, u1, u2, u3, u4]; ring
        rw [hrew2]
        have ht1 : |u1| ≤ 3 * ‖ω₁ - ω₂‖ := by
          dsimp only [u1]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hs_diff (by norm_num : (0 : ℝ) ≤ 3)) (le_trans hω1.2.2 hδ_le1) (abs_nonneg _) (by positivity)
          linarith only [h1]
        have ht2 : |u2| ≤ 3 * (2 * MQ * MBi) * ‖ω₁ - ω₂‖ := by
          dsimp only [u2]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hω2.2.1 hδ_le1) (by norm_num : (0 : ℝ) ≤ 3)) hq_diff (abs_nonneg _) (by positivity)
          linarith only [h1]
        have ht3 : |u3| ≤ (d : ℝ) * MM * MBi * B.M_rem * |r₁ - r₂| := by
          dsimp only [u3]; rw [abs_mul]; have h0 := mul_le_mul_of_nonneg_left hdotM1 (abs_nonneg (r₁ - r₂)); linarith only [h0]
        have ht4 : |u4| ≤ (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
          dsimp only [u4]; rw [abs_mul, abs_of_pos hr2_pos]
          have h0 := mul_le_mul (le_trans (le_of_lt hr2_lt) hδ_le1) hdotM_diff (abs_nonneg _) zero_le_one; linarith only [h0]
        have hnn1 : 0 ≤ 3 * (1 + 2 * MQ * MBi) * |r₁ - r₂| := mul_nonneg (by positivity) (abs_nonneg _)
        have hnn2 : 0 ≤ (d : ℝ) * MM * MBi * B.M_rem * ‖ω₁ - ω₂‖ := mul_nonneg (by positivity) (norm_nonneg _)
        linarith only [abs_add_le ((u1 - u2) + u3) u4, abs_add_le (u1 - u2) u3, abs_sub u1 u2,
          ht1, ht2, ht3, ht4, hnn1, hnn2]
      have htA : |(r₁ - r₂) * g1| ≤ (3 + (d : ℝ) * MM * MBi * B.M_rem) * δ * |r₁ - r₂| := by
        rw [abs_mul]; have h0 := mul_le_mul_of_nonneg_left hg1_le (abs_nonneg (r₁ - r₂)); linarith only [h0]
      have htB : |r₂ * (g1 - g2)| ≤ (3 * (1 + 2 * MQ * MBi) + (d : ℝ) * MM * MBi * B.M_rem +
          (d : ℝ) * MM * (MBi * B.L_rem + B.M_rem)) * δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
        rw [abs_mul, abs_of_pos hr2_pos]
        have h0 := mul_le_mul (le_of_lt hr2_lt) hg_diff (abs_nonneg _) (le_of_lt hδ_pos); linarith only [h0]
      have htri := le_trans (abs_add_le _ _) (add_le_add htA htB)
      have hnn_ω : 0 ≤ (3 + (d : ℝ) * MM * MBi * B.M_rem) * δ * ‖ω₁ - ω₂‖ := mul_nonneg (by positivity) (norm_nonneg _)
      have hex_rω : 0 ≤ δ * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := mul_nonneg (le_of_lt hδ_pos) (add_nonneg (abs_nonneg _) (norm_nonneg _))
      dsimp only [C_r2]
      linarith only [htri, hnn_ω, hex_rω]

set_option maxHeartbeats 1200000 in
/-- **Weighted Global Ambient Cone Exclusion Theorem on `ZNbhd`**:
There exist global constants `M_r ≥ 1`, `ε_y_max > 0` (depending ONLY on `p, M, B`) such that
for EVERY `ε_y ∈ (0, ε_y_max]` there exists `δ ∈ (0, B.r₀)` with the following property:
if two nonzero trajectories `x₁, x₂` of `QuadricCubicBlowUp p M F` both stay inside
`r_i(t) < δ`, `|ω_i(t) 0| ≤ δ`, `|Q(ω_i(t))| ≤ δ` for ALL `t ≥ 0`, then at `t = 0`:
`(η_+(ω₁(0)) - η_+(ω₂(0)))² ≤ (η_-(ω₁(0)) - η_-(ω₂(0)))² + ε_y² ∑_j (ω₁(0) j - ω₂(0) j)² + M_r² (r₁(0) - r₂(0))²`. -/
theorem ZSet_trapped_cone_ineq {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) :
    let R := mkSPDRoot B.hM.1
    let G := R.S
    ∃ M_r ε_y_max : ℝ, 1 ≤ M_r ∧ 0 < ε_y_max ∧
      ∀ ε_y : ℝ, 0 < ε_y → ε_y ≤ ε_y_max →
        ∃ δ : ℝ, 0 < δ ∧ δ < B.r₀ ∧
          ∀ (x₁ x₂ : ℝ → Fin (1 + k₀ + k₂) → ℝ),
            (∀ t ≥ 0, HasDerivAt x₁ (F (x₁ t)) t) →
            (∀ t ≥ 0, HasDerivAt x₂ (F (x₂ t)) t) →
            (x₁ 0 ≠ 0) → (x₂ 0 ≠ 0) →
            (∀ t ≥ 0, dotProduct (x₁ t) (M *ᵥ x₁ t) < δ ^ 2 ∧
              let r₁ := Real.sqrt (dotProduct (R.B *ᵥ x₁ t) (R.B *ᵥ x₁ t))
              let ω₁ := R.Binv *ᵥ (r₁⁻¹ • (R.B *ᵥ x₁ t))
              |ω₁ ⟨0, by omega⟩| ≤ δ ∧ |quadForm p ω₁| ≤ δ) →
            (∀ t ≥ 0, dotProduct (x₂ t) (M *ᵥ x₂ t) < δ ^ 2 ∧
              let r₂ := Real.sqrt (dotProduct (R.B *ᵥ x₂ t) (R.B *ᵥ x₂ t))
              let ω₂ := R.Binv *ᵥ (r₂⁻¹ • (R.B *ᵥ x₂ t))
              |ω₂ ⟨0, by omega⟩| ≤ δ ∧ |quadForm p ω₂| ≤ δ) →
            let r₁0 := Real.sqrt (dotProduct (R.B *ᵥ x₁ 0) (R.B *ᵥ x₁ 0))
            let ω₁0 := R.Binv *ᵥ (r₁0⁻¹ • (R.B *ᵥ x₁ 0))
            let r₂0 := Real.sqrt (dotProduct (R.B *ᵥ x₂ 0) (R.B *ᵥ x₂ 0))
            let ω₂0 := R.Binv *ᵥ (r₂0⁻¹ • (R.B *ᵥ x₂ 0))
            (etaPlus p G ω₁0 - etaPlus p G ω₂0) ^ 2 ≤
              (etaMinus p G ω₁0 - etaMinus p G ω₂0) ^ 2 +
              ε_y ^ 2 * (∑ j : Fin (1 + k₀ + k₂), (ω₁0 j - ω₂0 j) ^ 2) +
              M_r ^ 2 * (r₁0 - r₂0) ^ 2 := by
  intro R G
  let d : ℕ := 1 + k₀ + k₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have ha_pos : 0 < hypA G := M00_pos R.S_isSymmPosDef
  have hsq_a_pos : 0 < Real.sqrt (hypA G) := Real.sqrt_pos.mpr ha_pos
  obtain ⟨c_min, lam_min, δ_Z, δ₀, M_sqC, M_H, C_1, C_lin, C_2, M_E, C_r2,
    hc_min, hlam_min, hδZ_pos, hδ₀_pos, hδ₀_r0, hδ₀_leZ, hMsqC_pos, hMH_pos,
    hC1, hClin, hC2, hME, hCr2, hZ_hyp, hstep_bds⟩ := ZSet_trapped_step_bounds B
  -- Choose global `M_r` and `ε_y_max` (ZERO circularity!):
  let M_r : ℝ := max 1 (16 * (M_H + 1) / lam_min)
  have hMr_ge1 : 1 ≤ M_r := le_max_left 1 _
  have hMr_pos : 0 < M_r := lt_of_lt_of_le one_pos hMr_ge1
  let ε_y_max : ℝ := min 1 (lam_min / (64 * (d : ℝ) * (2 * C_lin + M_E + 1)))
  have hεmax_pos : 0 < ε_y_max := lt_min one_pos (div_pos hlam_min (by positivity))
  refine ⟨M_r, ε_y_max, hMr_ge1, hεmax_pos, ?_⟩
  intro ε_y hεy_pos hεy_le
  -- Choose `δ` depending on `ε_y` and `M_r`:
  let δ : ℝ := min δ₀ (min (1 / (C_1 + 1)) (min (lam_min * ε_y / (16 * (C_1 + 1)))
    (min (lam_min / (32 * (d : ℝ) * (C_2 + 1))) (lam_min * ε_y / (32 * C_r2 * (M_r + 1))))))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos (mul_pos hlam_min hεy_pos) (by positivity))
      (lt_min (div_pos hlam_min (by positivity)) (div_pos (mul_pos hlam_min hεy_pos) (by positivity)))))
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_r0 : δ < B.r₀ := lt_of_le_of_lt hδ_le0 hδ₀_r0
  refine ⟨δ, hδ_pos, hδ_r0, ?_⟩
  intro x₁ x₂ hx₁_d hx₂_d hx₁0 hx₂0 hx₁_in hx₂_in
  have hx₁_r0 : ∀ t ≥ 0, dotProduct (x₁ t) (M *ᵥ x₁ t) < B.r₀ ^ 2 := fun t ht =>
    lt_trans (hx₁_in t ht).1 (sq_lt_sq' (by linarith) hδ_r0)
  have hx₂_r0 : ∀ t ≥ 0, dotProduct (x₂ t) (M *ᵥ x₂ t) < B.r₀ ^ 2 := fun t ht =>
    lt_trans (hx₂_in t ht).1 (sq_lt_sq' (by linarith) hδ_r0)
  obtain ⟨t₁, ht1_0, ht1_nn, hr1_0, hω1_0, h1_in, hr1_d, hω1_d⟩ := slow_clock_orbit B hx₁_d hx₁_r0 hx₁0
  obtain ⟨t₂, ht2_0, ht2_nn, hr2_0, hω2_0, h2_in, hr2_d, hω2_d⟩ := slow_clock_orbit B hx₂_d hx₂_r0 hx₂0
  let r₁ : ℝ → ℝ := fun τ => Real.sqrt (dotProduct (R.B *ᵥ x₁ (t₁ τ)) (R.B *ᵥ x₁ (t₁ τ)))
  let ω₁ : ℝ → Fin (1 + k₀ + k₂) → ℝ := fun τ => R.Binv *ᵥ ((r₁ τ)⁻¹ • (R.B *ᵥ x₁ (t₁ τ)))
  let r₂ : ℝ → ℝ := fun τ => Real.sqrt (dotProduct (R.B *ᵥ x₂ (t₂ τ)) (R.B *ᵥ x₂ (t₂ τ)))
  let ω₂ : ℝ → Fin (1 + k₀ + k₂) → ℝ := fun τ => R.Binv *ᵥ ((r₂ τ)⁻¹ • (R.B *ᵥ x₂ (t₂ τ)))
  let U : ℝ → ℝ := fun τ => (etaPlus p G (ω₁ τ) - etaPlus p G (ω₂ τ)) ^ 2
  let V : ℝ → ℝ := fun τ => (etaMinus p G (ω₁ τ) - etaMinus p G (ω₂ τ)) ^ 2 +
    ε_y ^ 2 * (∑ j : Fin d, (ω₁ τ j - ω₂ τ j) ^ 2) + M_r ^ 2 * (r₁ τ - r₂ τ) ^ 2
  -- Show `U 0 ≤ V 0` by contradiction using `ode_cone_invariance_escape`!
  dsimp only
  by_contra hlt; push Not at hlt
  have hlt' : V 0 < U 0 := by
    dsimp only [U, V, r₁, ω₁, r₂, ω₂]
    rwa [ht1_0, ht2_0]
  have hV_nn : 0 ≤ V 0 := by
    dsimp only [V]
    have hsum_nn : 0 ≤ ∑ j : Fin d, (ω₁ 0 j - ω₂ 0 j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hU0_pos : 0 < U 0 := by
    linarith only [hV_nn, hlt']
  have h1_Z : ∀ τ ≥ 0, r₁ τ < δ ∧ ω₁ τ ∈ ZNbhd p M δ := fun τ hτ => by
    have hstay := hx₁_in (t₁ τ) (ht1_nn τ hτ)
    have hr_lt : r₁ τ < δ := by
      have hsq : dotProduct (R.B *ᵥ x₁ (t₁ τ)) (R.B *ᵥ x₁ (t₁ τ)) < δ ^ 2 := by rw [R.dot_B]; exact hstay.1
      have h1 := Real.sqrt_lt_sqrt (by rw [R.dot_B]; exact le_of_lt (B.hM.1.2 _ (blowUp_nonzero_stays_nonzero B hx₁_d hx₁_r0 hx₁0 _ (ht1_nn τ hτ)))) hsq
      rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at h1
    exact ⟨hr_lt, (h1_in τ hτ).2.2.1, hstay.2.1, hstay.2.2⟩
  have h2_Z : ∀ τ ≥ 0, r₂ τ < δ ∧ ω₂ τ ∈ ZNbhd p M δ := fun τ hτ => by
    have hstay := hx₂_in (t₂ τ) (ht2_nn τ hτ)
    have hr_lt : r₂ τ < δ := by
      have hsq : dotProduct (R.B *ᵥ x₂ (t₂ τ)) (R.B *ᵥ x₂ (t₂ τ)) < δ ^ 2 := by rw [R.dot_B]; exact hstay.1
      have h1 := Real.sqrt_lt_sqrt (by rw [R.dot_B]; exact le_of_lt (B.hM.1.2 _ (blowUp_nonzero_stays_nonzero B hx₂_d hx₂_r0 hx₂0 _ (ht2_nn τ hτ)))) hsq
      rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at h1
    exact ⟨hr_lt, (h2_in τ hτ).2.2.1, hstay.2.1, hstay.2.2⟩
  -- Differentiability of `U` and `V` on `[0, ∞)` and cone step inequalities:
  have hderiv_step : ∀ τ ≥ 0,
      ∃ dU dV : ℝ, HasDerivAt U dU τ ∧ HasDerivAt V dV τ ∧
        (V τ ≤ U τ → lam_min * U τ ≤ dU ∧ dV ≤ (lam_min / 2) * U τ) := by
    intro τ hτ
    have hZ1 := h1_Z τ hτ; have hZ2 := h2_Z τ hτ
    have hZ1_big : ω₁ τ ∈ ZNbhd p M δ_Z := ⟨hZ1.2.1, le_trans hZ1.2.2.1 (le_trans hδ_le0 hδ₀_leZ), le_trans hZ1.2.2.2 (le_trans hδ_le0 hδ₀_leZ)⟩
    have hZ2_big : ω₂ τ ∈ ZNbhd p M δ_Z := ⟨hZ2.2.1, le_trans hZ2.2.2.1 (le_trans hδ_le0 hδ₀_leZ), le_trans hZ2.2.2.2 (le_trans hδ_le0 hδ₀_leZ)⟩
    have hc1_pos : 0 < hypC p G (ω₁ τ) := lt_of_lt_of_le hc_min (hZ_hyp _ hZ1_big).1
    have hc2_pos : 0 < hypC p G (ω₂ τ) := lt_of_lt_of_le hc_min (hZ_hyp _ hZ2_big).1
    obtain ⟨hηP1_d, hηM1_d⟩ := hasDerivAt_etaPlus_etaMinus B (ω := ω₁) (r := r₁) (hω1_d τ hτ) hc1_pos
    obtain ⟨hηP2_d, hηM2_d⟩ := hasDerivAt_etaPlus_etaMinus B (ω := ω₂) (r := r₂) (hω2_d τ hτ) hc2_pos
    let ΔηP := etaPlus p G (ω₁ τ) - etaPlus p G (ω₂ τ)
    let ΔηM := etaMinus p G (ω₁ τ) - etaMinus p G (ω₂ τ)
    let dηP := (lamPlus p G (ω₁ τ) * etaPlus p G (ω₁ τ) + nonlinEta p G 1 (ω₁ τ) + r₁ τ * remEta B G 1 (r₁ τ) (ω₁ τ)) -
      (lamPlus p G (ω₂ τ) * etaPlus p G (ω₂ τ) + nonlinEta p G 1 (ω₂ τ) + r₂ τ * remEta B G 1 (r₂ τ) (ω₂ τ))
    let dηM := (-lamMinus p G (ω₁ τ) * etaMinus p G (ω₁ τ) + nonlinEta p G (-1) (ω₁ τ) + r₁ τ * remEta B G (-1) (r₁ τ) (ω₁ τ)) -
      (-lamMinus p G (ω₂ τ) * etaMinus p G (ω₂ τ) + nonlinEta p G (-1) (ω₂ τ) + r₂ τ * remEta B G (-1) (r₂ τ) (ω₂ τ))
    have hU_d : HasDerivAt U (2 * ΔηP * dηP) τ :=
      ((hηP1_d.sub hηP2_d).pow 2).congr_deriv (by simp only [Nat.reduceSub, pow_one, Pi.sub_apply]; dsimp only [ΔηP, dηP, G]; ring)
    let dω1 := driftOmega0 p G (ω₁ τ) + (r₁ τ) • remOmega B (r₁ τ) (ω₁ τ)
    let dω2 := driftOmega0 p G (ω₂ τ) + (r₂ τ) • remOmega B (r₂ τ) (ω₂ τ)
    let dr1 := r₁ τ * (-3 * ω₁ τ ⟨0, by omega⟩ * quadForm p (ω₁ τ) + r₁ τ * dotProduct (M *ᵥ ω₁ τ) (B.rem (r₁ τ) (ω₁ τ)))
    let dr2 := r₂ τ * (-3 * ω₂ τ ⟨0, by omega⟩ * quadForm p (ω₂ τ) + r₂ τ * dotProduct (M *ᵥ ω₂ τ) (B.rem (r₂ τ) (ω₂ τ)))
    have hηMsq_d : HasDerivAt (fun s => (etaMinus p G (ω₁ s) - etaMinus p G (ω₂ s)) ^ 2) (2 * ΔηM * dηM) τ :=
      ((hηM1_d.sub hηM2_d).pow 2).congr_deriv (by simp only [Nat.reduceSub, pow_one, Pi.sub_apply]; dsimp only [ΔηM, dηM, G]; ring)
    have hωsq_d : HasDerivAt (fun s => ε_y ^ 2 * (∑ j : Fin d, (ω₁ s j - ω₂ s j) ^ 2))
        (ε_y ^ 2 * (∑ j : Fin d, 2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j))) τ := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul (ε_y ^ 2)
      have hj := (hasDerivAt_pi.mp (hω1_d τ hτ) j).sub (hasDerivAt_pi.mp (hω2_d τ hτ) j)
      exact (hj.pow 2).congr_deriv (by simp only [Nat.reduceSub, pow_one, Pi.sub_apply]; dsimp only [dω1, dω2, r₁, ω₁, r₂, ω₂, G, R]; ring)
    have hrsq_d : HasDerivAt (fun s => M_r ^ 2 * (r₁ s - r₂ s) ^ 2) (M_r ^ 2 * (2 * (r₁ τ - r₂ τ) * (dr1 - dr2))) τ :=
      ((((hr1_d τ hτ).sub (hr2_d τ hτ)).pow 2).const_mul (M_r ^ 2)).congr_deriv
        (by simp only [Nat.reduceSub, pow_one, Pi.sub_apply]; dsimp only [dr1, dr2, r₁, ω₁, r₂, ω₂, R]; ring)
    have hV_d : HasDerivAt V
        (2 * ΔηM * dηM + ε_y ^ 2 * (∑ j : Fin d, 2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j)) +
          M_r ^ 2 * (2 * (r₁ τ - r₂ τ) * (dr1 - dr2))) τ :=
      (hηMsq_d.add hωsq_d).add hrsq_d
    refine ⟨_, _, hU_d, hV_d, fun hVU => ?_⟩
    -- Unpack `V τ ≤ U τ` into bounds on `|ΔηM|`, `ε_y ‖Δω‖`, `M_r |Δr|`!
    have hsum_ω_ge : ‖ω₁ τ - ω₂ τ‖ ^ 2 ≤ ∑ j : Fin d, (ω₁ τ j - ω₂ τ j) ^ 2 := by
      have hmax : ∀ j : Fin d, (ω₁ τ j - ω₂ τ j) ^ 2 ≤ ∑ k : Fin d, (ω₁ τ k - ω₂ τ k) ^ 2 := fun j =>
        Finset.single_le_sum (f := fun k => (ω₁ τ k - ω₂ τ k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hle : ‖ω₁ τ - ω₂ τ‖ ≤ Real.sqrt (∑ k : Fin d, (ω₁ τ k - ω₂ τ k) ^ 2) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro j
        rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hmax j)
      have := mul_le_mul hle hle (norm_nonneg _) (Real.sqrt_nonneg _)
      rwa [← sq, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    have hΔηM_le : |ΔηM| ≤ |ΔηP| := by
      have h1 : ΔηM ^ 2 ≤ ΔηP ^ 2 := by
        have hsn : 0 ≤ ∑ j : Fin d, (ω₁ τ j - ω₂ τ j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [U, V, ΔηP, ΔηM] at hVU ⊢
        nlinarith only [hVU, hsn, sq_nonneg ε_y, sq_nonneg M_r, sq_nonneg (r₁ τ - r₂ τ)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    have hεω_le : ε_y * ‖ω₁ τ - ω₂ τ‖ ≤ |ΔηP| := by
      have h1 : (ε_y * ‖ω₁ τ - ω₂ τ‖) ^ 2 ≤ ΔηP ^ 2 := by
        have : (ε_y * ‖ω₁ τ - ω₂ τ‖) ^ 2 = ε_y ^ 2 * ‖ω₁ τ - ω₂ τ‖ ^ 2 := by ring
        rw [this]
        dsimp only [U, V, ΔηP] at hVU ⊢
        nlinarith only [hVU, hsum_ω_ge, sq_nonneg ε_y, sq_nonneg M_r, sq_nonneg (r₁ τ - r₂ τ), sq_nonneg ΔηM]
      rw [← abs_of_nonneg (mul_nonneg (le_of_lt hεy_pos) (norm_nonneg _)), ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    have hMr_le : M_r * |r₁ τ - r₂ τ| ≤ |ΔηP| := by
      have h1 : (M_r * |r₁ τ - r₂ τ|) ^ 2 ≤ ΔηP ^ 2 := by
        have : (M_r * |r₁ τ - r₂ τ|) ^ 2 = M_r ^ 2 * (r₁ τ - r₂ τ) ^ 2 := by rw [mul_pow, sq_abs]
        rw [this]
        have hsn : 0 ≤ ∑ j : Fin d, (ω₁ τ j - ω₂ τ j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [U, V, ΔηP] at hVU ⊢
        nlinarith only [hVU, hsn, sq_nonneg ε_y, sq_nonneg ΔηM]
      rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hMr_pos) (abs_nonneg _)), ← Real.sqrt_sq_eq_abs ΔηP]
      exact Real.sqrt_le_sqrt h1
    obtain ⟨hbP, hbM, hbω, hbr⟩ := hstep_bds hδ_pos hδ_le0 (h1_in τ hτ).1 hZ1.1 (h2_in τ hτ).1 hZ2.1 hZ1.2 hZ2.2
    have hlamP_ge : lam_min ≤ lamPlus p G (ω₁ τ) := by
      have hgap := (hZ_hyp _ hZ1_big).2.2
      have := le_abs_self (hypB p G (ω₁ τ)); unfold lamPlus; linarith
    have hlamM_ge : lam_min ≤ lamMinus p G (ω₁ τ) := by
      have hgap := (hZ_hyp _ hZ1_big).2.2
      have := neg_le_abs (hypB p G (ω₁ τ)); unfold lamMinus; linarith
    -- Key smallness bounds on `δ / ε_y`, `(M_H + C_1 δ) / M_r`:
    have hC1δ_le1 : C_1 * δ ≤ 1 := by
      have h1 : δ ≤ 1 / (C_1 + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hC1)
      have h3 : C_1 * (1 / (C_1 + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
      linarith
    have hC1δ_ε : C_1 * δ * ‖ω₁ τ - ω₂ τ‖ ≤ (lam_min / 16) * |ΔηP| := by
      have h1 : δ ≤ lam_min * ε_y / (16 * (C_1 + 1)) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : C_1 * δ ≤ (lam_min / 16) * ε_y := by
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hC1)
        have hlt : C_1 / (C_1 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have hrew : C_1 * (lam_min * ε_y / (16 * (C_1 + 1))) = (C_1 / (C_1 + 1)) * ((lam_min / 16) * ε_y) := by
          field_simp [show C_1 + 1 ≠ 0 by positivity]
        rw [hrew] at hm
        have h0 := mul_le_mul_of_nonneg_right hlt (show 0 ≤ (lam_min / 16) * ε_y by positivity)
        linarith only [hm, h0]
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (ω₁ τ - ω₂ τ))
      have h4 := mul_le_mul_of_nonneg_left hεω_le (by positivity : 0 ≤ lam_min / 16)
      linarith
    have hMH_r : (M_H + C_1 * δ) * |r₁ τ - r₂ τ| ≤ (lam_min / 16) * |ΔηP| := by
      have h1 : 16 * (M_H + 1) / lam_min ≤ M_r := le_max_right 1 _
      have h2 : M_H + 1 ≤ (lam_min / 16) * M_r := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam_min / 16)
        have hs : (lam_min / 16) * (16 * (M_H + 1) / lam_min) = M_H + 1 := by field_simp [ne_of_gt hlam_min]
        linarith
      have h3 := mul_le_mul_of_nonneg_right (show M_H + C_1 * δ ≤ (lam_min / 16) * M_r by linarith) (abs_nonneg (r₁ τ - r₂ τ))
      have h4 := mul_le_mul_of_nonneg_left hMr_le (by positivity : 0 ≤ lam_min / 16)
      linarith
    -- Now check BOTH `lam_min * U τ ≤ dU` AND `dV ≤ (lam_min / 2) * U τ`:
    constructor
    · -- Lower bound on `dU = 2 ΔηP dηP`:
      have hsplitP : dηP = lamPlus p G (ω₁ τ) * ΔηP +
          ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
           (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
           (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
           r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))) := by
        dsimp only [dηP, ΔηP]; ring
      rw [hsplitP]
      have herr : |(lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
          (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
          (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
          r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))| ≤ (lam_min / 8) * |ΔηP| := by linarith
      have hcross : -2 * |ΔηP| * ((lam_min / 8) * |ΔηP|) ≤
          2 * ΔηP * ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
            (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))) := by
        have h1 := neg_abs_le (2 * ΔηP * ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
            (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        have h2 := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * |ΔηP|)
        linarith
      have hsqP : |ΔηP| * |ΔηP| = U τ := by rw [← sq, sq_abs]
      have hU_eq : ΔηP * ΔηP = U τ := by dsimp only [U, ΔηP]; ring
      have hlamU : lam_min * U τ ≤ lamPlus p G (ω₁ τ) * U τ :=
        mul_le_mul_of_nonneg_right hlamP_ge (sq_nonneg ΔηP)
      have hcross' : -(lam_min / 4) * U τ ≤
          2 * ΔηP * ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
            (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))) := by
        have hrew : -2 * |ΔηP| * ((lam_min / 8) * |ΔηP|) = -(lam_min / 4) * (|ΔηP| * |ΔηP|) := by ring
        rw [hrew, hsqP] at hcross; exact hcross
      have hmain : 2 * ΔηP * (lamPlus p G (ω₁ τ) * ΔηP) = 2 * (lamPlus p G (ω₁ τ) * U τ) := by
        rw [← hU_eq]; ring
      have hU_nn : 0 ≤ lam_min * U τ := mul_nonneg (le_of_lt hlam_min) (sq_nonneg ΔηP)
      linarith only [hcross', hmain, hlamU, hU_nn, show 2 * ΔηP * (lamPlus p G (ω₁ τ) * ΔηP +
          ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
           (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
           (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
           r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ)))) =
        2 * ΔηP * (lamPlus p G (ω₁ τ) * ΔηP) +
        2 * ΔηP * ((lamPlus p G (ω₁ τ) - lamPlus p G (ω₂ τ)) * etaPlus p G (ω₂ τ) +
           (nonlinEta p G 1 (ω₁ τ) - nonlinEta p G 1 (ω₂ τ)) +
           (r₁ τ - r₂ τ) * remEta B G 1 (r₁ τ) (ω₁ τ) +
           r₂ τ * (remEta B G 1 (r₁ τ) (ω₁ τ) - remEta B G 1 (r₂ τ) (ω₂ τ))) by ring]
    · -- Upper bound on `dV = d(ΔηM²) + d(ε_y² ‖Δω‖₂²) + d(M_r² (Δr)²)`:
      -- Part A: `2 ΔηM dηM ≤ (lam_min / 4) * U τ`
      have hdM_le : 2 * ΔηM * dηM ≤ (lam_min / 4) * U τ := by
        have hsplitM : dηM = -lamMinus p G (ω₁ τ) * ΔηM +
            (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
             (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
             (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
             r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))) := by
          dsimp only [dηM, ΔηM]; ring
        rw [hsplitM]
        have herr : |-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
            (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))| ≤ (lam_min / 8) * |ΔηP| := by linarith
        have hcross : 2 * ΔηM * (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
            (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))) ≤
            2 * |ΔηP| * ((lam_min / 8) * |ΔηP|) := by
          have h1 := le_abs_self (2 * ΔηM * (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
            (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
          have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hΔηM_le (by norm_num : (0 : ℝ) ≤ 2)) herr (abs_nonneg _) (by positivity)
          linarith
        have hsqP : |ΔηP| * |ΔηP| = U τ := by rw [← sq, sq_abs]
        have hM_nn : 0 ≤ lamMinus p G (ω₁ τ) * (ΔηM ^ 2) :=
          mul_nonneg (le_trans (le_of_lt hlam_min) hlamM_ge) (sq_nonneg ΔηM)
        have hcross' : 2 * ΔηM * (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
            (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
            (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
            r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))) ≤
            (lam_min / 4) * U τ := by
          have hrew : 2 * |ΔηP| * ((lam_min / 8) * |ΔηP|) = (lam_min / 4) * (|ΔηP| * |ΔηP|) := by ring
          rw [hrew, hsqP] at hcross; exact hcross
        have hmain : 2 * ΔηM * (-lamMinus p G (ω₁ τ) * ΔηM) = -2 * (lamMinus p G (ω₁ τ) * ΔηM ^ 2) := by ring
        linarith only [hcross', hmain, hM_nn, show 2 * ΔηM * (-lamMinus p G (ω₁ τ) * ΔηM +
            (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
             (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
             (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
             r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ)))) =
          2 * ΔηM * (-lamMinus p G (ω₁ τ) * ΔηM) +
          2 * ΔηM * (-(lamMinus p G (ω₁ τ) - lamMinus p G (ω₂ τ)) * etaMinus p G (ω₂ τ) +
             (nonlinEta p G (-1) (ω₁ τ) - nonlinEta p G (-1) (ω₂ τ)) +
             (r₁ τ - r₂ τ) * remEta B G (-1) (r₁ τ) (ω₁ τ) +
             r₂ τ * (remEta B G (-1) (r₁ τ) (ω₁ τ) - remEta B G (-1) (r₂ τ) (ω₂ τ))) by ring]
      -- Part B: `ε_y² * ∑ 2 Δω_j d(Δω_j) ≤ (lam_min / 8) * U τ`
      have hdω_le : ε_y ^ 2 * (∑ j : Fin d, 2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j)) ≤ (lam_min / 8) * U τ := by
        have hsum_le : ∑ j : Fin d, 2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j) ≤
            2 * (d : ℝ) * ‖ω₁ τ - ω₂ τ‖ * ‖dω1 - dω2‖ := by
          calc ∑ j : Fin d, 2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j)
              ≤ ∑ j : Fin d, 2 * ‖ω₁ τ - ω₂ τ‖ * ‖dω1 - dω2‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := le_abs_self (2 * (ω₁ τ j - ω₂ τ j) * (dω1 j - dω2 j))
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
                have ha : |ω₁ τ j - ω₂ τ j| ≤ ‖ω₁ τ - ω₂ τ‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ τ - ω₂ τ) j
                have hb : |dω1 j - dω2 j| ≤ ‖dω1 - dω2‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (dω1 - dω2) j
                exact le_trans h1 (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) hb (abs_nonneg _) (by positivity))
            _ = (d : ℝ) * (2 * ‖ω₁ τ - ω₂ τ‖ * ‖dω1 - dω2‖) := by simp [d]
            _ = 2 * (d : ℝ) * ‖ω₁ τ - ω₂ τ‖ * ‖dω1 - dω2‖ := by ring
        have hε_dω : ε_y * ‖dω1 - dω2‖ ≤ (lam_min / (16 * (d : ℝ))) * |ΔηP| := by
          have hbω' : ‖dω1 - dω2‖ ≤ (2 * C_lin + M_E) * |ΔηP| + C_2 * δ * ‖ω₁ τ - ω₂ τ‖ := by
            have hr_le : |r₁ τ - r₂ τ| ≤ |ΔηP| := by
              have h0 := mul_le_mul_of_nonneg_right hMr_ge1 (abs_nonneg (r₁ τ - r₂ τ))
              linarith only [h0, hMr_le]
            have h1 : |ΔηP| + |ΔηM| ≤ 2 * |ΔηP| := by linarith only [hΔηM_le]
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hClin)
            have h3 := mul_le_mul_of_nonneg_left hr_le (le_of_lt hME)
            linarith only [hbω, h2, h3]
          have hε_bound : ε_y * (2 * C_lin + M_E) ≤ lam_min / (32 * (d : ℝ)) := by
            have h1 : ε_y ≤ lam_min / (64 * (d : ℝ) * (2 * C_lin + M_E + 1)) := le_trans hεy_le (min_le_right _ _)
            have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * C_lin + M_E by positivity)
            have hrat : (2 * C_lin + M_E) / (2 * C_lin + M_E + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have hrew : lam_min / (64 * (d : ℝ) * (2 * C_lin + M_E + 1)) * (2 * C_lin + M_E) =
                ((2 * C_lin + M_E) / (2 * C_lin + M_E + 1)) * (lam_min / (64 * (d : ℝ))) := by
              field_simp [ne_of_gt hd_pos, show 2 * C_lin + M_E + 1 ≠ 0 by positivity]
            rw [hrew] at hm
            have h0 := mul_le_mul_of_nonneg_right hrat (show 0 ≤ lam_min / (64 * (d : ℝ)) by positivity)
            have hhalf : lam_min / (64 * (d : ℝ)) ≤ lam_min / (32 * (d : ℝ)) := by
              have hnn : 0 ≤ lam_min / (64 * (d : ℝ)) := by positivity
              linarith only [hnn, show lam_min / (32 * (d : ℝ)) = 2 * (lam_min / (64 * (d : ℝ))) by ring]
            linarith only [hm, h0, hhalf]
          have hC2δ_bound : C_2 * δ ≤ lam_min / (32 * (d : ℝ)) := by
            have h1 : δ ≤ lam_min / (32 * (d : ℝ) * (C_2 + 1)) :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
            have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hC2)
            have hrat : C_2 / (C_2 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            have hrew : C_2 * (lam_min / (32 * (d : ℝ) * (C_2 + 1))) = (C_2 / (C_2 + 1)) * (lam_min / (32 * (d : ℝ))) := by
              field_simp [ne_of_gt hd_pos, show C_2 + 1 ≠ 0 by positivity]
            rw [hrew] at hm
            have h0 := mul_le_mul_of_nonneg_right hrat (show 0 ≤ lam_min / (32 * (d : ℝ)) by positivity)
            linarith only [hm, h0]
          have hmul := mul_le_mul_of_nonneg_left hbω' (le_of_lt hεy_pos)
          have ht1 : ε_y * ((2 * C_lin + M_E) * |ΔηP|) ≤ (lam_min / (32 * (d : ℝ))) * |ΔηP| := by
            have h0 := mul_le_mul_of_nonneg_right hε_bound (abs_nonneg ΔηP); linarith only [h0]
          have ht2 : ε_y * (C_2 * δ * ‖ω₁ τ - ω₂ τ‖) ≤ (lam_min / (32 * (d : ℝ))) * |ΔηP| := by
            have h1 := mul_le_mul hC2δ_bound hεω_le (mul_nonneg (le_of_lt hεy_pos) (norm_nonneg _)) (by positivity)
            linarith only [h1]
          have hsum_lam : lam_min / (32 * (d : ℝ)) * |ΔηP| + lam_min / (32 * (d : ℝ)) * |ΔηP| =
              lam_min / (16 * (d : ℝ)) * |ΔηP| := by ring
          linarith only [hmul, ht1, ht2, hsum_lam]
        have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ε_y)
        have hrew : ε_y ^ 2 * (2 * (d : ℝ) * ‖ω₁ τ - ω₂ τ‖ * ‖dω1 - dω2‖) =
            2 * (d : ℝ) * (ε_y * ‖ω₁ τ - ω₂ τ‖) * (ε_y * ‖dω1 - dω2‖) := by ring
        rw [hrew] at hmul
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hεω_le (by positivity : 0 ≤ 2 * (d : ℝ))) hε_dω (by positivity) (by positivity)
        have hsimp : 2 * (d : ℝ) * |ΔηP| * (lam_min / (16 * (d : ℝ)) * |ΔηP|) = (lam_min / 8) * U τ := by
          have hsqP : |ΔηP| * |ΔηP| = U τ := by rw [← sq, sq_abs]
          have h1 : 2 * (d : ℝ) * |ΔηP| * (lam_min / (16 * (d : ℝ)) * |ΔηP|) =
              (lam_min / 8) * (|ΔηP| * |ΔηP|) := by field_simp [ne_of_gt hd_pos]; ring
          rw [h1, hsqP]
        linarith only [hmul, hprod, hsimp]
      -- Part C: `M_r² * 2 Δr d(Δr) ≤ (lam_min / 8) * U τ`
      have hdr_le : M_r ^ 2 * (2 * (r₁ τ - r₂ τ) * (dr1 - dr2)) ≤ (lam_min / 8) * U τ := by
        have h1 : M_r ^ 2 * (2 * (r₁ τ - r₂ τ) * (dr1 - dr2)) ≤
            2 * (M_r * |r₁ τ - r₂ τ|) * (M_r * |dr1 - dr2|) := by
          have ha := le_abs_self (M_r ^ 2 * (2 * (r₁ τ - r₂ τ) * (dr1 - dr2)))
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hMr_pos), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
          linarith only [ha]
        have hMr_dr : M_r * |dr1 - dr2| ≤ (lam_min / 16) * |ΔηP| := by
          have hδ_r : δ ≤ lam_min * ε_y / (32 * C_r2 * (M_r + 1)) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
          have hε1 : ε_y ≤ 1 := le_trans hεy_le (min_le_left _ _)
          have hcoef : M_r * (C_r2 * δ) ≤ (lam_min / 32) * ε_y := by
            have hm := mul_le_mul_of_nonneg_left hδ_r (by positivity : 0 ≤ M_r * C_r2)
            have hrat : M_r / (M_r + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            have hrew : M_r * C_r2 * (lam_min * ε_y / (32 * C_r2 * (M_r + 1))) = (M_r / (M_r + 1)) * ((lam_min / 32) * ε_y) := by
              field_simp [ne_of_gt hCr2]
            rw [hrew] at hm
            have h0 := mul_le_mul_of_nonneg_right hrat (show 0 ≤ (lam_min / 32) * ε_y by positivity)
            linarith only [hm, h0]
          have hmul := mul_le_mul_of_nonneg_left hbr (le_of_lt hMr_pos)
          have ht1 : M_r * (C_r2 * δ) * |r₁ τ - r₂ τ| ≤ (lam_min / 32) * |ΔηP| := by
            have hr_le : |r₁ τ - r₂ τ| ≤ |ΔηP| := by
              have h0 := mul_le_mul_of_nonneg_right hMr_ge1 (abs_nonneg (r₁ τ - r₂ τ))
              linarith only [h0, hMr_le]
            have hc1 : M_r * (C_r2 * δ) ≤ lam_min / 32 := by
              have h0 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ lam_min / 32)
              linarith only [hcoef, h0]
            exact mul_le_mul hc1 hr_le (abs_nonneg _) (by positivity)
          have ht2 : M_r * (C_r2 * δ) * ‖ω₁ τ - ω₂ τ‖ ≤ (lam_min / 32) * |ΔηP| := by
            have h2 := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (ω₁ τ - ω₂ τ))
            have h3 := mul_le_mul_of_nonneg_left hεω_le (by positivity : 0 ≤ lam_min / 32)
            linarith only [h2, h3]
          linarith only [hmul, ht1, ht2]
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hMr_le (by norm_num : (0 : ℝ) ≤ 2)) hMr_dr (by positivity) (by positivity)
        have hsqP : |ΔηP| * |ΔηP| = U τ := by rw [← sq, sq_abs]
        have hprod' : 2 * |ΔηP| * ((lam_min / 16) * |ΔηP|) = (lam_min / 8) * U τ := by
          have hrew : 2 * |ΔηP| * ((lam_min / 16) * |ΔηP|) = (lam_min / 8) * (|ΔηP| * |ΔηP|) := by ring
          rw [hrew, hsqP]
        linarith only [h1, hprod, hprod']
      linarith only [hdM_le, hdω_le, hdr_le]
  -- Apply `GlobalDynamics.ode_cone_invariance_escape`:
  have hU_esc := ode_cone_invariance_escape hlam_min
    (fun τ hτ => by obtain ⟨dU, _, hUd, _, _⟩ := hderiv_step τ hτ; rw [hUd.deriv]; exact hUd)
    (fun τ hτ => by obtain ⟨_, dV, _, hVd, _⟩ := hderiv_step τ hτ; rw [hVd.deriv]; exact hVd)
    (fun τ hτ hVU => by
      obtain ⟨dU, dV, hUd, hVd, hst⟩ := hderiv_step τ hτ
      rw [hUd.deriv, hVd.deriv]; exact hst hVU)
    (le_of_lt hlt') hU0_pos
  -- Contradiction: `U τ = (η_+(ω₁ τ) - η_+(ω₂ τ))²` is uniformly bounded by `(2 * (M_sqC + √a) * δ)²`!
  let B_U : ℝ := (2 * (M_sqC + Real.sqrt (hypA G)) * δ) ^ 2 + 1
  have hU_bdd : ∀ τ ≥ 0, U τ ≤ B_U := fun τ hτ => by
    have hZ1 := h1_Z τ hτ; have hZ2 := h2_Z τ hτ
    have hZ1_big : ω₁ τ ∈ ZNbhd p M δ_Z := ⟨hZ1.2.1, le_trans hZ1.2.2.1 (le_trans hδ_le0 hδ₀_leZ), le_trans hZ1.2.2.2 (le_trans hδ_le0 hδ₀_leZ)⟩
    have hZ2_big : ω₂ τ ∈ ZNbhd p M δ_Z := ⟨hZ2.2.1, le_trans hZ2.2.2.1 (le_trans hδ_le0 hδ₀_leZ), le_trans hZ2.2.2.2 (le_trans hδ_le0 hδ₀_leZ)⟩
    have hsq1 : Real.sqrt (hypC p G (ω₁ τ)) ≤ M_sqC := (hZ_hyp _ hZ1_big).2.1
    have hsq2 : Real.sqrt (hypC p G (ω₂ τ)) ≤ M_sqC := (hZ_hyp _ hZ2_big).2.1
    have he1 : |etaPlus p G (ω₁ τ)| ≤ (M_sqC + Real.sqrt (hypA G)) * δ := by
      unfold etaPlus
      have ha : |Real.sqrt (hypC p G (ω₁ τ)) * ω₁ τ ⟨0, by omega⟩| ≤ M_sqC * δ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_mul hsq1 hZ1.2.2.1 (abs_nonneg _) (by positivity)
      have hb : |Real.sqrt (hypA G) * quadForm p (ω₁ τ)| ≤ Real.sqrt (hypA G) * δ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; exact mul_le_mul_of_nonneg_left hZ1.2.2.2 (le_of_lt hsq_a_pos)
      exact le_trans (abs_sub _ _) (by linarith only [ha, hb])
    have he2 : |etaPlus p G (ω₂ τ)| ≤ (M_sqC + Real.sqrt (hypA G)) * δ := by
      unfold etaPlus
      have ha : |Real.sqrt (hypC p G (ω₂ τ)) * ω₂ τ ⟨0, by omega⟩| ≤ M_sqC * δ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_mul hsq2 hZ2.2.2.1 (abs_nonneg _) (by positivity)
      have hb : |Real.sqrt (hypA G) * quadForm p (ω₂ τ)| ≤ Real.sqrt (hypA G) * δ := by
        rw [abs_mul, abs_of_pos hsq_a_pos]; exact mul_le_mul_of_nonneg_left hZ2.2.2.2 (le_of_lt hsq_a_pos)
      exact le_trans (abs_sub _ _) (by linarith only [ha, hb])
    have hd : |etaPlus p G (ω₁ τ) - etaPlus p G (ω₂ τ)| ≤ 2 * (M_sqC + Real.sqrt (hypA G)) * δ :=
      le_trans (abs_sub _ _) (by linarith only [he1, he2])
    have hsq := mul_le_mul hd hd (abs_nonneg _) (by positivity)
    rw [← sq, ← sq, sq_abs] at hsq
    dsimp only [U, B_U]; linarith only [hsq]
  let τ_big := max 0 ((Real.log ((B_U + 1) / U 0) + 1) / lam_min)
  have h1 := hU_esc τ_big (le_max_left 0 _)
  have h2 := hU_bdd τ_big (le_max_left 0 _)
  have hexp : (B_U + 1) / U 0 < Real.exp (lam_min * τ_big) := by
    have hlog_lt : Real.log ((B_U + 1) / U 0) < lam_min * τ_big := by
      have hge : (Real.log ((B_U + 1) / U 0) + 1) / lam_min ≤ τ_big := le_max_right 0 _
      have hm := mul_le_mul_of_nonneg_left hge (le_of_lt hlam_min)
      rw [mul_div_cancel₀ _ (ne_of_gt hlam_min)] at hm; linarith
    have hBU_pos : 0 < (B_U + 1) / U 0 := div_pos (by dsimp only [B_U]; positivity) hU0_pos
    calc (B_U + 1) / U 0 = Real.exp (Real.log ((B_U + 1) / U 0)) := (Real.exp_log hBU_pos).symm
      _ < Real.exp (lam_min * τ_big) := Real.exp_lt_exp.mpr hlog_lt
  have hmul := mul_lt_mul_of_pos_left hexp hU0_pos
  rw [mul_div_cancel₀ _ (ne_of_gt hU0_pos)] at hmul
  linarith

/-! ### Part 4: Dimension-Agnostic Local Chart on `ZSet` & Compact Subcover -/

/-- Cone-exclusion nullity directly on `Fin d → ℝ` (`1 ≤ d`): if `|x₁ 0 - x₂ 0| ≤ ‖tail x₁ - tail x₂‖`
for all `x₁, x₂ ∈ S`, then `volume S = 0`. -/
lemma cone_excluded_fin_measure_zero {d : ℕ} (hd : 2 ≤ d)
    {S : Set (Fin d → ℝ)}
    (hcone : ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      |x₁ ⟨0, by omega⟩ - x₂ ⟨0, by omega⟩| ≤
        ‖(fun i : Fin (d - 1) => x₁ ⟨1 + i.val, by omega⟩) -
         (fun i : Fin (d - 1) => x₂ ⟨1 + i.val, by omega⟩)‖) :
    volume S = 0 := by
  let toP : (Fin d → ℝ) → ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) := fun x =>
    (fun i : Fin (d - 1) => x ⟨1 + i.val, by omega⟩, fun _ : Fin 1 => x ⟨0, by omega⟩)
  let invP : ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) → (Fin d → ℝ) := fun p j =>
    if hj : j.val = 0 then p.2 0 else p.1 ⟨j.val - 1, by omega⟩
  let e : (Fin d → ℝ) ≃ₗ[ℝ] ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := toP
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := invP
      left_inv := fun x => by
        ext j; simp only [invP, toP]
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]; congr 1; ext; exact hj.symm
        · simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun p => by
        ext i
        · simp only [toP, invP]; have hne : 1 + i.val ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]; exact congr_arg p.1 (Fin.ext (by dsimp; omega))
        · have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0; simp [toP, invP] }
  have himg_null : volume (e '' S) = 0 := by
    refine cone_excluded_set_measure_zero (d_v := d - 1) (d_u := 1) le_rfl (e '' S) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hnorm2 : ‖(e x₁).2 - (e x₂).2‖ = |x₁ ⟨0, by omega⟩ - x₂ ⟨0, by omega⟩| := by
      rw [Pi.norm_def]
      have : Finset.univ.sup (fun i : Fin 1 => ‖((e x₁).2 - (e x₂).2) i‖₊) =
          ‖((e x₁).2 - (e x₂).2) 0‖₊ := by
        rw [Finset.univ_unique]; simp
      rw [this]; simp [e, toP, Real.norm_eq_abs]
    rw [hnorm2]; exact hcone x₁ hx₁ x₂ hx₂
  let eCLE := e.toContinuousLinearEquiv
  let T := toMeasurable volume (e '' S)
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume _
  have hT_null : volume T = 0 := by rw [measure_toMeasurable]; exact himg_null
  have hS_sub : S ⊆ eCLE ⁻¹' T := fun x hx => subset_toMeasurable volume _ ⟨x, hx, rfl⟩
  have : (Measure.map eCLE (volume : Measure (Fin d → ℝ))).IsAddHaarMeasure :=
    eCLE.isAddHaarMeasure_map volume
  have hvol_prod_haar : (volume : Measure ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hpre : volume (eCLE ⁻¹' T) = 0 := by
    rw [← Measure.map_apply eCLE.continuous.measurable hT_meas]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map eCLE volume) volume hT_null
  exact measure_mono_null hS_sub hpre

set_option maxHeartbeats 1200000 in
/-- Local linear independence & expansiveness of `(η_+, η_-, P s)` on the tangent chart around `ω* ∈ ZSet p M`,
factored out of `ZSet_local_ball_null` to keep kernel checking fast and modular. -/
private lemma ZSet_local_eta_expansive {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    {ω_star : Fin (1 + k₀ + k₂) → ℝ} (hω_star : ω_star ∈ ZSet p M) :
    let R := mkSPDRoot B.hM.1
    let G := R.S
    let u_star := R.B *ᵥ ω_star
    ∃ (TF : TangentFrame u_star) (P : Matrix (Fin (1 + k₀ + k₂ - 3)) (Fin (1 + k₀ + k₂ - 1)) ℝ)
      (ρ_exp K₁ : ℝ), 0 < ρ_exp ∧ 0 < K₁ ∧
      ∀ s₁ s₂ : Fin (1 + k₀ + k₂ - 1) → ℝ, ‖s₁‖ ≤ ρ_exp → ‖s₂‖ ≤ ρ_exp →
        let ω₁ := R.Binv *ᵥ sphereChartGen u_star TF s₁
        let ω₂ := R.Binv *ᵥ sphereChartGen u_star TF s₂
        let z₁ := P *ᵥ s₁; let z₂ := P *ᵥ s₂
        ‖s₁ - s₂‖ ≤ 2 * K₁ * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) := by
  intro R G u_star
  let d : ℕ := 1 + k₀ + k₂
  have hd3 : 3 ≤ d := by dsimp [d]; have := p.hk₀.1; have := p.hk₂.1; omega
  have hG : IsSymmPosDef G := R.S_isSymmPosDef
  obtain ⟨ha_pos, hc_star_pos, _, _⟩ := ZSet_pointwise_hyperbolic p B.hM.1 hω_star
  have hsq_a_pos : 0 < Real.sqrt (hypA G) := Real.sqrt_pos.mpr ha_pos
  have hsq_cs_pos : 0 < Real.sqrt (hypC p G ω_star) := Real.sqrt_pos.mpr hc_star_pos
  have hu_unit : dotProduct u_star u_star = 1 := by dsimp only [u_star]; rw [R.dot_B]; exact hω_star.1
  obtain ⟨TF⟩ := exists_tangentFrame (by omega : 1 ≤ d) hu_unit
  -- Tangential gradients `v₁ = Eᵀ Binv e₀`, `v₂ = Eᵀ Binv ∇Q(ω*)` are linearly independent in `Fin (d - 1)`:
  let e₀ : Fin d → ℝ := Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1
  let v₁ : Fin (d - 1) → ℝ := TF.Eᵀ *ᵥ (R.Binv *ᵥ e₀)
  let v₂ : Fin (d - 1) → ℝ := TF.Eᵀ *ᵥ (R.Binv *ᵥ gradQ p ω_star)
  have hv_indep : ∀ a₁ a₂ : ℝ, a₁ • v₁ + a₂ • v₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ hlin
    let w : Fin d → ℝ := a₁ • (R.Binv *ᵥ e₀) + a₂ • (R.Binv *ᵥ gradQ p ω_star)
    have hEw : TF.Eᵀ *ᵥ w = 0 := by dsimp only [w]; rw [mulVec_add, mulVec_smul, mulVec_smul]; exact hlin
    have hw_eq : w = (dotProduct w u_star) • u_star := by
      have := TF.hexpand w; rw [hEw, mulVec_zero, add_zero] at this; exact this
    -- Apply `R.B *ᵥ` to both sides (`R.B *ᵥ u* = M *ᵥ ω*`, `R.B *ᵥ R.Binv = 1`):
    have hBw : R.B *ᵥ w = (dotProduct w u_star) • (M *ᵥ ω_star) := by
      have h1 := congr_arg (fun z => R.B *ᵥ z) hw_eq
      rw [mulVec_smul] at h1
      have hBu : R.B *ᵥ u_star = M *ᵥ ω_star := by dsimp only [u_star]; rw [mulVec_mulVec, R.hB_sq]
      rwa [hBu] at h1
    have hBw_lhs : R.B *ᵥ w = a₁ • e₀ + a₂ • gradQ p ω_star := by
      dsimp only [w]; rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec, one_mulVec]
    have h0 : (-dotProduct w u_star) • (M *ᵥ ω_star) + a₁ • e₀ + a₂ • gradQ p ω_star = 0 := by
      ext j
      have h1 := congr_fun hBw j
      have h2 := congr_fun hBw_lhs j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
      linarith
    have hind := ZSet_grad_indep p B.hM.1 hω_star (-dotProduct w u_star) a₁ a₂ h0
    exact ⟨hind.2.1, hind.2.2⟩
  let g_p : Fin (d - 1) → ℝ := Real.sqrt (hypC p G ω_star) • v₁ - Real.sqrt (hypA G) • v₂
  let g_m : Fin (d - 1) → ℝ := Real.sqrt (hypC p G ω_star) • v₁ + Real.sqrt (hypA G) • v₂
  have hgp_ne : g_p ≠ 0 := fun h0 => by
    have h1 : Real.sqrt (hypC p G ω_star) • v₁ + (-Real.sqrt (hypA G)) • v₂ = 0 := by
      ext j; have := congr_fun h0 j; simp [g_p] at this ⊢; linarith
    exact ne_of_gt hsq_cs_pos (hv_indep _ _ h1).1
  have hgp_n2_pos : 0 < dotProduct g_p g_p := by
    have hnn : 0 ≤ dotProduct g_p g_p := by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun heq => hgp_ne ?_
    ext j
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg (g_p _)).mp (by simpa [dotProduct, sq] using heq.symm) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq
  let ngp : ℝ := Real.sqrt (dotProduct g_p g_p)
  have hngp_pos : 0 < ngp := Real.sqrt_pos.mpr hgp_n2_pos
  let u₁ : Fin (d - 1) → ℝ := ngp⁻¹ • g_p
  have hu₁_unit : dotProduct u₁ u₁ = 1 := by
    dsimp only [u₁, ngp]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hne : Real.sqrt (dotProduct g_p g_p) ≠ 0 := ne_of_gt hngp_pos
    field_simp [hne]; exact (Real.sq_sqrt (le_of_lt hgp_n2_pos)).symm
  obtain ⟨F₁⟩ := exists_tangentFrame (by omega : 1 ≤ d - 1) hu₁_unit
  let w₂ : Fin (d - 2) → ℝ := F₁.Eᵀ *ᵥ g_m
  have hw₂_ne : w₂ ≠ 0 := fun h0 => by
    have hgm_eq : g_m = (dotProduct g_m u₁) • u₁ := by
      have := F₁.hexpand g_m; rw [show F₁.Eᵀ *ᵥ g_m = 0 from h0, mulVec_zero, add_zero] at this; exact this
    let α : ℝ := dotProduct g_m u₁ * ngp⁻¹
    have hlin : (Real.sqrt (hypC p G ω_star) * (1 - α)) • v₁ + (Real.sqrt (hypA G) * (1 + α)) • v₂ = 0 := by
      ext j
      have hj := congr_fun hgm_eq j
      simp only [g_m, u₁, g_p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      dsimp only [α]; linarith
    obtain ⟨hc1, hc2⟩ := hv_indep _ _ hlin
    have h1a : 1 - α = 0 := (mul_eq_zero.mp hc1).resolve_left (ne_of_gt hsq_cs_pos)
    have h1b : 1 + α = 0 := (mul_eq_zero.mp hc2).resolve_left (ne_of_gt hsq_a_pos)
    linarith
  have hw₂_n2_pos : 0 < dotProduct w₂ w₂ := by
    have hnn : 0 ≤ dotProduct w₂ w₂ := by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun heq => hw₂_ne ?_
    ext j
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg (w₂ _)).mp (by simpa [dotProduct, sq] using heq.symm) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq
  let nw₂ : ℝ := Real.sqrt (dotProduct w₂ w₂)
  have hnw₂_pos : 0 < nw₂ := Real.sqrt_pos.mpr hw₂_n2_pos
  let u₂ : Fin (d - 2) → ℝ := nw₂⁻¹ • w₂
  have hu₂_unit : dotProduct u₂ u₂ = 1 := by
    dsimp only [u₂, nw₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hne : Real.sqrt (dotProduct w₂ w₂) ≠ 0 := ne_of_gt hnw₂_pos
    field_simp [hne]; exact (Real.sq_sqrt (le_of_lt hw₂_n2_pos)).symm
  obtain ⟨F₂⟩ := exists_tangentFrame (by omega : 1 ≤ d - 2) hu₂_unit
  -- Nonlinearity of `η_±(ω(s))` around `s = 0` (`O(ρ) ‖s₁ - s₂‖`):
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  have hMBi_pos : 0 < MBi := by positivity
  let ME : ℝ := ∑ i : Fin d, ∑ j : Fin (d - 1), |TF.E i j| + 1
  have hME_pos : 0 < ME := by positivity
  let MG : ℝ := ∑ i : Fin d, ∑ j : Fin d, |G i j| + 1
  have hMG_pos : 0 < MG := by positivity
  let MQ : ℝ := ∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1
  have hMQ_pos : 0 < MQ := by positivity
  let L_u : ℝ := 2 * ((d : ℝ) + 1)
  have hLu_pos : 0 < L_u := by positivity
  have hη_lin : ∃ ρ_lin C_nl : ℝ, 0 < ρ_lin ∧ ρ_lin ≤ 1 / 2 ∧ 0 < C_nl ∧
      ∀ s₁ s₂ : Fin (d - 1) → ℝ, ‖s₁‖ ≤ ρ_lin → ‖s₂‖ ≤ ρ_lin →
        let ω₁ := R.Binv *ᵥ sphereChartGen u_star TF s₁
        let ω₂ := R.Binv *ᵥ sphereChartGen u_star TF s₂
        |(etaPlus p G ω₁ - etaPlus p G ω₂) - dotProduct g_p (s₁ - s₂)| ≤ C_nl * max ‖s₁‖ ‖s₂‖ * ‖s₁ - s₂‖ ∧
        |(etaMinus p G ω₁ - etaMinus p G ω₂) - dotProduct g_m (s₁ - s₂)| ≤ C_nl * max ‖s₁‖ ‖s₂‖ * ‖s₁ - s₂‖ := by
    -- Choose `ρ_lin` small enough that `c(ω(s)) ≥ c(ω*) / 2` for `‖s‖ ≤ ρ_lin`:
    have hcont_c : Continuous (fun s : Fin (d - 1) → ℝ => hypC p G (R.Binv *ᵥ sphereChartGen u_star TF s)) := by
      have hBi_c : Continuous (fun v : Fin d → ℝ => R.Binv *ᵥ v) := continuous_mulVec R.Binv
      have hsc_c : Continuous (sphereChartGen u_star TF) :=
        (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_u) fun a b => by
          rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]; exact sphereChartGen_lipschitz hu_unit TF a b).continuous
      exact (continuous_hypC p G).comp (hBi_c.comp hsc_c)
    have hc0_eq : hypC p G (R.Binv *ᵥ sphereChartGen u_star TF 0) = hypC p G ω_star := by
      have h0 : sphereChartGen u_star TF 0 = u_star := by unfold sphereChartGen; simp [mulVec_zero, dotProduct_zero]
      rw [h0]; dsimp only [u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    obtain ⟨ρ₁, hρ1_pos, hρ1⟩ := Metric.continuousAt_iff.mp hcont_c.continuousAt (hypC p G ω_star / 2) (half_pos hc_star_pos)
    let ρ_lin : ℝ := min (1 / 2) (ρ₁ / 2)
    have hρlin_pos : 0 < ρ_lin := lt_min (by norm_num) (half_pos hρ1_pos)
    have hρlin_half : ρ_lin ≤ 1 / 2 := min_le_left _ _
    let c_loc : ℝ := hypC p G ω_star / 2
    have hcloc_pos : 0 < c_loc := half_pos hc_star_pos
    let M_gQ : ℝ := 2 * MQ * MBi
    have hMgQ_pos : 0 < M_gQ := by positivity
    let L_C_loc : ℝ := 2 * (d : ℝ) * MG * (2 * MQ) * M_gQ + 1
    have hLCloc_pos : 0 < L_C_loc := by positivity
    let L_sqC_loc : ℝ := (1 / (2 * Real.sqrt c_loc)) * L_C_loc + 1
    have hLsqCloc_pos : 0 < L_sqC_loc := by positivity
    let C_u_nl : ℝ := (d : ℝ) * (1 + ME) + (d : ℝ) * ME + 1
    have hCunl_pos : 0 < C_u_nl := by positivity
    let C_nl : ℝ := (L_sqC_loc * (MBi * L_u) * (MBi * L_u) + L_sqC_loc * (MBi * L_u) * (MBi * L_u) +
      Real.sqrt (hypC p G ω_star) * MBi * C_u_nl) +
      Real.sqrt (hypA G) * ((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) + 1
    refine ⟨ρ_lin, C_nl, hρlin_pos, hρlin_half, by positivity, ?_⟩
    intro s₁ s₂ hs₁ hs₂
    let ρ := max ‖s₁‖ ‖s₂‖
    have hρ_le : ρ ≤ ρ_lin := max_le hs₁ hs₂
    have hρ_half : ρ ≤ 1 / 2 := le_trans hρ_le hρlin_half
    have hρ_nn : 0 ≤ ρ := le_trans (norm_nonneg s₁) (le_max_left _ _)
    let u₁' := sphereChartGen u_star TF s₁; let u₂' := sphereChartGen u_star TF s₂
    let ω₁ := R.Binv *ᵥ u₁'; let ω₂ := R.Binv *ᵥ u₂'
    have hu1_u : dotProduct u₁' u₁' = 1 := sphereChartGen_unit hu_unit TF s₁
    have hu2_u : dotProduct u₂' u₂' = 1 := sphereChartGen_unit hu_unit TF s₂
    have hω1_n : ‖ω₁‖ ≤ MBi :=
      le_trans (mulVec_norm_le R.Binv u₁') (by simpa [mul_one] using mul_le_mul_of_nonneg_left (unit_norm_le_one_gen hu1_u) (by positivity : 0 ≤ MBi))
    have hω2_n : ‖ω₂‖ ≤ MBi :=
      le_trans (mulVec_norm_le R.Binv u₂') (by simpa [mul_one] using mul_le_mul_of_nonneg_left (unit_norm_le_one_gen hu2_u) (by positivity : 0 ≤ MBi))
    have hωs_n : ‖ω_star‖ ≤ MBi := by
      have h1 : ω_star = R.Binv *ᵥ u_star := by dsimp only [u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
      rw [h1]
      exact le_trans (mulVec_norm_le R.Binv u_star) (by simpa [mul_one] using mul_le_mul_of_nonneg_left (unit_norm_le_one_gen hu_unit) (by positivity : 0 ≤ MBi))
    have h0_sc : sphereChartGen u_star TF 0 = u_star := by unfold sphereChartGen; simp [mulVec_zero, dotProduct_zero]
    have hω_diff : ‖ω₁ - ω₂‖ ≤ MBi * L_u * ‖s₁ - s₂‖ := by
      dsimp only [ω₁, ω₂]; rw [← mulVec_sub]
      calc ‖R.Binv *ᵥ (u₁' - u₂')‖ ≤ MBi * ‖u₁' - u₂'‖ := mulVec_norm_le R.Binv _
        _ ≤ MBi * (L_u * ‖s₁ - s₂‖) := mul_le_mul_of_nonneg_left (sphereChartGen_lipschitz hu_unit TF s₁ s₂) (by positivity)
        _ = _ := by ring
    have hω1_s : ‖ω₁ - ω_star‖ ≤ MBi * L_u * ρ := by
      have hrew : ω₁ - ω_star = R.Binv *ᵥ (u₁' - u_star) := by
        dsimp only [ω₁, u_star]; rw [mulVec_sub, mulVec_mulVec, R.hBinv_B, one_mulVec]
      rw [hrew]
      have h1 := sphereChartGen_lipschitz hu_unit TF s₁ 0; rw [h0_sc, sub_zero] at h1
      have h2 := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left (le_max_left ‖s₁‖ ‖s₂‖) (by positivity))) (by positivity))
      linarith
    have hω2_s : ‖ω₂ - ω_star‖ ≤ MBi * L_u * ρ := by
      have hrew : ω₂ - ω_star = R.Binv *ᵥ (u₂' - u_star) := by
        dsimp only [ω₂, u_star]; rw [mulVec_sub, mulVec_mulVec, R.hBinv_B, one_mulVec]
      rw [hrew]
      have h1 := sphereChartGen_lipschitz hu_unit TF s₂ 0; rw [h0_sc, sub_zero] at h1
      have h2 := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left (le_max_right ‖s₁‖ ‖s₂‖) (by positivity))) (by positivity))
      linarith
    -- Second-order chart approximation `‖(u₁' - u₂') - E (s₁ - s₂)‖ ≤ C_u_nl * ρ * ‖s₁ - s₂‖`:
    have hu_lin : ‖(u₁' - u₂') - TF.E *ᵥ (s₁ - s₂)‖ ≤ C_u_nl * ρ * ‖s₁ - s₂‖ := by
      let D₁ := Real.sqrt (1 + dotProduct s₁ s₁); let D₂ := Real.sqrt (1 + dotProduct s₂ s₂)
      have hss1 : 0 ≤ dotProduct s₁ s₁ ∧ dotProduct s₁ s₁ ≤ (d : ℝ) * ρ ^ 2 := by
        refine ⟨by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
        have h1 := sum_sq_le_card_mul_norm_sq s₁
        have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
        have h3 : ‖s₁‖ ^ 2 ≤ ρ ^ 2 := by
          have h1' : ‖s₁‖ ≤ ρ := le_max_left ‖s₁‖ ‖s₂‖
          nlinarith only [h1', norm_nonneg s₁]
        simpa [dotProduct, sq] using le_trans h1 (mul_le_mul h2 h3 (sq_nonneg _) (Nat.cast_nonneg d))
      have hss2 : 0 ≤ dotProduct s₂ s₂ ∧ dotProduct s₂ s₂ ≤ (d : ℝ) * ρ ^ 2 := by
        refine ⟨by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
        have h1 := sum_sq_le_card_mul_norm_sq s₂
        have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
        have h3 : ‖s₂‖ ^ 2 ≤ ρ ^ 2 := by
          have h2' : ‖s₂‖ ≤ ρ := le_max_right ‖s₁‖ ‖s₂‖
          nlinarith only [h2', norm_nonneg s₂]
        simpa [dotProduct, sq] using le_trans h1 (mul_le_mul h2 h3 (sq_nonneg _) (Nat.cast_nonneg d))
      have hD1_ge : 1 ≤ D₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss1.1])
      have hD2_ge : 1 ≤ D₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss2.1])
      have hinv_diff : |1 / D₁ - 1 / D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
        have hD_diff : |D₁ - D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
          have hsq : |D₁ - D₂| * (D₁ + D₂) = |dotProduct s₁ s₁ - dotProduct s₂ s₂| := by
            rw [← abs_of_pos (show 0 < D₁ + D₂ by linarith only [hD1_ge, hD2_ge]), ← abs_mul]
            congr 1
            have h1 := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₁ s₁ by linarith only [hss1.1])
            have h2 := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₂ s₂ by linarith only [hss2.1])
            dsimp only [D₁, D₂]; nlinarith only [h1, h2]
          have hid : dotProduct s₁ s₁ - dotProduct s₂ s₂ = dotProduct (s₁ - s₂) (s₁ + s₂) := by
            rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm s₁ s₂]; ring
          have hdot : |dotProduct (s₁ - s₂) (s₁ + s₂)| ≤ 2 * (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
            have hadd : ‖s₁ + s₂‖ ≤ 2 * ρ := le_trans (norm_add_le _ _) (by linarith [le_max_left ‖s₁‖ ‖s₂‖, le_max_right ‖s₁‖ ‖s₂‖])
            have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
            have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_right hd1 (norm_nonneg (s₁ - s₂))) hadd (norm_nonneg _) (by positivity))
            linarith only [h1]
          rw [hid] at hsq
          nlinarith only [hsq, hdot, hD1_ge, hD2_ge, abs_nonneg (D₁ - D₂)]
        have hrew : 1 / D₁ - 1 / D₂ = -(D₁ - D₂) / (D₁ * D₂) := by field_simp [show D₁ ≠ 0 by linarith only [hD1_ge], show D₂ ≠ 0 by linarith only [hD2_ge]]; ring
        have hD12_ge1 : 1 ≤ D₁ * D₂ := by nlinarith only [hD1_ge, hD2_ge]
        rw [hrew, abs_div, abs_neg, abs_of_pos (show 0 < D₁ * D₂ by linarith only [hD12_ge1])]
        have hdiv : |D₁ - D₂| / (D₁ * D₂) ≤ |D₁ - D₂| := by
          rw [div_le_iff₀ (show 0 < D₁ * D₂ by linarith only [hD12_ge1])]
          nlinarith only [hD12_ge1, abs_nonneg (D₁ - D₂)]
        linarith only [hdiv, hD_diff]
      have hD2_sub : |1 / D₂ - 1| ≤ (d : ℝ) * ρ := by
        have hD2s : |D₂ - 1| ≤ (d : ℝ) * ρ ^ 2 := by
          rw [abs_of_nonneg (by linarith only [hD2_ge])]
          have hsq : (D₂ - 1) * (D₂ + 1) = dotProduct s₂ s₂ := by
            have h2 := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₂ s₂ by linarith only [hss2.1])
            dsimp only [D₂]; nlinarith only [h2]
          nlinarith only [hsq, hss2.2, hD2_ge]
        have hrew : 1 / D₂ - 1 = -(D₂ - 1) / D₂ := by field_simp [show D₂ ≠ 0 by linarith only [hD2_ge]]; ring
        rw [hrew, abs_div, abs_neg, abs_of_pos (show 0 < D₂ by linarith only [hD2_ge])]
        have hdiv : |D₂ - 1| / D₂ ≤ |D₂ - 1| := by
          rw [div_le_iff₀ (show 0 < D₂ by linarith only [hD2_ge])]
          nlinarith only [hD2_ge, abs_nonneg (D₂ - 1)]
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_nn, hρ_half]
        have hmul := mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg d)
        linarith only [hdiv, hD2s, hmul]
      have hrew : (u₁' - u₂') - TF.E *ᵥ (s₁ - s₂) =
          (1 / D₁ - 1 / D₂) • (u_star + TF.E *ᵥ s₁) + (1 / D₂ - 1) • (TF.E *ᵥ (s₁ - s₂)) := by
        dsimp only [u₁', u₂', D₁, D₂, sphereChartGen]; rw [mulVec_sub]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      have h1 : ‖(1 / D₁ - 1 / D₂) • (u_star + TF.E *ᵥ s₁)‖ ≤ (d : ℝ) * (1 + ME) * ρ * ‖s₁ - s₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have ha : ‖u_star + TF.E *ᵥ s₁‖ ≤ 1 + ME := by
          have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs₁, hρlin_half]
          have hE1 : ‖TF.E *ᵥ s₁‖ ≤ ME :=
            le_trans (mulVec_norm_le TF.E s₁) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hs1_1 (by positivity : 0 ≤ ME))
          exact le_trans (norm_add_le _ _) (add_le_add (unit_norm_le_one_gen hu_unit) hE1)
        have := mul_le_mul hinv_diff ha (norm_nonneg _) (by positivity); linarith
      have h2 : ‖(1 / D₂ - 1) • (TF.E *ᵥ (s₁ - s₂))‖ ≤ (d : ℝ) * ME * ρ * ‖s₁ - s₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul hD2_sub (mulVec_norm_le TF.E (s₁ - s₂)) (norm_nonneg _) (by positivity)
        dsimp only [ME] at this ⊢; linarith only [this, show (d : ℝ) * ρ * (ME * ‖s₁ - s₂‖) = (d : ℝ) * ME * ρ * ‖s₁ - s₂‖ by ring]
      have htri := le_trans (norm_add_le _ _) (add_le_add h1 h2)
      dsimp only [C_u_nl]; nlinarith only [htri, hρ_nn, norm_nonneg (s₁ - s₂)]
    have hω_lin : ‖(ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))‖ ≤ MBi * C_u_nl * ρ * ‖s₁ - s₂‖ := by
      have hrew : (ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)) = R.Binv *ᵥ ((u₁' - u₂') - TF.E *ᵥ (s₁ - s₂)) := by
        dsimp only [ω₁, ω₂]; rw [← mulVec_sub, ← mulVec_sub]
      rw [hrew]
      have := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hu_lin (by positivity : 0 ≤ MBi)); linarith
    -- Linearizations of `√(c(ω)) ω₀` and `Q(ω)`:
    have hc1_loc : c_loc ≤ hypC p G ω₁ := by
      have hd1 : dist s₁ 0 < ρ₁ := by rw [dist_zero_right]; exact lt_of_le_of_lt hs₁ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ1_pos))
      have h := hρ1 hd1; rw [Real.dist_eq, hc0_eq] at h; dsimp only [c_loc, ω₁, u₁']; linarith [(abs_lt.mp h).1]
    have hc2_loc : c_loc ≤ hypC p G ω₂ := by
      have hd2 : dist s₂ 0 < ρ₁ := by rw [dist_zero_right]; exact lt_of_le_of_lt hs₂ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ1_pos))
      have h := hρ1 hd2; rw [Real.dist_eq, hc0_eq] at h; dsimp only [c_loc, ω₂, u₂']; linarith [(abs_lt.mp h).1]
    have hcs_loc : c_loc ≤ hypC p G ω_star := by dsimp only [c_loc]; linarith
    have hsq_lip_pair : ∀ x y : Fin d → ℝ, ‖x‖ ≤ MBi → ‖y‖ ≤ MBi → c_loc ≤ hypC p G x → c_loc ≤ hypC p G y →
        |Real.sqrt (hypC p G x) - Real.sqrt (hypC p G y)| ≤ L_sqC_loc * ‖x - y‖ := by
      intro x y hxn hyn hcx hcy
      have hgx : ‖gradQ p x‖ ≤ M_gQ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; simp only [gradQ, Real.norm_eq_abs]
        by_cases hj : j.val = 0
        · simp [hj]; positivity
        · simp only [hj, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hq : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
            have := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨j.val - 1, by omega⟩)
            dsimp only [MQ]; linarith
          have hx : |x j| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxn
          have := mul_le_mul hq hx (abs_nonneg _) (by positivity : 0 ≤ MQ); dsimp only [M_gQ]; linarith
      have hgy : ‖gradQ p y‖ ≤ M_gQ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; simp only [gradQ, Real.norm_eq_abs]
        by_cases hj : j.val = 0
        · simp [hj]; positivity
        · simp only [hj, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hq : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
            have := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨j.val - 1, by omega⟩)
            dsimp only [MQ]; linarith
          have hy : |y j| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j) hyn
          have := mul_le_mul hq hy (abs_nonneg _) (by positivity : 0 ≤ MQ); dsimp only [M_gQ]; linarith
      have hg_diff : ‖gradQ p x - gradQ p y‖ ≤ 2 * MQ * ‖x - y‖ := by
        have hrew : gradQ p x - gradQ p y = gradQ p (x - y) := by
          have := gradQ_add p (x - y) y; rw [sub_add_cancel] at this; ext j; have hj := congr_fun this j; simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith
        rw [hrew, pi_norm_le_iff_of_nonneg (by positivity)]; intro j; simp only [gradQ, Real.norm_eq_abs]
        by_cases hj : j.val = 0
        · simp [hj]; positivity
        · simp only [hj, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hq : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
            have := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨j.val - 1, by omega⟩)
            dsimp only [MQ]; linarith
          have hxy : |(x - y) j| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
          have := mul_le_mul hq hxy (abs_nonneg _) (by positivity : 0 ≤ MQ); linarith
      have hC_d : |hypC p G x - hypC p G y| ≤ L_C_loc * ‖x - y‖ := by
        have hrew : hypC p G x - hypC p G y =
            dotProduct (gradQ p x - gradQ p y) (G *ᵥ gradQ p x) + dotProduct (gradQ p y) (G *ᵥ (gradQ p x - gradQ p y)) := by
          unfold hypC; rw [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
        rw [hrew]
        have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hg_diff (Nat.cast_nonneg d))
          (le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hgx (by positivity : 0 ≤ MG))) (norm_nonneg _) (by positivity))
        have h2 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hgy (Nat.cast_nonneg d))
          (le_trans (mulVec_norm_le G _) (mul_le_mul_of_nonneg_left hg_diff (by positivity : 0 ≤ MG))) (norm_nonneg _) (by positivity))
        have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2); dsimp only [L_C_loc]; nlinarith only [htri, norm_nonneg (x - y)]
      have h1 := (sqrt_lip_on_lower hcloc_pos hcx hcy).1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hC_d (by positivity))
      dsimp only [L_sqC_loc]; nlinarith only [h2, norm_nonneg (x - y)]
    have hv1_dot : dotProduct v₁ (s₁ - s₂) = (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩ := by
      dsimp only [v₁]
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, symm_bilin_comm R.hBinv_symm, dotProduct_comm]
      simp [e₀, QuadricCubicSpec.dotProduct_single_left]
    have hv2_dot : dotProduct v₂ (s₁ - s₂) = dotProduct (gradQ p ω_star) (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) := by
      dsimp only [v₂]
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, symm_bilin_comm R.hBinv_symm, dotProduct_comm]
    have hterm_s : |(Real.sqrt (hypC p G ω₁) * ω₁ ⟨0, by omega⟩ - Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩) -
        Real.sqrt (hypC p G ω_star) * dotProduct v₁ (s₁ - s₂)| ≤
        (L_sqC_loc * (MBi * L_u) * (MBi * L_u) + L_sqC_loc * (MBi * L_u) * (MBi * L_u) +
          Real.sqrt (hypC p G ω_star) * MBi * C_u_nl) * ρ * ‖s₁ - s₂‖ := by
      rw [hv1_dot]
      have hrew : (Real.sqrt (hypC p G ω₁) * ω₁ ⟨0, by omega⟩ - Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩) -
          Real.sqrt (hypC p G ω_star) * (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩ =
          (Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (ω₁ ⟨0, by omega⟩ - ω_star ⟨0, by omega⟩) +
          (Real.sqrt (hypC p G ω₂) - Real.sqrt (hypC p G ω_star)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩) +
          Real.sqrt (hypC p G ω_star) * ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩ := by
        simp only [Pi.sub_apply, hω_star.2.1, sub_zero]; ring
      rw [hrew]
      have ha : |(Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (ω₁ ⟨0, by omega⟩ - ω_star ⟨0, by omega⟩)| ≤
          L_sqC_loc * (MBi * L_u) * (MBi * L_u) * ρ * ‖s₁ - s₂‖ := by
        rw [abs_mul]
        have h1 := le_trans (hsq_lip_pair ω₁ ω₂ hω1_n hω2_n hc1_loc hc2_loc) (mul_le_mul_of_nonneg_left hω_diff (by positivity))
        have h2 : |ω₁ ⟨0, by omega⟩ - ω_star ⟨0, by omega⟩| ≤ MBi * L_u * ρ :=
          le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω_star) _) hω1_s
        have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity); linarith
      have hb : |(Real.sqrt (hypC p G ω₂) - Real.sqrt (hypC p G ω_star)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩)| ≤
          L_sqC_loc * (MBi * L_u) * (MBi * L_u) * ρ * ‖s₁ - s₂‖ := by
        rw [abs_mul]
        have h1 := le_trans (hsq_lip_pair ω₂ ω_star hω2_n hωs_n hc2_loc hcs_loc) (mul_le_mul_of_nonneg_left hω2_s (by positivity))
        have h2 : |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| ≤ MBi * L_u * ‖s₁ - s₂‖ :=
          le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) _) hω_diff
        have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity); linarith
      have hc : |Real.sqrt (hypC p G ω_star) * ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩| ≤
          Real.sqrt (hypC p G ω_star) * MBi * C_u_nl * ρ * ‖s₁ - s₂‖ := by
        rw [abs_mul, abs_of_pos hsq_cs_pos]
        have h1 : |((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩| ≤ MBi * C_u_nl * ρ * ‖s₁ - s₂‖ :=
          le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩) hω_lin
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hsq_cs_pos); linarith
      have htri1 := abs_add_le ((Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (ω₁ ⟨0, by omega⟩ - ω_star ⟨0, by omega⟩) +
          (Real.sqrt (hypC p G ω₂) - Real.sqrt (hypC p G ω_star)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩))
        (Real.sqrt (hypC p G ω_star) * ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) ⟨0, by omega⟩)
      have htri2 := abs_add_le ((Real.sqrt (hypC p G ω₁) - Real.sqrt (hypC p G ω₂)) * (ω₁ ⟨0, by omega⟩ - ω_star ⟨0, by omega⟩))
        ((Real.sqrt (hypC p G ω₂) - Real.sqrt (hypC p G ω_star)) * (ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩))
      linarith only [htri1, htri2, ha, hb, hc]
    have hterm_q : |(quadForm p ω₁ - quadForm p ω₂) - dotProduct v₂ (s₁ - s₂)| ≤
        ((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) * ρ * ‖s₁ - s₂‖ := by
      rw [hv2_dot]
      have hQ_exact : quadForm p ω₁ - quadForm p ω₂ =
          dotProduct (gradQ p ω_star) (ω₁ - ω₂) +
          ∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
            ((ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) + (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩)) := by
        -- Rewrite `dotProduct (gradQ p ω_star) (ω₁ - ω₂)` as `∑ 2 qCoeff_i ω*_i (ω₁_i - ω₂_i)`:
        have hdot_g : dotProduct (gradQ p ω_star) (ω₁ - ω₂) =
            ∑ i : Fin (k₀ + k₂), 2 * p.qCoeff i * ω_star ⟨1 + i.val, by omega⟩ *
              (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) := by
          let s0 : Finset (Fin d) := {⟨0, by omega⟩}
          let s1 : Finset (Fin d) := Finset.univ.image (fun i : Fin (k₀ + k₂) => (⟨1 + i.val, by omega⟩ : Fin d))
          have hdisj : Disjoint s0 s1 := by
            rw [Finset.disjoint_left]; intro idx h0 h1
            simp only [s0, Finset.mem_singleton] at h0
            rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
            have := congr_arg Fin.val (hi.trans h0); simp at this
          have hunion : s0 ∪ s1 = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1, Finset.mem_singleton, Finset.mem_image, true_and]
            by_cases hj : j.val = 0
            · left; ext; exact hj
            · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
          unfold dotProduct
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          simp only [gradQ, ↓reduceDIte, zero_mul, zero_add]
          rw [Finset.sum_image (fun a _ b _ hab => by ext; have := congr_arg Fin.val hab; dsimp at this; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : 1 + i.val ≠ 0 := by omega
          have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
          simp only [hne, ↓reduceDIte, hidx, Pi.sub_apply]
        rw [hdot_g, ← Finset.sum_add_distrib]
        unfold quadForm; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hrew : (quadForm p ω₁ - quadForm p ω₂) - dotProduct (gradQ p ω_star) (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) =
          dotProduct (gradQ p ω_star) ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))) +
          ∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
            ((ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) + (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩)) := by
        rw [hQ_exact, dotProduct_sub (gradQ p ω_star) (ω₁ - ω₂) (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)))]; ring
      rw [hrew]
      have hgs_n : ‖gradQ p ω_star‖ ≤ M_gQ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; simp only [gradQ, Real.norm_eq_abs]
        by_cases hj : j.val = 0
        · simp [hj]; positivity
        · simp only [hj, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hq : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
            have := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨j.val - 1, by omega⟩)
            dsimp only [MQ]; linarith
          have hx : |ω_star j| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω_star j) hωs_n
          have := mul_le_mul hq hx (abs_nonneg _) (by positivity : 0 ≤ MQ); dsimp only [M_gQ]; linarith
      have ha : |dotProduct (gradQ p ω_star) ((ω₁ - ω₂) - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)))| ≤
          (d : ℝ) * M_gQ * MBi * C_u_nl * ρ * ‖s₁ - s₂‖ := by
        have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hgs_n (Nat.cast_nonneg d)) hω_lin (norm_nonneg _) (by positivity))
        linarith
      have hb : |∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
            ((ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) + (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩))| ≤
          2 * MQ * (MBi * L_u) * (MBi * L_u) * ρ * ‖s₁ - s₂‖ := by
        calc _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i * (ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩) *
              ((ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) + (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| * ((MBi * L_u * ‖s₁ - s₂‖) * (2 * MBi * L_u * ρ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 : |ω₁ ⟨1 + i.val, by omega⟩ - ω₂ ⟨1 + i.val, by omega⟩| ≤ MBi * L_u * ‖s₁ - s₂‖ :=
                le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) _) hω_diff
              have h2a : |ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩| ≤ MBi * L_u * ρ :=
                le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω_star) _) hω1_s
              have h2b : |ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩| ≤ MBi * L_u * ρ :=
                le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₂ - ω_star) _) hω2_s
              have h2 : |(ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) + (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩)| ≤
                  2 * MBi * L_u * ρ := by linarith [abs_add_le (ω₁ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩) (ω₂ ⟨1 + i.val, by omega⟩ - ω_star ⟨1 + i.val, by omega⟩)]
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (∑ i : Fin (k₀ + k₂), |p.qCoeff i|) * ((MBi * L_u * ‖s₁ - s₂‖) * (2 * MBi * L_u * ρ)) := by rw [← Finset.sum_mul]
          _ ≤ MQ * ((MBi * L_u * ‖s₁ - s₂‖) * (2 * MBi * L_u * ρ)) :=
              mul_le_mul_of_nonneg_right (by dsimp only [MQ]; linarith) (by positivity)
          _ = 2 * MQ * (MBi * L_u) * (MBi * L_u) * ρ * ‖s₁ - s₂‖ := by ring
      exact le_trans (abs_add_le _ _) (by linarith only [ha, hb])
    constructor
    · have hrew : (etaPlus p G ω₁ - etaPlus p G ω₂) - dotProduct g_p (s₁ - s₂) =
          ((Real.sqrt (hypC p G ω₁) * ω₁ ⟨0, by omega⟩ - Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩) -
            Real.sqrt (hypC p G ω_star) * dotProduct v₁ (s₁ - s₂)) -
          Real.sqrt (hypA G) * ((quadForm p ω₁ - quadForm p ω₂) - dotProduct v₂ (s₁ - s₂)) := by
        unfold etaPlus g_p; rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hrew]
      have hq' : |Real.sqrt (hypA G) * ((quadForm p ω₁ - quadForm p ω₂) - dotProduct v₂ (s₁ - s₂))| ≤
          Real.sqrt (hypA G) * (((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) * ρ * ‖s₁ - s₂‖) := by
        rw [abs_mul, abs_of_pos hsq_a_pos]
        exact mul_le_mul_of_nonneg_left hterm_q (le_of_lt hsq_a_pos)
      have htri := le_trans (abs_sub _ _) (add_le_add hterm_s hq')
      have hsum : (L_sqC_loc * (MBi * L_u) * (MBi * L_u) + L_sqC_loc * (MBi * L_u) * (MBi * L_u) +
            Real.sqrt (hypC p G ω_star) * MBi * C_u_nl) * ρ * ‖s₁ - s₂‖ +
          Real.sqrt (hypA G) * (((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) * ρ * ‖s₁ - s₂‖) ≤
          C_nl * ρ * ‖s₁ - s₂‖ := by
        dsimp only [C_nl]; nlinarith only [hρ_nn, norm_nonneg (s₁ - s₂)]
      exact le_trans htri hsum
    · have hrew : (etaMinus p G ω₁ - etaMinus p G ω₂) - dotProduct g_m (s₁ - s₂) =
          ((Real.sqrt (hypC p G ω₁) * ω₁ ⟨0, by omega⟩ - Real.sqrt (hypC p G ω₂) * ω₂ ⟨0, by omega⟩) -
            Real.sqrt (hypC p G ω_star) * dotProduct v₁ (s₁ - s₂)) +
          Real.sqrt (hypA G) * ((quadForm p ω₁ - quadForm p ω₂) - dotProduct v₂ (s₁ - s₂)) := by
        unfold etaMinus g_m; rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hrew]
      have hq' : |Real.sqrt (hypA G) * ((quadForm p ω₁ - quadForm p ω₂) - dotProduct v₂ (s₁ - s₂))| ≤
          Real.sqrt (hypA G) * (((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) * ρ * ‖s₁ - s₂‖) := by
        rw [abs_mul, abs_of_pos hsq_a_pos]
        exact mul_le_mul_of_nonneg_left hterm_q (le_of_lt hsq_a_pos)
      have htri := le_trans (abs_add_le _ _) (add_le_add hterm_s hq')
      have hsum : (L_sqC_loc * (MBi * L_u) * (MBi * L_u) + L_sqC_loc * (MBi * L_u) * (MBi * L_u) +
            Real.sqrt (hypC p G ω_star) * MBi * C_u_nl) * ρ * ‖s₁ - s₂‖ +
          Real.sqrt (hypA G) * (((d : ℝ) * M_gQ * MBi * C_u_nl + 2 * MQ * (MBi * L_u) * (MBi * L_u)) * ρ * ‖s₁ - s₂‖) ≤
          C_nl * ρ * ‖s₁ - s₂‖ := by
        dsimp only [C_nl]; nlinarith only [hρ_nn, norm_nonneg (s₁ - s₂)]
      exact le_trans htri hsum
  obtain ⟨ρ_lin, C_nl, hρlin_pos, hρlin_half, hCnl_pos, hη_approx⟩ := hη_lin
  -- Expansiveness constant `K_s` of `(η_+, η_-, (F₁.E * F₂.E)ᵀ s)` on `‖s‖ ≤ ρ`:
  let MF1 : ℝ := ∑ i : Fin (d - 1), ∑ j : Fin (d - 2), |F₁.E i j| + 1
  have hMF1_pos : 0 < MF1 := by positivity
  let MF2 : ℝ := ∑ i : Fin (d - 2), ∑ j : Fin (d - 3), |F₂.E i j| + 1
  have hMF2_pos : 0 < MF2 := by positivity
  let β : ℝ := |dotProduct g_m u₁|
  have hβ_nn : 0 ≤ β := abs_nonneg _
  let K₁ : ℝ := 1 / ngp + MF1 * (1 + β / ngp) / nw₂ + MF1 * MF2 + 1
  have hK1_pos : 0 < K₁ := by positivity
  let K₂ : ℝ := (1 / ngp + MF1 * (1 + β / ngp) / nw₂) * C_nl + 1
  have hK2_pos : 0 < K₂ := by positivity
  let ρ_exp : ℝ := min ρ_lin (1 / (2 * K₂))
  have hρexp_pos : 0 < ρ_exp := lt_min hρlin_pos (div_pos one_pos (by positivity))
  refine ⟨TF, (F₁.E * F₂.E)ᵀ, ρ_exp, K₁, hρexp_pos, hK1_pos, ?_⟩
  · intro s₁ s₂ hs₁ hs₂ ω₁ ω₂ z₁ z₂
    have hs₁_lin : ‖s₁‖ ≤ ρ_lin := le_trans hs₁ (min_le_left _ _)
    have hs₂_lin : ‖s₂‖ ≤ ρ_lin := le_trans hs₂ (min_le_left _ _)
    obtain ⟨hapP, hapM⟩ := hη_approx s₁ s₂ hs₁_lin hs₂_lin
    have hmax_le : max ‖s₁‖ ‖s₂‖ ≤ ρ_exp := max_le hs₁ hs₂
    let Δs := s₁ - s₂
    -- Decompose `Δs = (u₁·Δs) u₁ + F₁.E *ᵥ ((u₂ · F₁.Eᵀ Δs) u₂ + F₂.E *ᵥ (F₂.Eᵀ F₁.Eᵀ Δs))`!
    have hdec1 : Δs = (dotProduct Δs u₁) • u₁ + F₁.E *ᵥ (F₁.Eᵀ *ᵥ Δs) := F₁.hexpand Δs
    have hdec2 : F₁.Eᵀ *ᵥ Δs = (dotProduct (F₁.Eᵀ *ᵥ Δs) u₂) • u₂ + F₂.E *ᵥ (F₂.Eᵀ *ᵥ (F₁.Eᵀ *ᵥ Δs)) := F₂.hexpand _
    have hz_eq : F₂.Eᵀ *ᵥ (F₁.Eᵀ *ᵥ Δs) = z₁ - z₂ := by
      dsimp only [z₁, z₂, Δs]; rw [Matrix.transpose_mul, ← mulVec_sub, mulVec_mulVec]
    have hdec : Δs = (dotProduct Δs u₁) • u₁ +
        (dotProduct (F₁.Eᵀ *ᵥ Δs) u₂) • (F₁.E *ᵥ u₂) + F₁.E *ᵥ (F₂.E *ᵥ (z₁ - z₂)) := by
      have h1 := hdec1
      rw [hdec2, hz_eq, mulVec_add, mulVec_smul] at h1
      rw [← add_assoc] at h1
      exact h1
    have hu1_dot : |dotProduct Δs u₁| ≤ (|etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) / ngp := by
      have hgp_dot : dotProduct g_p Δs = ngp * dotProduct Δs u₁ := by
        dsimp only [u₁]; rw [dotProduct_smul, dotProduct_comm, smul_eq_mul]
        field_simp [ne_of_gt hngp_pos]
      have h1 : ngp * |dotProduct Δs u₁| = |dotProduct g_p Δs| := by rw [hgp_dot, abs_mul, abs_of_pos hngp_pos]
      have h2 : |dotProduct g_p Δs| ≤ |etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖ := by
        have h3 : |dotProduct g_p Δs| - |etaPlus p G ω₁ - etaPlus p G ω₂| ≤ |(etaPlus p G ω₁ - etaPlus p G ω₂) - dotProduct g_p Δs| := by
          rw [abs_sub_comm (etaPlus p G ω₁ - etaPlus p G ω₂) (dotProduct g_p Δs)]
          exact abs_sub_abs_le_abs_sub _ _
        have h4 : C_nl * max ‖s₁‖ ‖s₂‖ * ‖Δs‖ ≤ C_nl * ρ_exp * ‖Δs‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hCnl_pos)) (norm_nonneg _)
        linarith only [hapP, h3, h4]
      rw [le_div_iff₀ hngp_pos, mul_comm]; linarith only [h1, h2]
    have hu2_dot : |dotProduct (F₁.Eᵀ *ᵥ Δs) u₂| ≤
        (|etaMinus p G ω₁ - etaMinus p G ω₂| + C_nl * ρ_exp * ‖Δs‖ + β * |dotProduct Δs u₁|) / nw₂ := by
      have hgm_split : dotProduct g_m Δs = nw₂ * dotProduct (F₁.Eᵀ *ᵥ Δs) u₂ + dotProduct g_m u₁ * dotProduct Δs u₁ := by
        have h1 := congr_arg (fun v => dotProduct g_m v) hdec1
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
        have h2 : dotProduct g_m (F₁.E *ᵥ (F₁.Eᵀ *ᵥ Δs)) = dotProduct w₂ (F₁.Eᵀ *ᵥ Δs) := by
          dsimp only [w₂]; rw [dotProduct_mulVec, ← mulVec_transpose]
        have h3 : dotProduct w₂ (F₁.Eᵀ *ᵥ Δs) = nw₂ * dotProduct (F₁.Eᵀ *ᵥ Δs) u₂ := by
          dsimp only [u₂]; rw [dotProduct_smul, dotProduct_comm, smul_eq_mul]
          field_simp [ne_of_gt hnw₂_pos]
        rw [h1, h2, h3]; ring
      have h1 : nw₂ * |dotProduct (F₁.Eᵀ *ᵥ Δs) u₂| ≤ |dotProduct g_m Δs| + β * |dotProduct Δs u₁| := by
        have heq : nw₂ * dotProduct (F₁.Eᵀ *ᵥ Δs) u₂ = dotProduct g_m Δs - dotProduct g_m u₁ * dotProduct Δs u₁ := by linarith
        have h_abs := congr_arg abs heq
        rw [abs_mul, abs_of_pos hnw₂_pos] at h_abs
        have htri : |dotProduct g_m Δs - dotProduct g_m u₁ * dotProduct Δs u₁| ≤
            |dotProduct g_m Δs| + |dotProduct g_m u₁| * |dotProduct Δs u₁| := by
          rw [← abs_mul]; exact abs_sub _ _
        dsimp only [β]; linarith only [h_abs, htri]
      have h2 : |dotProduct g_m Δs| ≤ |etaMinus p G ω₁ - etaMinus p G ω₂| + C_nl * ρ_exp * ‖Δs‖ := by
        have h3 : |dotProduct g_m Δs| - |etaMinus p G ω₁ - etaMinus p G ω₂| ≤ |(etaMinus p G ω₁ - etaMinus p G ω₂) - dotProduct g_m Δs| := by
          rw [abs_sub_comm (etaMinus p G ω₁ - etaMinus p G ω₂) (dotProduct g_m Δs)]
          exact abs_sub_abs_le_abs_sub _ _
        have h4 : C_nl * max ‖s₁‖ ‖s₂‖ * ‖Δs‖ ≤ C_nl * ρ_exp * ‖Δs‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hCnl_pos)) (norm_nonneg _)
        linarith only [hapM, h3, h4]
      rw [le_div_iff₀ hnw₂_pos, mul_comm]; linarith only [h1, h2]
    have hu1_n : ‖u₁‖ ≤ 1 := unit_norm_le_one_gen hu₁_unit
    have hu2_n : ‖u₂‖ ≤ 1 := unit_norm_le_one_gen hu₂_unit
    have hF1u2 : ‖F₁.E *ᵥ u₂‖ ≤ MF1 := by
      have h0 : ‖F₁.E *ᵥ u₂‖ ≤ MF1 * ‖u₂‖ := mulVec_norm_le F₁.E u₂
      exact le_trans h0 (by simpa [mul_one] using mul_le_mul_of_nonneg_left hu2_n (le_of_lt hMF1_pos))
    have hF12z : ‖F₁.E *ᵥ (F₂.E *ᵥ (z₁ - z₂))‖ ≤ MF1 * MF2 * ‖z₁ - z₂‖ := by
      calc ‖F₁.E *ᵥ (F₂.E *ᵥ (z₁ - z₂))‖ ≤ MF1 * ‖F₂.E *ᵥ (z₁ - z₂)‖ := mulVec_norm_le F₁.E _
        _ ≤ MF1 * (MF2 * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (mulVec_norm_le F₂.E _) (by positivity)
        _ = _ := by ring
    have hΔs_tri : ‖Δs‖ ≤ |dotProduct Δs u₁| + MF1 * |dotProduct (F₁.Eᵀ *ᵥ Δs) u₂| + MF1 * MF2 * ‖z₁ - z₂‖ := by
      have ht1 : ‖dotProduct Δs u₁ • u₁‖ ≤ |dotProduct Δs u₁| := by
        rw [norm_smul, Real.norm_eq_abs]
        simpa [mul_one] using mul_le_mul_of_nonneg_left hu1_n (abs_nonneg (dotProduct Δs u₁))
      have ht2 : ‖dotProduct (F₁.Eᵀ *ᵥ Δs) u₂ • (F₁.E *ᵥ u₂)‖ ≤ MF1 * |dotProduct (F₁.Eᵀ *ᵥ Δs) u₂| := by
        rw [norm_smul, Real.norm_eq_abs]
        have h0 := mul_le_mul_of_nonneg_left hF1u2 (abs_nonneg (dotProduct (F₁.Eᵀ *ᵥ Δs) u₂))
        linarith only [h0]
      have hnorm_eq : ‖Δs‖ = ‖(dotProduct Δs u₁) • u₁ + (dotProduct (F₁.Eᵀ *ᵥ Δs) u₂) • (F₁.E *ᵥ u₂) + F₁.E *ᵥ (F₂.E *ᵥ (z₁ - z₂))‖ :=
        congr_arg norm hdec
      have htri1 := norm_add_le ((dotProduct Δs u₁) • u₁ + (dotProduct (F₁.Eᵀ *ᵥ Δs) u₂) • (F₁.E *ᵥ u₂)) (F₁.E *ᵥ (F₂.E *ᵥ (z₁ - z₂)))
      have htri2 := norm_add_le ((dotProduct Δs u₁) • u₁) ((dotProduct (F₁.Eᵀ *ᵥ Δs) u₂) • (F₁.E *ᵥ u₂))
      linarith only [hnorm_eq, htri1, htri2, ht1, ht2, hF12z]
    have hρK2 : K₂ * ρ_exp ≤ 1 / 2 := by
      have h1 : ρ_exp ≤ 1 / (2 * K₂) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K₂)
      have hs : K₂ * (1 / (2 * K₂)) = 1 / 2 := by field_simp [show K₂ ≠ 0 by positivity]
      linarith
    -- Combine `hu1_dot` and `hu2_dot` into `‖Δs‖ ≤ K₁ (...) + K₂ * ρ_exp * ‖Δs‖`:
    have hu2_comb : MF1 * |dotProduct (F₁.Eᵀ *ᵥ Δs) u₂| ≤
        (MF1 / nw₂) * (|etaMinus p G ω₁ - etaMinus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) +
        (MF1 * β / (nw₂ * ngp)) * (|etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) := by
      have hm1 := mul_le_mul_of_nonneg_left hu2_dot (by positivity : 0 ≤ MF1)
      have hm2 := mul_le_mul_of_nonneg_left hu1_dot (by positivity : 0 ≤ MF1 * β / nw₂)
      have hrew1 : MF1 * ((|etaMinus p G ω₁ - etaMinus p G ω₂| + C_nl * ρ_exp * ‖Δs‖ + β * |dotProduct Δs u₁|) / nw₂) =
          (MF1 / nw₂) * (|etaMinus p G ω₁ - etaMinus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) + (MF1 * β / nw₂) * |dotProduct Δs u₁| := by
        field_simp [ne_of_gt hnw₂_pos]
      have hrew2 : (MF1 * β / nw₂) * ((|etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) / ngp) =
          (MF1 * β / (nw₂ * ngp)) * (|etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) := by
        field_simp [ne_of_gt hnw₂_pos, ne_of_gt hngp_pos]
      linarith
    have hK1_coef1 : 1 / ngp + MF1 * β / (nw₂ * ngp) ≤ K₁ := by
      have hrew : MF1 * (1 + β / ngp) / nw₂ = MF1 / nw₂ + MF1 * β / (nw₂ * ngp) := by
        field_simp [ne_of_gt hnw₂_pos, ne_of_gt hngp_pos]
      dsimp only [K₁]; rw [hrew]; linarith [show 0 ≤ MF1 / nw₂ by positivity, show 0 ≤ MF1 * MF2 by positivity]
    have hK1_coef2 : MF1 / nw₂ ≤ K₁ := by
      have hrew : MF1 * (1 + β / ngp) / nw₂ = MF1 / nw₂ + MF1 * β / (nw₂ * ngp) := by
        field_simp [ne_of_gt hnw₂_pos, ne_of_gt hngp_pos]
      dsimp only [K₁]; rw [hrew]; linarith [show 0 ≤ 1 / ngp by positivity, show 0 ≤ MF1 * β / (nw₂ * ngp) by positivity, show 0 ≤ MF1 * MF2 by positivity]
    have hK1_coef3 : MF1 * MF2 ≤ K₁ := by dsimp only [K₁]; linarith [show 0 ≤ 1 / ngp by positivity, show 0 ≤ MF1 * (1 + β / ngp) / nw₂ by positivity]
    have hK2_coef : (1 / ngp + MF1 / nw₂ + MF1 * β / (nw₂ * ngp)) * C_nl ≤ K₂ := by
      have hrew : MF1 * (1 + β / ngp) / nw₂ = MF1 / nw₂ + MF1 * β / (nw₂ * ngp) := by
        field_simp [ne_of_gt hnw₂_pos, ne_of_gt hngp_pos]
      dsimp only [K₂]; rw [hrew]; linarith
    have hlin_comb : ‖Δs‖ ≤ K₁ * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) +
        (K₂ * ρ_exp) * ‖Δs‖ := by
      have ha1 : (1 / ngp + MF1 * β / (nw₂ * ngp)) * |etaPlus p G ω₁ - etaPlus p G ω₂| ≤ K₁ * |etaPlus p G ω₁ - etaPlus p G ω₂| :=
        mul_le_mul_of_nonneg_right hK1_coef1 (abs_nonneg _)
      have ha2 : (MF1 / nw₂) * |etaMinus p G ω₁ - etaMinus p G ω₂| ≤ K₁ * |etaMinus p G ω₁ - etaMinus p G ω₂| :=
        mul_le_mul_of_nonneg_right hK1_coef2 (abs_nonneg _)
      have ha3 : MF1 * MF2 * ‖z₁ - z₂‖ ≤ K₁ * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hK1_coef3 (norm_nonneg _)
      have ha4 : (1 / ngp + MF1 / nw₂ + MF1 * β / (nw₂ * ngp)) * (C_nl * ρ_exp * ‖Δs‖) ≤ (K₂ * ρ_exp) * ‖Δs‖ := by
        have := mul_le_mul_of_nonneg_right hK2_coef (mul_nonneg (le_of_lt hρexp_pos) (norm_nonneg Δs)); linarith
      have hu1' : (|etaPlus p G ω₁ - etaPlus p G ω₂| + C_nl * ρ_exp * ‖Δs‖) / ngp =
          (1 / ngp) * |etaPlus p G ω₁ - etaPlus p G ω₂| + (1 / ngp) * (C_nl * ρ_exp * ‖Δs‖) := by ring
      rw [hu1'] at hu1_dot
      linarith only [hΔs_tri, hu1_dot, hu2_comb, ha1, ha2, ha3, ha4]
    have hhalf := mul_le_mul_of_nonneg_right hρK2 (norm_nonneg Δs)
    linarith only [hlin_comb, hhalf]

set_option maxHeartbeats 800000 in
/-- Local measure-zero theorem around any single point `ω* ∈ ZSet p M`. -/
lemma ZSet_local_ball_null {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    {ω_star : Fin (1 + k₀ + k₂) → ℝ} (hω_star : ω_star ∈ ZSet p M) :
    let R := mkSPDRoot B.hM.1
    ∃ ρ_u δ_loc : ℝ, 0 < ρ_u ∧ 0 < δ_loc ∧ δ_loc < B.r₀ ∧
      volume { x₀ : Fin (1 + k₀ + k₂) → ℝ |
        x₀ ≠ 0 ∧
        let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
        let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
        ‖u₀ - R.B *ᵥ ω_star‖ < ρ_u ∧
        ∃ x : ℝ → Fin (1 + k₀ + k₂) → ℝ, x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
          (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_loc ^ 2 ∧
            let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
            let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
            |ω_t ⟨0, by omega⟩| ≤ δ_loc ∧ |quadForm p ω_t| ≤ δ_loc) } = 0 := by
  intro R
  let d : ℕ := 1 + k₀ + k₂
  have hd3 : 3 ≤ d := by dsimp [d]; have := p.hk₀.1; have := p.hk₂.1; omega
  let G := R.S
  let u_star : Fin d → ℝ := R.B *ᵥ ω_star
  have hu_unit : dotProduct u_star u_star = 1 := by dsimp only [u_star]; rw [R.dot_B]; exact hω_star.1
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  have hMBi_pos : 0 < MBi := by positivity
  let L_u : ℝ := 2 * ((d : ℝ) + 1)
  have hLu_pos : 0 < L_u := by positivity
  obtain ⟨TF, P_proj, ρ_exp, K₁, hρexp_pos, hK1_pos, hs_exp⟩ := ZSet_local_eta_expansive B hω_star
  let MEt : ℝ := ∑ i : Fin (d - 1), ∑ j : Fin d, |TF.Eᵀ i j| + 1
  have hMEt_pos : 0 < MEt := by positivity
  -- Choose `ε_y` from `ZSet_trapped_cone_ineq` small enough to absorb `ε_y² ‖Δω‖₂²` into `(1/2)(Δη_+)²`!
  obtain ⟨M_r, ε_y_max, hMr_ge1, hεmax_pos, hcone_Z⟩ := ZSet_trapped_cone_ineq B
  let C_ωs : ℝ := Real.sqrt (d : ℝ) * MBi * L_u * (2 * K₁)
  have hCωs_pos : 0 < C_ωs := by positivity
  let ε_y : ℝ := min ε_y_max (1 / (4 * C_ωs + 1))
  have hεy_pos : 0 < ε_y := lt_min hεmax_pos (div_pos one_pos (by positivity))
  obtain ⟨δ_cone, hδcone_pos, hδcone_r0, hcone_apply⟩ := hcone_Z ε_y hεy_pos (min_le_left _ _)
  let δ_loc : ℝ := min δ_cone ρ_exp
  have hδloc_pos : 0 < δ_loc := lt_min hδcone_pos hρexp_pos
  have hδloc_r0 : δ_loc < B.r₀ := lt_of_le_of_lt (min_le_left _ _) hδcone_r0
  let ρ_u : ℝ := min (1 / (2 * (d : ℝ) + 2)) (ρ_exp / (2 * MEt + 1))
  have hρu_pos : 0 < ρ_u := lt_min (div_pos one_pos (by positivity)) (div_pos hρexp_pos (by positivity))
  refine ⟨ρ_u, δ_loc, hρu_pos, hδloc_pos, hδloc_r0, ?_⟩
  -- Define `Trapped_q ⊆ closedBall 0 ρ_exp` (with `q = vecCons r s`), scaled chart `Ψ_fin : Fin d → ℝ → Fin d → ℝ`!
  let S_loc_x : Set (Fin d → ℝ) := { x₀ : Fin d → ℝ |
    x₀ ≠ 0 ∧
    let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
    let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
    ‖u₀ - u_star‖ < ρ_u ∧
    ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_loc ^ 2 ∧
        let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
        let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
        |ω_t ⟨0, by omega⟩| ≤ δ_loc ∧ |quadForm p ω_t| ≤ δ_loc) }
  let Trapped_q : Set (Fin d → ℝ) := { q : Fin d → ℝ |
    0 < q ⟨0, by omega⟩ ∧ q ⟨0, by omega⟩ < δ_loc ∧ ‖QuadricCubicFlow.vecTail q‖ ≤ ρ_exp ∧
    ∃ x : ℝ → Fin d → ℝ, x 0 = blowDownGen R.Binv u_star TF 1 q ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_loc ^ 2 ∧
        let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
        let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
        |ω_t ⟨0, by omega⟩| ≤ δ_loc ∧ |quadForm p ω_t| ≤ δ_loc) }
  -- Step A: `S_loc_x ⊆ blowDownGen R.Binv u_star TF 1 '' Trapped_q`!
  have hS_sub_img : S_loc_x ⊆ blowDownGen R.Binv u_star TF 1 '' Trapped_q := by
    rintro x₀ ⟨hx₀_ne, hu₀_near, x, hx0, hx_d, hx_stay⟩
    let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
    let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by rw [R.dot_B]; exact B.hM.1.2 x₀ hx₀_ne)
    have hu₀_u : dotProduct u₀ u₀ = 1 := by
      dsimp only [u₀]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hsq : r₀ ^ 2 = dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀) := Real.sq_sqrt (le_of_lt (by rw [R.dot_B]; exact B.hM.1.2 x₀ hx₀_ne))
      have h1 : r₀⁻¹ * (r₀⁻¹ * (r₀ * r₀)) = (r₀⁻¹ * r₀) * (r₀⁻¹ * r₀) := by ring
      rw [← hsq, sq, h1, inv_mul_cancel₀ hne, one_mul]
    have hdot_pos : 1 / 2 < dotProduct u₀ u_star := by
      have hsub : 2 - 2 * dotProduct u₀ u_star = dotProduct (u₀ - u_star) (u₀ - u_star) := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu₀_u, hu_unit, dotProduct_comm u_star u₀]; ring
      have hle : dotProduct (u₀ - u_star) (u₀ - u_star) ≤ (d : ℝ) * ‖u₀ - u_star‖ ^ 2 := by
        simpa [dotProduct, sq, d] using sum_sq_le_card_mul_norm_sq (u₀ - u_star)
      have hlt1 : ‖u₀ - u_star‖ < 1 / (2 * (d : ℝ) + 2) := lt_of_lt_of_le hu₀_near (min_le_left _ _)
      have hsq_lt : (d : ℝ) * ‖u₀ - u_star‖ ^ 2 < 1 := by
        have h1 : ‖u₀ - u_star‖ ^ 2 ≤ (1 / (2 * (d : ℝ) + 2)) ^ 2 := by
          nlinarith only [hlt1, norm_nonneg (u₀ - u_star)]
        have h2 : (d : ℝ) * (1 / (2 * (d : ℝ) + 2)) ^ 2 < 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith only [hd_nn]
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
        linarith only [h2, h3]
      linarith only [hsub, hle, hsq_lt]
    let s₀ : Fin (d - 1) → ℝ := (1 / dotProduct u₀ u_star) • (TF.Eᵀ *ᵥ u₀)
    have hs₀_le : ‖s₀‖ ≤ ρ_exp := by
      dsimp only [s₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith only [hdot_pos]))]
      have hEt : TF.Eᵀ *ᵥ u₀ = TF.Eᵀ *ᵥ (u₀ - u_star) := by rw [mulVec_sub, TF.hEtu, sub_zero]
      rw [hEt]
      have h1 : ‖TF.Eᵀ *ᵥ (u₀ - u_star)‖ ≤ MEt * ‖u₀ - u_star‖ := mulVec_norm_le TF.Eᵀ (u₀ - u_star)
      have h2 : 1 / dotProduct u₀ u_star ≤ 2 := by rw [div_le_iff₀ (by linarith only [hdot_pos])]; linarith only [hdot_pos]
      have h3 : ‖u₀ - u_star‖ ≤ ρ_exp / (2 * MEt + 1) := le_of_lt (lt_of_lt_of_le hu₀_near (min_le_right _ _))
      have h4 : 2 * MEt * (ρ_exp / (2 * MEt + 1)) ≤ ρ_exp := by
        have hrat : 2 * MEt / (2 * MEt + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hrew : 2 * MEt * (ρ_exp / (2 * MEt + 1)) = (2 * MEt / (2 * MEt + 1)) * ρ_exp := by ring
        rw [hrew]; simpa [one_mul] using mul_le_mul_of_nonneg_right hrat (le_of_lt hρexp_pos)
      have h5 := mul_le_mul h2 (le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ MEt))) (norm_nonneg _) zero_le_two
      linarith only [h5, h4, show 2 * (MEt * (ρ_exp / (2 * MEt + 1))) = 2 * MEt * (ρ_exp / (2 * MEt + 1)) by ring]
    have hr₀_lt : r₀ < δ_loc := by
      have h0 := (hx_stay 0 le_rfl).1; rw [hx0] at h0
      have hsq : dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀) < δ_loc ^ 2 := by rw [R.dot_B]; exact h0
      have := Real.sqrt_lt_sqrt (by rw [R.dot_B]; exact le_of_lt (B.hM.1.2 x₀ hx₀_ne)) hsq
      rwa [Real.sqrt_sq (le_of_lt hδloc_pos)] at this
    let q₀ : Fin d → ℝ := QuadricCubicFlow.vecCons r₀ s₀
    have hq0 : q₀ ⟨0, by omega⟩ = r₀ := by
      dsimp only [q₀, QuadricCubicFlow.vecCons]; simp only [↓reduceDIte]
    have hqt : QuadricCubicFlow.vecTail q₀ = s₀ := by
      ext i; dsimp only [q₀, QuadricCubicFlow.vecTail, QuadricCubicFlow.vecCons]
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (d - 1)) = i := by ext; dsimp; omega
      simp only [hne, ↓reduceDIte, hidx]
    have hbd_eq : blowDownGen R.Binv u_star TF 1 q₀ = x₀ := by
      unfold blowDownGen; rw [hq0, hqt, div_one, one_smul]
      rw [sphereChartGen_inv hu_unit TF hu₀_u (by linarith only [hdot_pos] : 0 < dotProduct u₀ u_star)]
      dsimp only [u₀]; rw [mulVec_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀_pos), one_smul, mulVec_mulVec, R.hBinv_B, one_mulVec]
    refine ⟨q₀, ⟨?_, ?_, ?_, x, hx0.trans hbd_eq.symm, hx_d, hx_stay⟩, hbd_eq⟩
    · rw [hq0]; exact hr₀_pos
    · rw [hq0]; exact hr₀_lt
    · rw [hqt]; exact hs₀_le
  -- Step B: Define `Ψ_fin : (Fin d → ℝ) → (Fin d → ℝ)` and prove `volume Trapped_q = 0`!
  let C_scale : ℝ := 4 * (M_r + 1)
  have hCscale_ge1 : 1 ≤ C_scale := by dsimp only [C_scale]; linarith
  let Ψ_fin : (Fin d → ℝ) → (Fin d → ℝ) := fun q j =>
    let s := QuadricCubicFlow.vecTail q
    let ω := R.Binv *ᵥ sphereChartGen u_star TF s
    if hj0 : j.val = 0 then etaPlus p G ω
    else if hj1 : j.val = 1 then C_scale * q ⟨0, by omega⟩
    else if hj2 : j.val = 2 then C_scale * etaMinus p G ω
    else C_scale * (P_proj *ᵥ s) ⟨j.val - 3, by omega⟩
  -- B1: Cone exclusion on `Ψ_fin '' Trapped_q`:
  have hΨ_img_null : volume (Ψ_fin '' Trapped_q) = 0 := by
    refine cone_excluded_fin_measure_zero (by omega : 2 ≤ d) ?_
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    obtain ⟨hr1_pos, hr1_lt, hs1_le, x₁, hx1_0, hx1_d, hx1_stay⟩ := hq₁
    obtain ⟨hr2_pos, hr2_lt, hs2_le, x₂, hx2_0, hx2_d, hx2_stay⟩ := hq₂
    let s₁ := QuadricCubicFlow.vecTail q₁; let s₂ := QuadricCubicFlow.vecTail q₂
    let u₁' := sphereChartGen u_star TF s₁; let u₂' := sphereChartGen u_star TF s₂
    let ω₁ := R.Binv *ᵥ u₁'; let ω₂ := R.Binv *ᵥ u₂'
    have hu1_u : dotProduct u₁' u₁' = 1 := sphereChartGen_unit hu_unit TF s₁
    have hu2_u : dotProduct u₂' u₂' = 1 := sphereChartGen_unit hu_unit TF s₂
    -- Recover `(r₁0, ω₁0) = (q₁ 0, ω₁)` and `(r₂0, ω₂0) = (q₂ 0, ω₂)` from `x_i 0 = blowDownGen ... q_i`!
    have hr1_eq : Real.sqrt (dotProduct (R.B *ᵥ x₁ 0) (R.B *ᵥ x₁ 0)) = q₁ ⟨0, by omega⟩ := by
      rw [hx1_0]; unfold blowDownGen; rw [div_one, one_smul, mulVec_smul, mulVec_mulVec, R.hB_Binv, one_mulVec,
        smul_dotProduct, dotProduct_smul, hu1_u, smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sqrt_sq (le_of_lt hr1_pos)]
    have hω1_eq : R.Binv *ᵥ ((Real.sqrt (dotProduct (R.B *ᵥ x₁ 0) (R.B *ᵥ x₁ 0)))⁻¹ • (R.B *ᵥ x₁ 0)) = ω₁ := by
      rw [hr1_eq, hx1_0]; unfold blowDownGen; rw [div_one, one_smul, mulVec_smul, mulVec_mulVec, R.hBinv_B, one_mulVec,
        smul_smul, inv_mul_cancel₀ (ne_of_gt hr1_pos), one_smul]
    have hr2_eq : Real.sqrt (dotProduct (R.B *ᵥ x₂ 0) (R.B *ᵥ x₂ 0)) = q₂ ⟨0, by omega⟩ := by
      rw [hx2_0]; unfold blowDownGen; rw [div_one, one_smul, mulVec_smul, mulVec_mulVec, R.hB_Binv, one_mulVec,
        smul_dotProduct, dotProduct_smul, hu2_u, smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sqrt_sq (le_of_lt hr2_pos)]
    have hω2_eq : R.Binv *ᵥ ((Real.sqrt (dotProduct (R.B *ᵥ x₂ 0) (R.B *ᵥ x₂ 0)))⁻¹ • (R.B *ᵥ x₂ 0)) = ω₂ := by
      rw [hr2_eq, hx2_0]; unfold blowDownGen; rw [div_one, one_smul, mulVec_smul, mulVec_mulVec, R.hBinv_B, one_mulVec,
        smul_smul, inv_mul_cancel₀ (ne_of_gt hr2_pos), one_smul]
    have hx1_ne : x₁ 0 ≠ 0 := fun h0 => by
      have h1 := hr1_eq; rw [h0, mulVec_zero, dotProduct_zero, Real.sqrt_zero] at h1; linarith
    have hx2_ne : x₂ 0 ≠ 0 := fun h0 => by
      have h1 := hr2_eq; rw [h0, mulVec_zero, dotProduct_zero, Real.sqrt_zero] at h1; linarith
    have hcone_0 := hcone_apply x₁ x₂ hx1_d hx2_d hx1_ne hx2_ne
      (fun t ht => ⟨lt_of_lt_of_le (hx1_stay t ht).1 (sq_le_sq' (by linarith) (min_le_left _ _)),
        le_trans (hx1_stay t ht).2.1 (min_le_left _ _), le_trans (hx1_stay t ht).2.2 (min_le_left _ _)⟩)
      (fun t ht => ⟨lt_of_lt_of_le (hx2_stay t ht).1 (sq_le_sq' (by linarith) (min_le_left _ _)),
        le_trans (hx2_stay t ht).2.1 (min_le_left _ _), le_trans (hx2_stay t ht).2.2 (min_le_left _ _)⟩)
    dsimp only at hcone_0
    rw [hω1_eq, hω2_eq, hr1_eq, hr2_eq] at hcone_0
    -- Bound `∑ (ω₁ j - ω₂ j)²` by `C_ωs² (|Δη_+| + |Δη_-| + ‖z₁ - z₂‖)²`!
    let z₁ := P_proj *ᵥ s₁; let z₂ := P_proj *ᵥ s₂
    have hω_diff : ‖ω₁ - ω₂‖ ≤ MBi * L_u * ‖s₁ - s₂‖ := by
      dsimp only [ω₁, ω₂]; rw [← mulVec_sub]
      calc ‖R.Binv *ᵥ (u₁' - u₂')‖ ≤ MBi * ‖u₁' - u₂'‖ := mulVec_norm_le R.Binv _
        _ ≤ MBi * (L_u * ‖s₁ - s₂‖) := mul_le_mul_of_nonneg_left (sphereChartGen_lipschitz hu_unit TF s₁ s₂) (by positivity)
        _ = _ := by ring
    have hω_l2 : ∑ j : Fin d, (ω₁ j - ω₂ j) ^ 2 ≤
        C_ωs ^ 2 * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) ^ 2 := by
      have h1 : ∑ j : Fin d, (ω₁ j - ω₂ j) ^ 2 ≤ (d : ℝ) * ‖ω₁ - ω₂‖ ^ 2 := by
        simpa [Pi.sub_apply, d] using sum_sq_le_card_mul_norm_sq (ω₁ - ω₂)
      have h2 : ‖ω₁ - ω₂‖ ≤ MBi * L_u * (2 * K₁) *
          (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) := by
        have h0 := mul_le_mul_of_nonneg_left (hs_exp s₁ s₂ hs1_le hs2_le) (by positivity : 0 ≤ MBi * L_u)
        linarith only [hω_diff, h0]
      have h3 : (d : ℝ) * ‖ω₁ - ω₂‖ ^ 2 ≤ (d : ℝ) * (MBi * L_u * (2 * K₁) *
          (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (Nat.cast_nonneg d)
      have hsq_d : C_ωs ^ 2 = (d : ℝ) * (MBi * L_u * (2 * K₁)) ^ 2 := by
        dsimp only [C_ωs]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      have hrew : (d : ℝ) * (MBi * L_u * (2 * K₁) *
          (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖)) ^ 2 =
          C_ωs ^ 2 * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) ^ 2 := by
        rw [mul_pow, ← mul_assoc, hsq_d]
      linarith only [h1, h3, hrew]
    have h3sq : (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) ^ 2 ≤
        3 * ((etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 + (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 + ‖z₁ - z₂‖ ^ 2) := by
      have ha : |etaPlus p G ω₁ - etaPlus p G ω₂| ^ 2 = (etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 := sq_abs _
      have hb : |etaMinus p G ω₁ - etaMinus p G ω₂| ^ 2 = (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 := sq_abs _
      nlinarith only [ha, hb, sq_nonneg (|etaPlus p G ω₁ - etaPlus p G ω₂| - |etaMinus p G ω₁ - etaMinus p G ω₂|),
        sq_nonneg (|etaPlus p G ω₁ - etaPlus p G ω₂| - ‖z₁ - z₂‖),
        sq_nonneg (|etaMinus p G ω₁ - etaMinus p G ω₂| - ‖z₁ - z₂‖)]
    have hεC_le : 3 * (ε_y * C_ωs) ^ 2 ≤ 1 / 2 := by
      have h1 : ε_y * C_ωs ≤ 1 / 4 := by
        have h2 : ε_y ≤ 1 / (4 * C_ωs + 1) := min_le_right _ _
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hCωs_pos)
        have h4 : 1 / (4 * C_ωs + 1) * C_ωs ≤ 1 / 4 := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith only [h3, h4]
      nlinarith only [h1, mul_nonneg (le_of_lt hεy_pos) (le_of_lt hCωs_pos)]
    -- Compare against `T := ‖tail (Ψ_fin q₁) - tail (Ψ_fin q₂)‖`!
    let tailDiff : Fin (d - 1) → ℝ := (fun i : Fin (d - 1) => Ψ_fin q₁ ⟨1 + i.val, by omega⟩) -
      (fun i : Fin (d - 1) => Ψ_fin q₂ ⟨1 + i.val, by omega⟩)
    let T_norm := ‖tailDiff‖
    have hCscale_pos : 0 < C_scale := by linarith only [hCscale_ge1]
    have hT_r : C_scale * |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| ≤ T_norm := by
      have h := norm_le_pi_norm tailDiff ⟨0, by omega⟩
      have hlhs : ‖tailDiff ⟨0, by omega⟩‖ = C_scale * |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| := by
        dsimp only [tailDiff, Ψ_fin, Pi.sub_apply]
        simp only [Nat.add_zero, one_ne_zero, ↓reduceDIte, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
      rwa [hlhs] at h
    have hT_m : C_scale * |etaMinus p G ω₁ - etaMinus p G ω₂| ≤ T_norm := by
      have h := norm_le_pi_norm tailDiff ⟨1, by omega⟩
      have hlhs : ‖tailDiff ⟨1, by omega⟩‖ = C_scale * |etaMinus p G ω₁ - etaMinus p G ω₂| := by
        dsimp only [tailDiff, Ψ_fin, Pi.sub_apply]
        have h20 : (1 + 1 : ℕ) ≠ 0 := by omega
        have h21 : (1 + 1 : ℕ) ≠ 1 := by omega
        have h22 : (1 + 1 : ℕ) = 2 := by omega
        simp only [h20, h21, h22, ↓reduceDIte, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
        rfl
      rwa [hlhs] at h
    have hT_z : C_scale * ‖z₁ - z₂‖ ≤ T_norm := by
      have hle : ‖z₁ - z₂‖ ≤ T_norm / C_scale := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hCscale_pos))]
        intro k
        have hk := norm_le_pi_norm tailDiff ⟨2 + k.val, by omega⟩
        have hlhs : ‖tailDiff ⟨2 + k.val, by omega⟩‖ = C_scale * |(z₁ - z₂) k| := by
          dsimp only [tailDiff, Ψ_fin, Pi.sub_apply]
          have hne0 : 1 + (2 + k.val) ≠ 0 := by omega
          have hne1 : 1 + (2 + k.val) ≠ 1 := by omega
          have hne2 : 1 + (2 + k.val) ≠ 2 := by omega
          have hidx : (⟨1 + (2 + k.val) - 3, by omega⟩ : Fin (d - 3)) = k := by ext; dsimp; omega
          simp only [hne0, hne1, hne2, ↓reduceDIte, hidx, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
          rfl
        rw [hlhs] at hk
        rw [Real.norm_eq_abs, le_div_iff₀ hCscale_pos, mul_comm]; exact hk
      have h0 := mul_le_mul_of_nonneg_left hle (le_of_lt hCscale_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hCscale_pos)] at h0
    -- Final algebra: `(1/2) (Δη_+)² ≤ (3/2) (Δη_-)² + M_r² (Δr)² + (1/2) ‖z₁ - z₂‖² ≤ (1/2) T_norm²`!
    have hsq_half : (1 / 2) * (etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 ≤
        (3 / 2) * (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 + M_r ^ 2 * (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) ^ 2 +
        (1 / 2) * ‖z₁ - z₂‖ ^ 2 := by
      have hterm_ε : ε_y ^ 2 * (∑ j : Fin d, (ω₁ j - ω₂ j) ^ 2) ≤
          (1 / 2) * ((etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 + (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 + ‖z₁ - z₂‖ ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hω_l2 (sq_nonneg ε_y)
        have h2 : ε_y ^ 2 * (C_ωs ^ 2 * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) ^ 2) =
            (ε_y * C_ωs) ^ 2 * (|etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖) ^ 2 := by ring
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h3sq (sq_nonneg (ε_y * C_ωs))
        have h4 := mul_le_mul_of_nonneg_right hεC_le
          (show 0 ≤ (etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 + (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 + ‖z₁ - z₂‖ ^ 2 by positivity)
        linarith only [h1, h3, h4]
      linarith only [hcone_0, hterm_ε]
    have hsq_T : (3 / 2) * (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 + M_r ^ 2 * (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) ^ 2 +
        (1 / 2) * ‖z₁ - z₂‖ ^ 2 ≤ (1 / 2) * T_norm ^ 2 := by
      have hr_sq : C_scale ^ 2 * (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) ^ 2 ≤ T_norm ^ 2 := by
        have h := mul_le_mul hT_r hT_r (by positivity) (norm_nonneg _)
        rw [← sq, ← sq, mul_pow, sq_abs] at h; exact h
      have hm_sq : C_scale ^ 2 * (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 ≤ T_norm ^ 2 := by
        have h := mul_le_mul hT_m hT_m (by positivity) (norm_nonneg _)
        rw [← sq, ← sq, mul_pow, sq_abs] at h; exact h
      have hz_sq : C_scale ^ 2 * ‖z₁ - z₂‖ ^ 2 ≤ T_norm ^ 2 := by
        have h := mul_le_mul hT_z hT_z (by positivity) (norm_nonneg _)
        rw [← sq, ← sq, mul_pow] at h; exact h
      have hCs2 : 16 * M_r ^ 2 + 16 ≤ C_scale ^ 2 := by dsimp only [C_scale]; nlinarith only [hMr_ge1]
      have ha1 : 16 * M_r ^ 2 * (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) ^ 2 ≤ T_norm ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hCs2]) (sq_nonneg _)) hr_sq
      have ha2 : 16 * (etaMinus p G ω₁ - etaMinus p G ω₂) ^ 2 ≤ T_norm ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [hCs2, hMr_ge1]) (sq_nonneg _)) hm_sq
      have ha3 : 16 * ‖z₁ - z₂‖ ^ 2 ≤ T_norm ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [hCs2, hMr_ge1]) (sq_nonneg _)) hz_sq
      linarith only [ha1, ha2, ha3, sq_nonneg T_norm]
    have hfinal_sq : (etaPlus p G ω₁ - etaPlus p G ω₂) ^ 2 ≤ T_norm ^ 2 := by linarith only [hsq_half, hsq_T]
    simp only [Ψ_fin, ↓reduceDIte]
    change |etaPlus p G ω₁ - etaPlus p G ω₂| ≤ T_norm
    have hTnn : 0 ≤ T_norm := norm_nonneg tailDiff
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hTnn]
    exact Real.sqrt_le_sqrt hfinal_sq
  -- B2: Expansiveness of `Ψ_fin` on `Trapped_q` → `volume Trapped_q = 0`!
  have hTrapped_null : volume Trapped_q = 0 := by
    let K_exp : ℝ := 6 * K₁ + 1
    refine KuramotoODE.addHaar_zero_of_expansive_map_to_null volume
      (K := Real.toNNReal K_exp) (h := Ψ_fin) (S := Trapped_q) ?_ hΨ_img_null
    intro q₁ hq₁ q₂ hq₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    let s₁ := QuadricCubicFlow.vecTail q₁; let s₂ := QuadricCubicFlow.vecTail q₂
    let ω₁ := R.Binv *ᵥ sphereChartGen u_star TF s₁; let ω₂ := R.Binv *ᵥ sphereChartGen u_star TF s₂
    let z₁ := P_proj *ᵥ s₁; let z₂ := P_proj *ᵥ s₂
    let ψDiff := Ψ_fin q₁ - Ψ_fin q₂
    have hCscale_pos : 0 < C_scale := by linarith only [hCscale_ge1]
    have hP_le : |etaPlus p G ω₁ - etaPlus p G ω₂| ≤ ‖ψDiff‖ := by
      have h := norm_le_pi_norm ψDiff ⟨0, by omega⟩
      have hlhs : ‖ψDiff ⟨0, by omega⟩‖ = |etaPlus p G ω₁ - etaPlus p G ω₂| := by
        dsimp only [ψDiff, Ψ_fin, Pi.sub_apply]; simp only [↓reduceDIte, Real.norm_eq_abs]; rfl
      rwa [hlhs] at h
    have hr_le : |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| ≤ ‖ψDiff‖ := by
      have h := norm_le_pi_norm ψDiff ⟨1, by omega⟩
      have hlhs : ‖ψDiff ⟨1, by omega⟩‖ = C_scale * |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| := by
        dsimp only [ψDiff, Ψ_fin, Pi.sub_apply]
        have hne0 : (1 : ℕ) ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
      rw [hlhs] at h
      have h1 : |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| ≤ C_scale * |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hCscale_ge1 (abs_nonneg (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩))
      linarith only [h1, h]
    have hM_le : |etaMinus p G ω₁ - etaMinus p G ω₂| ≤ ‖ψDiff‖ := by
      have h := norm_le_pi_norm ψDiff ⟨2, by omega⟩
      have hlhs : ‖ψDiff ⟨2, by omega⟩‖ = C_scale * |etaMinus p G ω₁ - etaMinus p G ω₂| := by
        dsimp only [ψDiff, Ψ_fin, Pi.sub_apply]
        have hne0 : (2 : ℕ) ≠ 0 := by omega
        have hne1 : (2 : ℕ) ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceDIte, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
        rfl
      rw [hlhs] at h
      have h1 : |etaMinus p G ω₁ - etaMinus p G ω₂| ≤ C_scale * |etaMinus p G ω₁ - etaMinus p G ω₂| := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hCscale_ge1 (abs_nonneg (etaMinus p G ω₁ - etaMinus p G ω₂))
      linarith only [h1, h]
    have hz_le : ‖z₁ - z₂‖ ≤ ‖ψDiff‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k
      have hk := norm_le_pi_norm ψDiff ⟨3 + k.val, by omega⟩
      have hlhs : ‖ψDiff ⟨3 + k.val, by omega⟩‖ = C_scale * |(z₁ - z₂) k| := by
        dsimp only [ψDiff, Ψ_fin, Pi.sub_apply]
        have hne0 : 3 + k.val ≠ 0 := by omega
        have hne1 : 3 + k.val ≠ 1 := by omega
        have hne2 : 3 + k.val ≠ 2 := by omega
        have hidx : (⟨3 + k.val - 3, by omega⟩ : Fin (d - 3)) = k := by ext; dsimp; omega
        simp only [hne0, hne1, hne2, ↓reduceDIte, hidx, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hCscale_pos]
        rfl
      rw [hlhs] at hk
      have h1 : |(z₁ - z₂) k| ≤ C_scale * |(z₁ - z₂) k| := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hCscale_ge1 (abs_nonneg ((z₁ - z₂) k))
      rw [Real.norm_eq_abs]; exact le_trans h1 hk
    have hs_le : ‖s₁ - s₂‖ ≤ 6 * K₁ * ‖ψDiff‖ := by
      have hexp := hs_exp s₁ s₂ hq₁.2.2.1 hq₂.2.2.1
      have hsum : |etaPlus p G ω₁ - etaPlus p G ω₂| + |etaMinus p G ω₁ - etaMinus p G ω₂| + ‖z₁ - z₂‖ ≤ 3 * ‖ψDiff‖ := by
        linarith only [hP_le, hM_le, hz_le]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * K₁)
      linarith only [hexp, hmul]
    change ‖q₁ - q₂‖ ≤ K_exp * ‖ψDiff‖
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := by ext; exact hj
      rw [hjeq]
      have hK_ge1 : 1 ≤ K_exp := by dsimp only [K_exp]; linarith [show 0 ≤ K₁ by positivity]
      have h1 : ‖ψDiff‖ ≤ K_exp * ‖ψDiff‖ := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hK_ge1 (norm_nonneg ψDiff)
      linarith only [hr_le, h1]
    · have h1 : |q₁ j - q₂ j| ≤ ‖s₁ - s₂‖ := by
        have h := norm_le_pi_norm (s₁ - s₂) ⟨j.val - 1, by omega⟩
        have hidx : (⟨1 + (j.val - 1), by omega⟩ : Fin d) = j := by ext; dsimp; omega
        simpa [s₁, s₂, QuadricCubicFlow.vecTail, hidx, Pi.sub_apply, Real.norm_eq_abs] using h
      have hK_le : 6 * K₁ ≤ K_exp := by dsimp only [K_exp]; linarith
      have h2 := mul_le_mul_of_nonneg_right hK_le (norm_nonneg ψDiff)
      linarith only [h1, hs_le, h2]
  -- Step C: Clamped globally Lipschitz `blowDownGen` maps `Trapped_q` to a null set covering `S_loc_x`!
  let clampR : ℝ → ℝ := fun t => max (-δ_loc) (min δ_loc t)
  let bdGlob : (Fin d → ℝ) → (Fin d → ℝ) := fun q =>
    clampR (q ⟨0, by omega⟩) • (R.Binv *ᵥ sphereChartGen u_star TF (QuadricCubicFlow.vecTail q))
  have hbd_lip : LipschitzWith (Real.toNNReal (MBi * (1 + δ_loc * L_u) + 1)) bdGlob := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    let c1 := clampR (q₁ ⟨0, by omega⟩); let c2 := clampR (q₂ ⟨0, by omega⟩)
    let u1 := sphereChartGen u_star TF (QuadricCubicFlow.vecTail q₁); let u2 := sphereChartGen u_star TF (QuadricCubicFlow.vecTail q₂)
    have hc1_le : |c1| ≤ δ_loc := by
      dsimp only [c1, clampR]; rw [abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hdc_le : |c1 - c2| ≤ ‖q₁ - q₂‖ := by
      have hcl : |c1 - c2| ≤ |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| := by
        dsimp only [c1, c2, clampR]
        have hmin : |min δ_loc (q₁ ⟨0, by omega⟩) - min δ_loc (q₂ ⟨0, by omega⟩)| ≤ |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| := by
          rcases le_total δ_loc (q₁ ⟨0, by omega⟩) with h1 | h1 <;> rcases le_total δ_loc (q₂ ⟨0, by omega⟩) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right h1, min_eq_right h2]
        have hmax : |max (-δ_loc) (min δ_loc (q₁ ⟨0, by omega⟩)) - max (-δ_loc) (min δ_loc (q₂ ⟨0, by omega⟩))| ≤
            |min δ_loc (q₁ ⟨0, by omega⟩) - min δ_loc (q₂ ⟨0, by omega⟩)| := by
          rcases le_total (-δ_loc) (min δ_loc (q₁ ⟨0, by omega⟩)) with h1 | h1 <;> rcases le_total (-δ_loc) (min δ_loc (q₂ ⟨0, by omega⟩)) with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2]
          · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
        exact le_trans hmax hmin
      exact le_trans hcl (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _)
    have hdt_le : ‖QuadricCubicFlow.vecTail q₁ - QuadricCubicFlow.vecTail q₂‖ ≤ ‖q₁ - q₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
      simpa [QuadricCubicFlow.vecTail, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) ⟨1 + i.val, by omega⟩
    have hrew : bdGlob q₁ - bdGlob q₂ = (c1 - c2) • (R.Binv *ᵥ u2) + c1 • (R.Binv *ᵥ (u1 - u2)) := by
      dsimp only [bdGlob, c1, c2, u1, u2]; rw [mulVec_sub]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]
    have h1 : ‖(c1 - c2) • (R.Binv *ᵥ u2)‖ ≤ MBi * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hu2n : ‖R.Binv *ᵥ u2‖ ≤ MBi :=
        le_trans (mulVec_norm_le R.Binv u2)
          (by simpa [mul_one] using mul_le_mul_of_nonneg_left (unit_norm_le_one_gen (sphereChartGen_unit hu_unit TF (QuadricCubicFlow.vecTail q₂))) (by positivity : 0 ≤ MBi))
      have h0 := mul_le_mul hdc_le hu2n (norm_nonneg _) (norm_nonneg _); linarith only [h0]
    have h2 : ‖c1 • (R.Binv *ᵥ (u1 - u2))‖ ≤ δ_loc * (MBi * L_u) * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hud : ‖R.Binv *ᵥ (u1 - u2)‖ ≤ MBi * (L_u * ‖q₁ - q₂‖) :=
        le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left
          (le_trans (sphereChartGen_lipschitz hu_unit TF _ _) (mul_le_mul_of_nonneg_left hdt_le (by positivity))) (by positivity))
      have h0 := mul_le_mul hc1_le hud (norm_nonneg _) (le_of_lt hδloc_pos); linarith only [h0]
    have htri := le_trans (norm_add_le _ _) (add_le_add h1 h2)
    have hnn := norm_nonneg (q₁ - q₂)
    linarith only [htri, hnn]
  have himg_eq : blowDownGen R.Binv u_star TF 1 '' Trapped_q = bdGlob '' Trapped_q := by
    ext x; constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩
    · have hcl : clampR (q ⟨0, by omega⟩) = q ⟨0, by omega⟩ := by
        dsimp only [clampR]; rw [min_eq_right (le_of_lt hq.2.1), max_eq_right (by linarith [hq.1])]
      unfold bdGlob blowDownGen; rw [hcl, div_one, one_smul]
    · have hcl : clampR (q ⟨0, by omega⟩) = q ⟨0, by omega⟩ := by
        dsimp only [clampR]; rw [min_eq_right (le_of_lt hq.2.1), max_eq_right (by linarith [hq.1])]
      unfold bdGlob blowDownGen; rw [hcl, div_one, one_smul]
  exact measure_mono_null (hS_sub_img.trans (le_of_eq himg_eq))
    (KuramotoODE.lipschitzWith_volume_image_zero hbd_lip hTrapped_null)

/-- **Global `ZSet` Neighborhood Null Theorem**: There exists `δ_fin ∈ (0, B.r₀)` such that
the set of all initial conditions `x₀ ≠ 0` whose trajectory stays inside `r(t) < δ_fin`,
`|ω(t) 0| ≤ δ_fin`, `|Q(ω(t))| ≤ δ_fin` for all `t ≥ 0` has Lebesgue measure zero. -/
theorem ZSet_neighborhood_trapped_null {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) :
    let R := mkSPDRoot B.hM.1
    ∃ δ_fin : ℝ, 0 < δ_fin ∧ δ_fin < B.r₀ ∧
      volume { x₀ : Fin (1 + k₀ + k₂) → ℝ |
        x₀ ≠ 0 ∧
        ∃ x : ℝ → Fin (1 + k₀ + k₂) → ℝ, x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
          (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_fin ^ 2 ∧
            let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
            let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
            |ω_t ⟨0, by omega⟩| ≤ δ_fin ∧ |quadForm p ω_t| ≤ δ_fin) } = 0 := by
  intro R
  let d : ℕ := 1 + k₀ + k₂
  let E_M : Set (Fin d → ℝ) := { ω | dotProduct ω (M *ᵥ ω) = 1 }
  have hEM_comp : IsCompact E_M := ellipsoid_isCompact B.hM.1
  have hB_cont : Continuous (fun ω : Fin d → ℝ => R.B *ᵥ ω) := continuous_mulVec R.B
  -- For each `ω* ∈ ZSet p M`, extract `(ρ_u, δ_loc)` from `ZSet_local_ball_null`:
  have hloc : ∀ ω_star : ZSet p M, ∃ ρ_u δ_loc : ℝ, 0 < ρ_u ∧ 0 < δ_loc ∧ δ_loc < B.r₀ ∧
      volume { x₀ : Fin d → ℝ |
        x₀ ≠ 0 ∧
        let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
        let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
        ‖u₀ - R.B *ᵥ ω_star.1‖ < ρ_u ∧
        ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
          (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_loc ^ 2 ∧
            let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
            let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
            |ω_t ⟨0, by omega⟩| ≤ δ_loc ∧ |quadForm p ω_t| ≤ δ_loc) } = 0 :=
    fun ω_star => ZSet_local_ball_null B ω_star.2
  choose ρ_u δ_loc hρu_pos hδloc_pos hδloc_r0 hvol_loc using hloc
  let U_open : ZSet p M → Set (Fin d → ℝ) := fun ωs => { ω | ‖R.B *ᵥ ω - R.B *ᵥ ωs.1‖ < ρ_u ωs }
  have hU_open : ∀ ωs : ZSet p M, IsOpen (U_open ωs) := fun ωs =>
    isOpen_lt (continuous_norm.comp (hB_cont.sub continuous_const)) continuous_const
  have hZ_cov : ZSet p M ⊆ ⋃ ωs : ZSet p M, U_open ωs := fun ω hω =>
    Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, by
      show ‖R.B *ᵥ ω - R.B *ᵥ ω‖ < ρ_u ⟨ω, hω⟩
      rw [sub_self, norm_zero]
      exact hρu_pos ⟨ω, hω⟩⟩
  obtain ⟨t_fin, ht_cov⟩ := (ZSet_isCompact p B.hM.1).elim_finite_subcover U_open hU_open hZ_cov
  -- Compact complement `K_out := E_M \ ⋃ ωs ∈ t_fin, U_open ωs` is disjoint from `ZSet p M`!
  let V_cov : Set (Fin d → ℝ) := ⋃ ωs ∈ t_fin, U_open ωs
  have hV_open : IsOpen V_cov := isOpen_biUnion fun ωs _ => hU_open ωs
  let K_out : Set (Fin d → ℝ) := E_M \ V_cov
  have hKout_comp : IsCompact K_out := hEM_comp.diff hV_open
  let g_dist : (Fin d → ℝ) → ℝ := fun ω => max |ω ⟨0, by omega⟩| |quadForm p ω|
  have hg_cont : Continuous g_dist :=
    (continuous_abs.comp (continuous_apply _)).max (continuous_abs.comp (continuous_quadForm p))
  have hg_min : ∃ δ_out > 0, ∀ ω ∈ K_out, δ_out < g_dist ω := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun ω hω => by rw [hemp] at hω; exact hω.elim⟩
    · obtain ⟨ω₁, hω₁_mem, hω₁_min⟩ := hKout_comp.exists_isMinOn hne hg_cont.continuousOn
      have hg_pos : 0 < g_dist ω₁ := by
        have hnn : 0 ≤ g_dist ω₁ := le_trans (abs_nonneg _) (le_max_left _ _)
        refine lt_of_le_of_ne hnn fun heq => ?_
        have hs0 : ω₁ ⟨0, by omega⟩ = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_left _ _) (le_of_eq heq.symm)) (abs_nonneg _))
        have hq0 : quadForm p ω₁ = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_right _ _) (le_of_eq heq.symm)) (abs_nonneg _))
        exact hω₁_mem.2 (ht_cov ⟨hω₁_mem.1, hs0, hq0⟩)
      exact ⟨g_dist ω₁ / 2, half_pos hg_pos, fun ω hω => lt_of_lt_of_le (half_lt_self hg_pos) (hω₁_min hω)⟩
  obtain ⟨δ_out, hδout_pos, hKout_gt⟩ := hg_min
  -- Minimum of `δ_out`, `B.r₀ / 2`, and `{ δ_loc ωs | ωs ∈ t_fin }`:
  have hδ_fin_ex : ∃ δ_fin : ℝ, 0 < δ_fin ∧ δ_fin ≤ δ_out ∧ δ_fin < B.r₀ ∧
      ∀ ωs ∈ t_fin, δ_fin ≤ δ_loc ωs := by
    rcases t_fin.eq_empty_or_nonempty with hemp | hne
    · refine ⟨min δ_out (B.r₀ / 2), lt_min hδout_pos (half_pos B.hr₀), min_le_left _ _,
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self B.hr₀), fun ωs h => by rw [hemp] at h; exact absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨ω_min, hω_mem, hω_min⟩ := t_fin.exists_min_image δ_loc hne
      let δ_fin := min (min δ_out (B.r₀ / 2)) (δ_loc ω_min)
      refine ⟨δ_fin, lt_min (lt_min hδout_pos (half_pos B.hr₀)) (hδloc_pos ω_min),
        le_trans (min_le_left _ _) (min_le_left _ _),
        lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self B.hr₀),
        fun ωs h => le_trans (min_le_right _ _) (hω_min ωs h)⟩
  obtain ⟨δ_fin, hδfin_pos, hδfin_out, hδfin_r0, hδfin_loc⟩ := hδ_fin_ex
  refine ⟨δ_fin, hδfin_pos, hδfin_r0, ?_⟩
  -- Cover `S_Z(δ_fin)` by the finite union over `ωs ∈ t_fin` of the null local sets!
  have hsub : { x₀ : Fin d → ℝ |
      x₀ ≠ 0 ∧
      ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_fin ^ 2 ∧
          let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
          let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
          |ω_t ⟨0, by omega⟩| ≤ δ_fin ∧ |quadForm p ω_t| ≤ δ_fin) } ⊆
      ⋃ ωs ∈ t_fin, { x₀ : Fin d → ℝ |
        x₀ ≠ 0 ∧
        let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
        let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
        ‖u₀ - R.B *ᵥ ωs.1‖ < ρ_u ωs ∧
        ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
          (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < (δ_loc ωs) ^ 2 ∧
            let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
            let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
            |ω_t ⟨0, by omega⟩| ≤ δ_loc ωs ∧ |quadForm p ω_t| ≤ δ_loc ωs) } := by
    rintro x₀ ⟨hx₀_ne, x, hx0, hx_d, hx_stay⟩
    let r₀ := Real.sqrt (dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀))
    let u₀ := r₀⁻¹ • (R.B *ᵥ x₀)
    let ω₀ := R.Binv *ᵥ u₀
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by rw [R.dot_B]; exact B.hM.1.2 x₀ hx₀_ne)
    have hu₀_u : dotProduct u₀ u₀ = 1 := by
      dsimp only [u₀]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hsq : r₀ ^ 2 = dotProduct (R.B *ᵥ x₀) (R.B *ᵥ x₀) := Real.sq_sqrt (le_of_lt (by rw [R.dot_B]; exact B.hM.1.2 x₀ hx₀_ne))
      have h1 : r₀⁻¹ * (r₀⁻¹ * (r₀ * r₀)) = (r₀⁻¹ * r₀) * (r₀⁻¹ * r₀) := by ring
      rw [← hsq, sq, h1, inv_mul_cancel₀ hne, one_mul]
    have hω₀_EM : ω₀ ∈ E_M := by dsimp only [E_M, ω₀]; rw [mem_setOf_eq, R.dot_Binv_M]; exact hu₀_u
    have hstay0 := hx_stay 0 le_rfl; rw [hx0] at hstay0
    have hω₀_inV : ω₀ ∈ V_cov := by
      by_contra hnot
      have hgt := hKout_gt ω₀ ⟨hω₀_EM, hnot⟩
      have hle : g_dist ω₀ ≤ δ_out := le_trans (max_le hstay0.2.1 hstay0.2.2) hδfin_out
      linarith
    rcases Set.mem_iUnion₂.mp hω₀_inV with ⟨ωs, hωs_mem, hωs_near⟩
    have hBω₀ : R.B *ᵥ ω₀ = u₀ := by dsimp only [ω₀]; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]
    change ‖R.B *ᵥ ω₀ - R.B *ᵥ ωs.1‖ < ρ_u ωs at hωs_near
    rw [hBω₀] at hωs_near
    refine Set.mem_iUnion₂.mpr ⟨ωs, hωs_mem, hx₀_ne, hωs_near, x, hx0, hx_d, fun t ht => ?_⟩
    have hst := hx_stay t ht
    have hδle := hδfin_loc ωs hωs_mem
    exact ⟨lt_of_lt_of_le hst.1 (sq_le_sq' (by linarith) hδle),
      le_trans hst.2.1 hδle, le_trans hst.2.2 hδle⟩
  refine measure_mono_null hsub ?_
  exact measure_biUnion_null_iff t_fin.countable_toSet |>.mpr fun ωs _ => hvol_loc ωs

/-! ### Part 5: Master Quadric–Cubic Saddle Theorem (`quadric_cubic_saddle_null_basin`) -/

/-- **Quadric–Cubic Saddle Theorem (Unconditional, Pure Lean 4.36.0)**:
For ANY `k₀, k₂ ∈ {1, 2}` (`d = 1 + k₀ + k₂ ∈ {3, 4, 5}`), ANY `QuadricParams k₀ k₂`, ANY
component-block SPD mass matrix `M` (`IsCompBlockSPD p M`), and ANY local ODE vector field
`F` admitting a `QuadricCubicBlowUp p M F`, the set `S_loc` of initial points `x₀` in the
ellipsoid `B.r₀` whose forward trajectory `x(t)` remains in the ellipsoid and converges to `0`
has `d`-dimensional Lebesgue measure zero! -/
theorem quadric_cubic_saddle_null_basin {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) :
    volume { x₀ : Fin (1 + k₀ + k₂) → ℝ |
      ∃ x : ℝ → Fin (1 + k₀ + k₂) → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2) ∧
        Tendsto x atTop (nhds 0) } = 0 := by
  let d : ℕ := 1 + k₀ + k₂
  let R := mkSPDRoot B.hM.1
  -- 1. Finite set of isolated expanding critical directions `CritIso := Crit_+ ∪ {±pole}`:
  let CritIso : Set (Fin d → ℝ) :=
    { ω | IsEllipsoidCritQ p M ω ∧
      (0 < quadricCubicP p ω ∨ ω = poleVec M 1 ∨ ω = poleVec M (-1)) }
  have hCrit_fin : CritIso.Finite := by
    have hsub : CritIso ⊆ { ω | IsEllipsoidCritQ p M ω ∧ quadricCubicP p ω ≠ 0 } ∪
        {poleVec M 1, poleVec M (-1)} := by
      rintro ω ⟨hcrit, hpos | h1 | hm1⟩
      · left; exact ⟨hcrit, ne_of_gt hpos⟩
      · right; left; exact h1
      · right; right; exact hm1
    exact ((crit_nz_finite p B.hM).union (Set.toFinite _)).subset hsub
  -- For each `ω* ∈ CritIso`, `isolated_crit_blowDown_trapped_null` gives a null trapped image `N_iso ω*`!
  have hiso : ∀ ωs : CritIso, ∃ (TF : TangentFrame (R.B *ᵥ ωs.1)) (κ ρ : ℝ),
      0 < κ ∧ 0 < ρ ∧
      volume (blowDownGen R.Binv (R.B *ᵥ ωs.1) TF κ ''
        { q₀ ∈ ball (0 : Fin d → ℝ) (κ * ρ) |
          ∃ q : ℝ → Fin d → ℝ, q 0 = q₀ ∧
            (∀ τ ≥ 0, q τ ∈ ball (0 : Fin d → ℝ) (κ * ρ)) ∧
            (∀ τ ≥ 0, HasDerivAt q (chartFieldGen B (R.B *ᵥ ωs.1) TF κ (q τ)) τ) }) = 0 := by
    intro ωs
    have hcrit := ωs.2.1
    have hpole_P : ∀ sgn : ℝ, quadricCubicP p (poleVec M sgn) = 0 := fun sgn => by
      unfold quadricCubicP quadForm poleVec
      have hsum : ∑ i : Fin (k₀ + k₂), p.qCoeff i * (((sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) •
          Pi.single (M := fun _ => ℝ) (⟨0, by omega⟩ : Fin d) 1) ⟨1 + i.val, by omega⟩) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (⟨1 + i.val, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h => by have := congr_arg Fin.val h; simp at this
        simp [Pi.single_eq_of_ne hne]
      rw [hsum, mul_zero]
    have hexp : ∃ v : Fin d → ℝ, dotProduct v (M *ᵥ ωs.1) = 0 ∧
        0 < dotProduct v (((3 * quadricCubicP p ωs.1) • M - hessQuadricCubicP p ωs.1) *ᵥ v) := by
      rcases ωs.2.2 with hpos | h1 | hm1
      · exact crit_pos_expanding_tangent p B.hM.1 hcrit hpos
      · rw [h1, hpole_P 1, mul_zero, zero_smul, zero_sub]
        exact pole_expanding_tangent p B.hM.1 (Or.inl rfl)
      · rw [hm1, hpole_P (-1), mul_zero, zero_smul, zero_sub]
        exact pole_expanding_tangent p B.hM.1 (Or.inr rfl)
    obtain ⟨TF, κ, ρ, hκ, hρ, _, hvol⟩ := isolated_crit_blowDown_trapped_null B hcrit hexp
    exact ⟨TF, κ, ρ, hκ, hρ, hvol⟩
  choose TF_iso κ_iso ρ_iso hκ_pos hρ_pos hvol_iso using hiso
  -- 2. Global `ZSet` trapped null set `N_Z`:
  obtain ⟨δ_fin, hδfin_pos, hδfin_r0, hvol_Z⟩ := ZSet_neighborhood_trapped_null B
  let N_Z : Set (Fin d → ℝ) := { x₀ : Fin d → ℝ |
    x₀ ≠ 0 ∧
    ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < δ_fin ^ 2 ∧
        let r_t := Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
        let ω_t := R.Binv *ᵥ (r_t⁻¹ • (R.B *ᵥ x t))
        |ω_t ⟨0, by omega⟩| ≤ δ_fin ∧ |quadForm p ω_t| ≤ δ_fin) }
  -- 3. Combine into a single countable-union null target set `N_all`:
  let N_all : Set (Fin d → ℝ) :=
    ({0} : Set (Fin d → ℝ)) ∪ N_Z ∪
    ⋃ ωs : CritIso, blowDownGen R.Binv (R.B *ᵥ ωs.1) (TF_iso ωs) (κ_iso ωs) ''
      { q₀ ∈ ball (0 : Fin d → ℝ) (κ_iso ωs * ρ_iso ωs) |
        ∃ q : ℝ → Fin d → ℝ, q 0 = q₀ ∧
          (∀ τ ≥ 0, q τ ∈ ball (0 : Fin d → ℝ) (κ_iso ωs * ρ_iso ωs)) ∧
          (∀ τ ≥ 0, HasDerivAt q (chartFieldGen B (R.B *ᵥ ωs.1) (TF_iso ωs) (κ_iso ωs) (q τ)) τ) }
  have hN_all_null : volume N_all = 0 := by
    have h0_null : volume ({0} : Set (Fin d → ℝ)) = 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      exact Set.subsingleton_singleton.measure_zero volume
    haveI : Countable CritIso := hCrit_fin.countable.to_subtype
    have hiso_null : volume (⋃ ωs : CritIso, _) = 0 := measure_iUnion_null hvol_iso
    exact measure_union_null (measure_union_null h0_null hvol_Z) hiso_null
  -- 4. For each `m : ℕ`, let `S_m` be points whose forward trajectory hits `N_all` at time `m`:
  let S_m : ℕ → Set (Fin d → ℝ) := fun m => { x₀ : Fin d → ℝ |
    ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2) ∧
      x (m : ℝ) ∈ N_all }
  obtain ⟨L_F, hL_F⟩ := B.hF_lip
  have hSm_null : ∀ m : ℕ, volume (S_m m) = 0 := fun m => by
    classical
    let h_m : (Fin d → ℝ) → (Fin d → ℝ) := fun x₀ =>
      if h : x₀ ∈ S_m m then h.choose (m : ℝ) else 0
    have hh_img : h_m '' S_m m ⊆ N_all := by
      rintro _ ⟨x₀, hx₀, rfl⟩
      simp only [h_m, dif_pos hx₀]; exact hx₀.choose_spec.2.2.2
    have hK_nn : 0 ≤ Real.sqrt (d : ℝ) * Real.exp ((L_F : ℝ) * (d : ℝ) * (m : ℝ)) := by positivity
    refine KuramotoODE.addHaar_zero_of_expansive_map_to_null volume
      (K := Real.toNNReal (Real.sqrt (d : ℝ) * Real.exp ((L_F : ℝ) * (d : ℝ) * (m : ℝ))))
      (h := h_m) (S := S_m m) ?_ (measure_mono_null hh_img hN_all_null)
    intro x₁ hx₁ x₂ hx₂
    rw [Real.coe_toNNReal _ hK_nn]
    simp only [h_m, dif_pos hx₁, dif_pos hx₂]
    have hbg := blowUp_backward_gronwall B hL_F (Nat.cast_nonneg m) hx₁.choose_spec.2.1 hx₂.choose_spec.2.1
      hx₁.choose_spec.2.2.1 hx₂.choose_spec.2.2.1
    rwa [hx₁.choose_spec.1, hx₂.choose_spec.1] at hbg
  -- 5. By `blowUp_limit_dichotomy`, EVERY `x₀ ∈ S_loc` belongs to `⋃ m : ℕ, S_m m`!
  have hcov : { x₀ : Fin d → ℝ |
      ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) ∧
        (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2) ∧
        Tendsto x atTop (nhds 0) } ⊆ ⋃ m : ℕ, S_m m := by
    rintro x₀ ⟨x, hx0, hx_d, hx_in, hx_lim⟩
    by_cases h0 : x 0 = 0
    · refine Set.mem_iUnion.mpr ⟨0, x, hx0, hx_d, hx_in, ?_⟩
      left; left; simpa [h0]
    · rcases blowUp_limit_dichotomy B hx_d hx_in h0 hx_lim with
        ⟨ω_star, hcrit, hcase, hu_lim, hr_lim⟩ | hZ_lim
      · let ωs : CritIso := ⟨ω_star, hcrit, hcase⟩
        have hu_u : dotProduct (R.B *ᵥ ωs.1) (R.B *ᵥ ωs.1) = 1 := by rw [R.dot_B]; exact hcrit.1
        obtain ⟨m, _, hxm⟩ := slow_clock_chart_trajectory_gen B hx_d hx_in h0 hu_u (TF_iso ωs)
          (hκ_pos ωs) (hρ_pos ωs) hu_lim hr_lim
        refine Set.mem_iUnion.mpr ⟨m, x, hx0, hx_d, hx_in, ?_⟩
        right; exact Set.mem_iUnion.mpr ⟨ωs, hxm⟩
      · obtain ⟨T, _, hT⟩ := hZ_lim δ_fin hδfin_pos
        let m : ℕ := Nat.ceil (max T 0)
        have hmT : T ≤ (m : ℝ) := le_trans (le_max_left T 0) (Nat.le_ceil _)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        refine Set.mem_iUnion.mpr ⟨m, x, hx0, hx_d, hx_in, ?_⟩
        left; right
        have hxm_ne : x (m : ℝ) ≠ 0 := blowUp_nonzero_stays_nonzero B hx_d hx_in h0 (m : ℝ) hm_nn
        refine ⟨hxm_ne, fun t => x (t + (m : ℝ)), by simp, ?_, ?_⟩
        · intro t ht
          rw [hasDerivAt_pi]; intro i
          have h1 := (hasDerivAt_pi.mp (hx_d (t + (m : ℝ)) (by linarith)) i).comp t ((hasDerivAt_id t).add_const (m : ℝ))
          rw [mul_one] at h1
          exact h1
        · intro t ht
          have htm := hT (t + (m : ℝ)) (by linarith)
          have hsq : dotProduct (x (t + (m : ℝ))) (M *ᵥ x (t + (m : ℝ))) < δ_fin ^ 2 := by
            have h1 : dotProduct (x (t + (m : ℝ))) (M *ᵥ x (t + (m : ℝ))) =
                (Real.sqrt (dotProduct (R.B *ᵥ x (t + (m : ℝ))) (R.B *ᵥ x (t + (m : ℝ))))) ^ 2 := by
              rw [R.dot_B, Real.sq_sqrt (le_of_lt (B.hM.1.2 _ (blowUp_nonzero_stays_nonzero B hx_d hx_in h0 _ (by linarith))))]
            rw [h1]; exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (dotProduct (R.B *ᵥ x (t + (m : ℝ))) (R.B *ᵥ x (t + (m : ℝ))))]) htm.1
          exact ⟨hsq, le_of_lt htm.2.1, le_of_lt htm.2.2⟩
  exact measure_mono_null hcov (measure_iUnion_null hSm_null)

end KuramotoSync.QuadricCubicSaddle
