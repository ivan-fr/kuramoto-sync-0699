import KuramotoSync.QuadricCubicSpec
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Blow-Up Polar Dynamics, Limit Dichotomy, and Isolated-Direction Chart Exclusion

Generalizes the polar blow-up, slow clock `τ → ∞`, backward Grönwall pullback, Lyapunov limit
dichotomy, and isolated-direction orthographic chart cone exclusion from `Fin 3`
(`ProductCubicSaddle`) to arbitrary `d = 1 + k₀ + k₂ ∈ {3, 4, 5}` for the quadric-cubic
polynomial `P(s, y) = s * Q(y)`.
-/

open scoped BigOperators NNReal Topology
open MeasureTheory Metric Set Filter Matrix

namespace KuramotoSync.QuadricCubicFlow

open KuramotoSync.SquareComponents KuramotoSync.QuadricCubicSpec KuramotoSync.GlobalDynamics
open KuramotoSync.KuramotoODE KuramotoSync.StrictSaddleNull

/-! ### Part 1: Blow-Up Structure, Non-Vanishing, and Backward Grönwall -/

structure QuadricCubicBlowUp {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)) where
  hM : IsQuadricMassMat p M
  r₀ : ℝ
  hr₀ : 0 < r₀
  rem : ℝ → (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)
  M_rem : ℝ
  hM_rem : 0 ≤ M_rem
  L_rem : ℝ
  hL_rem : 0 ≤ L_rem
  hF_lip : ∃ L : ℝ≥0, LipschitzOnWith L F { x | dotProduct x (M *ᵥ x) < r₀ ^ 2 }
  hF_eq : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (M *ᵥ ω) = 1 →
    F (r • ω) = (r ^ 2) • (-(mkSPDRoot hM.1).S *ᵥ gradQuadricCubicP p ω + r • rem r ω)
  hrem_bound : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (M *ᵥ ω) = 1 → ‖rem r ω‖ ≤ M_rem
  hrem_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin (1 + k₀ + k₂) → ℝ},
    0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
    dotProduct ω₁ (M *ᵥ ω₁) = 1 → dotProduct ω₂ (M *ᵥ ω₂) = 1 →
    ‖rem r₁ ω₁ - rem r₂ ω₂‖ ≤ L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖)

lemma mulVec_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖A *ᵥ v‖ ≤ (∑ i : Fin m, ∑ j : Fin n, |A i j| + 1) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg v))]
  intro i
  simp only [mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin n, A i j * v j|
      ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin n, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin m, ∑ j : Fin n, |A i' j| + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (by
        have hle := Finset.single_le_sum (f := fun i' => ∑ j : Fin n, |A i' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith) (norm_nonneg v)

lemma continuous_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ => A *ᵥ v) :=
  continuous_pi fun i => by
    change Continuous (fun v : Fin n → ℝ => ∑ j : Fin n, A i j * v j)
    exact continuous_finset_sum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

lemma unit_norm_le_one_gen {d : ℕ} {v : Fin d → ℝ} (hv : dotProduct v v = 1) : ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro k
  have hsq : v k ^ 2 ≤ ∑ i : Fin d, v i ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hsum : ∑ i : Fin d, v i ^ 2 = 1 := by simpa [dotProduct, sq] using hv
  rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

lemma abs_dotProduct_le {d : ℕ} (a b : Fin d → ℝ) :
    |dotProduct a b| ≤ (d : ℝ) * ‖a‖ * ‖b‖ := by
  unfold dotProduct
  calc |∑ i : Fin d, a i * b i|
      ≤ ∑ i : Fin d, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |a i| * |b i| := by simp_rw [abs_mul]
    _ ≤ ∑ _i : Fin d, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * (‖a‖ * ‖b‖) := by simp
    _ = (d : ℝ) * ‖a‖ * ‖b‖ := by ring

lemma blowUp_F_zero {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) : F 0 = 0 := by
  have hω := poleVec_ell B.hM.1 (sgn := 1) (by norm_num)
  have h := B.hF_eq (r := 0) (ω := poleVec M 1) le_rfl B.hr₀ hω
  simpa using h

lemma blowUp_backward_gronwall {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (_B : QuadricCubicBlowUp p M F)
    {L : ℝ≥0} (hL : LipschitzOnWith L F { x | dotProduct x (M *ᵥ x) < _B.r₀ ^ 2 })
    {x₁ x₂ : ℝ → Fin (1 + k₀ + k₂) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd₁ : ∀ t ≥ 0, HasDerivAt x₁ (F (x₁ t)) t)
    (hd₂ : ∀ t ≥ 0, HasDerivAt x₂ (F (x₂ t)) t)
    (hin₁ : ∀ t ≥ 0, dotProduct (x₁ t) (M *ᵥ x₁ t) < _B.r₀ ^ 2)
    (hin₂ : ∀ t ≥ 0, dotProduct (x₂ t) (M *ᵥ x₂ t) < _B.r₀ ^ 2) :
    dist (x₁ 0) (x₂ 0) ≤
      Real.sqrt ((1 + k₀ + k₂ : ℕ) : ℝ) * Real.exp ((L : ℝ) * ((1 + k₀ + k₂ : ℕ) : ℝ) * T) * dist (x₁ T) (x₂ T) := by
  let d : ℕ := 1 + k₀ + k₂
  let c : ℝ := 2 * (L : ℝ) * (d : ℝ)
  let g : ℝ → ℝ := fun t => ∑ i : Fin d, (x₁ t i - x₂ t i) ^ 2
  have hg_d : ∀ t ≥ 0, HasDerivAt g (2 * ∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i)) t := fun t ht => by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin d => fun _ =>
      (((hasDerivAt_pi.mp (hd₁ t ht) i).sub (hasDerivAt_pi.mp (hd₂ t ht) i)).pow 2)
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Nat.reduceSub, pow_one, Pi.sub_apply]; ring
  let h : ℝ → ℝ := fun t => Real.exp (c * t) * g t
  have hh_mono : MonotoneOn h (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (((hasDerivAt_id t).const_mul c).exp.mul (hg_d t ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (((hasDerivAt_id t).const_mul c).exp.mul (hg_d t (le_of_lt ht.1))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    have ht_nn : 0 ≤ t := le_of_lt ht.1
    have hh_d : HasDerivAt h
        (Real.exp (c * t) * (c * 1) * g t +
          Real.exp (c * t) * (2 * ∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i))) t :=
      ((hasDerivAt_id t).const_mul c).exp.mul (hg_d t ht_nn)
    rw [hh_d.deriv]
    have hlip := hL.dist_le_mul (x₁ t) (hin₁ t ht_nn) (x₂ t) (hin₂ t ht_nn)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hsum_le : |∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i)| ≤ (L : ℝ) * (d : ℝ) * g t := by
      have h1 : |∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i)| ≤
          (d : ℝ) * ‖x₁ t - x₂ t‖ * ‖F (x₁ t) - F (x₂ t)‖ := by
        simpa [dotProduct, d, Pi.sub_apply] using abs_dotProduct_le (x₁ t - x₂ t) (F (x₁ t) - F (x₂ t))
      have h2 : ‖x₁ t - x₂ t‖ ^ 2 ≤ g t := by simpa [g, Pi.sub_apply] using norm_sq_le_sum_sq (x₁ t - x₂ t)
      have h3 : (d : ℝ) * ‖x₁ t - x₂ t‖ * ‖F (x₁ t) - F (x₂ t)‖ ≤ (L : ℝ) * (d : ℝ) * g t := by
        have hmul := mul_le_mul_of_nonneg_left hlip (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg (x₁ t - x₂ t)))
        have hsq : (d : ℝ) * ‖x₁ t - x₂ t‖ * ((L : ℝ) * ‖x₁ t - x₂ t‖) = (L : ℝ) * (d : ℝ) * ‖x₁ t - x₂ t‖ ^ 2 := by ring
        nlinarith [mul_nonneg (NNReal.coe_nonneg L) (Nat.cast_nonneg (α := ℝ) d)]
      linarith
    have hrew : Real.exp (c * t) * (c * 1) * g t +
        Real.exp (c * t) * (2 * ∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i)) =
        Real.exp (c * t) * (c * g t + 2 * ∑ i : Fin d, (x₁ t i - x₂ t i) * (F (x₁ t) i - F (x₂ t) i)) := by ring
    rw [hrew]
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    have hlow := (abs_le.mp hsum_le).1
    dsimp only [c]; linarith
  have h0T := hh_mono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [h, mul_zero, Real.exp_zero, one_mul] at h0T
  have hleft : ‖x₁ 0 - x₂ 0‖ ^ 2 ≤ g 0 := by simpa [g, Pi.sub_apply] using norm_sq_le_sum_sq (x₁ 0 - x₂ 0)
  have hright : g T ≤ (d : ℝ) * ‖x₁ T - x₂ T‖ ^ 2 := by simpa [g, d, Pi.sub_apply] using sum_sq_le_card_mul_norm_sq (x₁ T - x₂ T)
  have hsq : ‖x₁ 0 - x₂ 0‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * Real.exp ((L : ℝ) * (d : ℝ) * T) * ‖x₁ T - x₂ T‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * ((L : ℝ) * (d : ℝ) * T) = c * T := by dsimp [c]; push_cast; ring
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_left hright (le_of_lt (Real.exp_pos (c * T)))
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  have hnn : 0 ≤ Real.sqrt (d : ℝ) * Real.exp ((L : ℝ) * (d : ℝ) * T) * ‖x₁ T - x₂ T‖ := by positivity
  have habs := abs_le_of_sq_le_sq hsq hnn
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

lemma blowUp_nonzero_stays_nonzero {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F)
    {x : ℝ → Fin (1 + k₀ + k₂) → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0) : ∀ t ≥ 0, x t ≠ 0 := by
  intro t ht hxt
  obtain ⟨L, hL⟩ := B.hF_lip
  have h0_d : ∀ s ≥ 0, HasDerivAt (fun _ : ℝ => (0 : Fin (1 + k₀ + k₂) → ℝ)) (F 0) s := fun s _ => by
    rw [blowUp_F_zero B]; exact hasDerivAt_const s 0
  have h0_in : ∀ t ≥ 0, dotProduct ((fun _ : ℝ => (0 : Fin (1 + k₀ + k₂) → ℝ)) t)
      (M *ᵥ (fun _ : ℝ => (0 : Fin (1 + k₀ + k₂) → ℝ)) t) < B.r₀ ^ 2 := fun _ _ => by
    simp [mulVec_zero, dotProduct_zero]; have := B.hr₀; positivity
  have hgron := blowUp_backward_gronwall B hL ht hx_d h0_d hx_in h0_in
  rw [hxt, dist_self, mul_zero] at hgron
  exact hx0 (dist_le_zero.mp hgron)

/-! ### Part 2: Tangential Gradient Norm, Polar Blow-Up ODEs, and Diverging Slow Clock -/

/-- Squared tangential gradient of `P_u(u) = P(B⁻¹ u)` on `S^{d-1}`:
`‖∇_tan P_u(u)‖² = ‖B⁻¹ ∇P(ω)‖² - (3 P(ω))² ≥ 0`, vanishing iff `IsEllipsoidCritQ p M (B⁻¹ u)`. -/
noncomputable def tanGradSqGen {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    (u : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  let R := mkSPDRoot hM
  let ω := R.Binv *ᵥ u
  let v := R.Binv *ᵥ gradQuadricCubicP p ω
  dotProduct v v - (3 * quadricCubicP p ω) ^ 2

lemma tanGradSqGen_eq_sub_sq {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    {u : Fin (1 + k₀ + k₂) → ℝ} (hu : dotProduct u u = 1) :
    let R := mkSPDRoot hM
    let ω := R.Binv *ᵥ u
    let v := R.Binv *ᵥ gradQuadricCubicP p ω
    let w := v - (3 * quadricCubicP p ω) • u
    tanGradSqGen p hM u = dotProduct w w := by
  intro R ω v w
  have huv : dotProduct u v = 3 * quadricCubicP p ω := by
    dsimp only [v, ω]
    rw [symm_bilin_comm R.hBinv_symm, dotProduct_comm, quadricCubicP_euler]
  dsimp only [w, tanGradSqGen]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u, huv, hu]
  ring

lemma tanGradSqGen_nonneg {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    {u : Fin (1 + k₀ + k₂) → ℝ} (hu : dotProduct u u = 1) :
    0 ≤ tanGradSqGen p hM u := by
  rw [tanGradSqGen_eq_sub_sq p hM hu]
  simpa [dotProduct, sq] using Finset.sum_nonneg fun i : Fin (1 + k₀ + k₂) => fun _ => sq_nonneg _

lemma tanGradSqGen_eq_zero_iff {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    {u : Fin (1 + k₀ + k₂) → ℝ} (hu : dotProduct u u = 1) :
    tanGradSqGen p hM u = 0 ↔ IsEllipsoidCritQ p M ((mkSPDRoot hM).Binv *ᵥ u) := by
  let R := mkSPDRoot hM
  let ω := R.Binv *ᵥ u
  have hω_ell : dotProduct ω (M *ᵥ ω) = 1 := by dsimp only [ω]; rw [R.dot_Binv_M, hu]
  rw [tanGradSqGen_eq_sub_sq p hM hu]
  constructor
  · intro h0
    have hw0 : R.Binv *ᵥ gradQuadricCubicP p ω - (3 * quadricCubicP p ω) • u = 0 := by
      ext i
      have hsum : ∑ j, (R.Binv *ᵥ gradQuadricCubicP p ω - (3 * quadricCubicP p ω) • u) j ^ 2 = 0 := by
        simpa [dotProduct, sq] using h0
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i))
    have h1 : R.Binv *ᵥ gradQuadricCubicP p ω = (3 * quadricCubicP p ω) • u := sub_eq_zero.mp hw0
    have h2 := congr_arg (R.B *ᵥ ·) h1
    rw [mulVec_mulVec, R.hB_Binv, one_mulVec, mulVec_smul] at h2
    have hBu : R.B *ᵥ u = M *ᵥ ω := by
      have hMB : R.B * R.B * R.Binv = M * R.Binv := congr_arg (· * R.Binv) R.hB_sq
      rw [Matrix.mul_assoc, R.hB_Binv, Matrix.mul_one] at hMB
      dsimp only [ω]; rw [mulVec_mulVec, ← hMB]
    rw [hBu] at h2
    exact ⟨hω_ell, h2⟩
  · intro ⟨_, hgrad⟩
    have hw0 : R.Binv *ᵥ gradQuadricCubicP p ω - (3 * quadricCubicP p ω) • u = 0 := by
      rw [hgrad, mulVec_smul]
      have hBM : R.Binv *ᵥ (M *ᵥ ω) = u := by
        have hBiM : R.Binv * (R.B * R.B) = R.Binv * M := congr_arg (R.Binv * ·) R.hB_sq
        rw [← Matrix.mul_assoc, R.hBinv_B, Matrix.one_mul] at hBiM
        dsimp only [ω]; rw [mulVec_mulVec, ← hBiM, mulVec_mulVec, R.hB_Binv, one_mulVec]
      rw [hBM, sub_self]
    rw [hw0, zero_dotProduct]

lemma tanGradSqGen_continuous {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M) :
    Continuous (tanGradSqGen p hM) := by
  let R := mkSPDRoot hM
  have hmul : ∀ (A : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ),
      Continuous (fun v : Fin (1 + k₀ + k₂) → ℝ => A *ᵥ v) := fun A => continuous_mulVec A
  have hQ_cont : Continuous (quadForm p) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply _).pow 2)
  have hP_cont : Continuous (quadricCubicP p) := (continuous_apply _).mul hQ_cont
  have hgrad_cont : Continuous (gradQuadricCubicP p) := continuous_pi fun j => by
    unfold gradQuadricCubicP; by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]; exact hQ_cont
    · simp only [hj, ↓reduceDIte]
      exact ((continuous_const.mul (continuous_apply _)).mul continuous_const).mul (continuous_apply j)
  unfold tanGradSqGen
  have hv_cont : Continuous (fun u => R.Binv *ᵥ gradQuadricCubicP p (R.Binv *ᵥ u)) :=
    (hmul R.Binv).comp (hgrad_cont.comp (hmul R.Binv))
  have hdot_cont : Continuous (fun u => dotProduct (R.Binv *ᵥ gradQuadricCubicP p (R.Binv *ᵥ u))
      (R.Binv *ᵥ gradQuadricCubicP p (R.Binv *ᵥ u))) :=
    continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hv_cont).mul ((continuous_apply i).comp hv_cont)
  exact hdot_cont.sub ((continuous_const.mul (hP_cont.comp (hmul R.Binv))).pow 2)

private lemma polar_hasDerivAt_r_u_ω {d : ℕ}
    (B Binv : Matrix (Fin d) (Fin d) ℝ)
    {x : ℝ → Fin d → ℝ} {v g_t : Fin d → ℝ} {t : ℝ}
    (hx_d : HasDerivAt x v t)
    (hy_pos : 0 < dotProduct (B *ᵥ x t) (B *ᵥ x t))
    (hBv : B *ᵥ v = (Real.sqrt (dotProduct (B *ᵥ x t) (B *ᵥ x t))) ^ 2 • g_t) :
    let y := fun s => B *ᵥ x s
    let r := fun s => Real.sqrt (dotProduct (y s) (y s))
    let u := fun s => (r s)⁻¹ • y s
    let ω := fun s => Binv *ᵥ u s
    HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t ∧
    HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t ∧
    HasDerivAt ω (Binv *ᵥ (r t • (g_t - dotProduct (u t) g_t • u t))) t := by
  intro y r u ω
  have hrt_pos : 0 < r t := Real.sqrt_pos.mpr hy_pos
  have hrt_ne : r t ≠ 0 := ne_of_gt hrt_pos
  have hy_eq : y t = r t • u t := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrt_ne, one_smul]
  have hy_d : HasDerivAt y ((r t) ^ 2 • g_t) t := by
    rw [← hBv, hasDerivAt_pi]; intro i
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.mp hx_d j).const_mul (B i j))
  have hysq_d : HasDerivAt (fun s => dotProduct (y s) (y s)) (2 * (r t) ^ 3 * dotProduct (u t) g_t) t := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin d => fun _ =>
      (hasDerivAt_pi.mp hy_d i).mul (hasDerivAt_pi.mp hy_d i)
    refine h1.congr_deriv ?_
    simp only [hy_eq, Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hr_d : HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t := by
    refine (hysq_d.sqrt (ne_of_gt hy_pos)).congr_deriv ?_
    change 2 * (r t) ^ 3 * dotProduct (u t) g_t / (2 * r t) = (r t) ^ 2 * dotProduct (u t) g_t
    rw [div_eq_iff (mul_ne_zero two_ne_zero hrt_ne)]; ring
  have hu_d : HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t := by
    have hinv : HasDerivAt (fun s => (r s)⁻¹) (-((r t) ^ 2 * dotProduct (u t) g_t) / (r t) ^ 2) t :=
      hr_d.inv hrt_ne
    rw [hasDerivAt_pi]; intro i
    refine (hinv.mul (hasDerivAt_pi.mp hy_d i)).congr_deriv ?_
    simp only [Pi.smul_apply, Pi.sub_apply, hy_eq, smul_eq_mul]
    have h1 : -((r t) ^ 2 * dotProduct (u t) g_t) / (r t) ^ 2 = -dotProduct (u t) g_t := by
      rw [div_eq_iff (pow_ne_zero 2 hrt_ne)]; ring
    have h2 : (r t)⁻¹ * ((r t) ^ 2 * g_t i) = r t * g_t i := by
      rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hrt_ne, one_mul]
    rw [h1, h2]; ring
  have hω_d : HasDerivAt ω (Binv *ᵥ (r t • (g_t - dotProduct (u t) g_t • u t))) t := by
    rw [hasDerivAt_pi]; intro i
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j : Fin d => fun _ =>
      ((hasDerivAt_pi.mp hu_d j).const_mul (Binv i j))
  exact ⟨hr_d, hu_d, hω_d⟩

private lemma quadricCubicP_hasDerivAt_const {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {x : ℝ → Fin (1 + k₀ + k₂) → ℝ} {v : Fin (1 + k₀ + k₂) → ℝ} {t : ℝ}
    (hd : HasDerivAt x v t) :
    HasDerivAt (fun s => quadricCubicP p (x s)) (dotProduct (gradQuadricCubicP p (x t)) v) t :=
  quadricCubicP_hasDerivAt p (x' := fun _ => v) hd

private lemma blowUp_polar_pointwise {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) (R : SPDRoot M) (hR : R = mkSPDRoot B.hM.1)
    {x_t : Fin (1 + k₀ + k₂) → ℝ} (hx_ne : x_t ≠ 0) (hx_in : dotProduct x_t (M *ᵥ x_t) < B.r₀ ^ 2) :
    let y_t := R.B *ᵥ x_t
    let r_t := Real.sqrt (dotProduct y_t y_t)
    let u_t := r_t⁻¹ • y_t
    let ω_t := R.Binv *ᵥ u_t
    let g_t := -R.Binv *ᵥ gradQuadricCubicP p ω_t + r_t • (R.B *ᵥ B.rem r_t ω_t)
    0 < dotProduct y_t y_t ∧ 0 < r_t ∧ r_t < B.r₀ ∧ dotProduct u_t u_t = 1 ∧
    x_t = r_t • ω_t ∧ R.B *ᵥ F x_t = r_t ^ 2 • g_t ∧
    dotProduct u_t g_t = -3 * quadricCubicP p ω_t + r_t * dotProduct u_t (R.B *ᵥ B.rem r_t ω_t) := by
  intro y_t r_t u_t ω_t g_t
  have hysq_pos : 0 < dotProduct y_t y_t := by
    dsimp only [y_t]; rw [R.dot_B]; exact B.hM.1.2 x_t hx_ne
  have hrt_pos : 0 < r_t := Real.sqrt_pos.mpr hysq_pos
  have hrt_ne : r_t ≠ 0 := ne_of_gt hrt_pos
  have hrt_lt : r_t < B.r₀ := by
    have hsq : dotProduct y_t y_t < B.r₀ ^ 2 := by dsimp only [y_t]; rw [R.dot_B]; exact hx_in
    calc r_t = Real.sqrt (dotProduct y_t y_t) := rfl
      _ < Real.sqrt (B.r₀ ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hysq_pos) hsq
      _ = B.r₀ := Real.sqrt_sq (le_of_lt B.hr₀)
  have hu_unit : dotProduct u_t u_t = 1 := by
    dsimp only [u_t]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r_t ^ 2 = dotProduct y_t y_t := Real.sq_sqrt (le_of_lt hysq_pos)
    have h1 : r_t⁻¹ * (r_t⁻¹ * (r_t * r_t)) = (r_t⁻¹ * r_t) * (r_t⁻¹ * r_t) := by ring
    rw [← hsq, sq, h1, inv_mul_cancel₀ hrt_ne, one_mul]
  have hω_ell : dotProduct ω_t (M *ᵥ ω_t) = 1 := by dsimp only [ω_t]; rw [R.dot_Binv_M]; exact hu_unit
  have hx_eq : x_t = r_t • ω_t := by
    dsimp only [ω_t, u_t, y_t]
    rw [mulVec_smul, mulVec_mulVec, R.hBinv_B, one_mulVec, smul_smul, mul_inv_cancel₀ hrt_ne, one_smul]
  have hBF : R.B *ᵥ F x_t = r_t ^ 2 • g_t := by
    have hFeq := B.hF_eq (le_of_lt hrt_pos) hrt_lt hω_ell
    rw [← hR] at hFeq
    rw [hx_eq, hFeq, mulVec_smul, mulVec_add, mulVec_smul]
    have hBS : R.B *ᵥ (-R.S *ᵥ gradQuadricCubicP p ω_t) = -R.Binv *ᵥ gradQuadricCubicP p ω_t := by
      rw [neg_mulVec, mulVec_neg, R.S_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec, neg_mulVec]
    rw [hBS]
  have hug_eq : dotProduct u_t g_t = -3 * quadricCubicP p ω_t + r_t * dotProduct u_t (R.B *ᵥ B.rem r_t ω_t) := by
    dsimp only [g_t]
    rw [dotProduct_add, neg_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct u_t (R.Binv *ᵥ gradQuadricCubicP p ω_t) = 3 * quadricCubicP p ω_t := by
      rw [symm_bilin_comm R.hBinv_symm, dotProduct_comm]; exact quadricCubicP_euler p ω_t
    rw [h1]; ring
  exact ⟨hysq_pos, hrt_pos, hrt_lt, hu_unit, hx_eq, hBF, hug_eq⟩

private lemma blowUp_polar_bounds {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) (R : SPDRoot M) (hR : R = mkSPDRoot B.hM.1) :
    ∃ C_r C_u C_p : ℝ, 0 < C_r ∧ 0 < C_u ∧ 0 < C_p ∧
      ∀ (r_t : ℝ) (u_t : Fin (1 + k₀ + k₂) → ℝ),
        0 < r_t → r_t < B.r₀ → dotProduct u_t u_t = 1 →
        let ω_t := R.Binv *ᵥ u_t
        let g_t := -R.Binv *ᵥ gradQuadricCubicP p ω_t + r_t • (R.B *ᵥ B.rem r_t ω_t)
        |r_t ^ 2 * dotProduct u_t g_t| ≤ C_r * r_t ^ 2 ∧
        ‖r_t • (g_t - dotProduct u_t g_t • u_t)‖ ≤ C_u * r_t ∧
        dotProduct (gradQuadricCubicP p ω_t) (R.Binv *ᵥ (r_t • (g_t - dotProduct u_t g_t • u_t))) ≤
          -r_t * tanGradSqGen p B.hM.1 u_t + C_p * r_t ^ 2 := by
  let d : ℕ := 1 + k₀ + k₂
  let MB : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.B i j| + 1
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  let MQ : ℝ := ∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1
  let M_grad : ℝ := 2 * MQ * MBi ^ 2 + 1
  let M_g : ℝ := MBi * M_grad + B.r₀ * (MB * B.M_rem) + 1
  let C_r : ℝ := (d : ℝ) * M_g + 1
  let C_u : ℝ := M_g + (d : ℝ) * M_g + 1
  let C_p : ℝ := (d : ℝ) * (MBi * M_grad) * (MB * B.M_rem + (d : ℝ) * (MB * B.M_rem)) + 1
  have hMB_pos : 0 < MB := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |R.B i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [MB]; linarith only [this]
  have hMBi_pos : 0 < MBi := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [MBi]; linarith only [this]
  have hMQ_pos : 0 < MQ := by
    have : 0 ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [MQ]; linarith only [this]
  have hMgrad_pos : 0 < M_grad := by
    have : 0 ≤ 2 * MQ * MBi ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hMQ_pos)) (sq_nonneg MBi)
    dsimp only [M_grad]; linarith only [this]
  have hMg_pos : 0 < M_g := by
    have h1 : 0 ≤ MBi * M_grad := mul_nonneg (le_of_lt hMBi_pos) (le_of_lt hMgrad_pos)
    have h2 : 0 ≤ B.r₀ * (MB * B.M_rem) := mul_nonneg (le_of_lt B.hr₀) (mul_nonneg (le_of_lt hMB_pos) B.hM_rem)
    dsimp only [M_g]; linarith only [h1, h2]
  have hCr_pos : 0 < C_r := by
    have : 0 ≤ (d : ℝ) * M_g := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hMg_pos)
    dsimp only [C_r]; linarith only [this]
  have hCu_pos : 0 < C_u := by
    have : 0 ≤ (d : ℝ) * M_g := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hMg_pos)
    dsimp only [C_u]; linarith only [hMg_pos, this]
  have hCp_pos : 0 < C_p := by
    have h1 : 0 ≤ (d : ℝ) * (MBi * M_grad) := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (le_of_lt hMBi_pos) (le_of_lt hMgrad_pos))
    have h2 : 0 ≤ MB * B.M_rem := mul_nonneg (le_of_lt hMB_pos) B.hM_rem
    have h3 : 0 ≤ MB * B.M_rem + (d : ℝ) * (MB * B.M_rem) := add_nonneg h2 (mul_nonneg (Nat.cast_nonneg d) h2)
    have h4 := mul_nonneg h1 h3
    dsimp only [C_p]; linarith only [h4]
  refine ⟨C_r, C_u, C_p, hCr_pos, hCu_pos, hCp_pos, ?_⟩
  intro r_t u_t hrt_pos hrt_lt hu_unit ω_t g_t
  have hω_ell : dotProduct ω_t (M *ᵥ ω_t) = 1 := by dsimp only [ω_t]; rw [R.dot_Binv_M]; exact hu_unit
  have hu_n : ‖u_t‖ ≤ 1 := unit_norm_le_one_gen hu_unit
  have hω_n : ‖ω_t‖ ≤ MBi := by
    have h1 := mulVec_norm_le R.Binv u_t
    have h2 := mul_le_mul_of_nonneg_left hu_n (le_of_lt hMBi_pos)
    dsimp only [ω_t, MBi] at h1 h2 ⊢; linarith only [h1, h2]
  have hgrad_n : ‖gradQuadricCubicP p ω_t‖ ≤ M_grad := by
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hMgrad_pos)]
    intro j; unfold gradQuadricCubicP
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, Real.norm_eq_abs]
      unfold quadForm
      have h1 : |∑ i : Fin (k₀ + k₂), p.qCoeff i * (ω_t ⟨1 + i.val, by omega⟩) ^ 2| ≤
          (∑ i : Fin (k₀ + k₂), |p.qCoeff i|) * MBi ^ 2 := by
        calc _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i * (ω_t ⟨1 + i.val, by omega⟩) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin (k₀ + k₂), |p.qCoeff i| * |ω_t ⟨1 + i.val, by omega⟩| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
          _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| * MBi ^ 2 := Finset.sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hi : |ω_t ⟨1 + i.val, by omega⟩| ≤ MBi :=
                le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω_t _) hω_n
              nlinarith only [hi, abs_nonneg (ω_t ⟨1 + i.val, by omega⟩), hMBi_pos]
          _ = _ := (Finset.sum_mul _ _ _).symm
      have hq_le : ∑ i : Fin (k₀ + k₂), |p.qCoeff i| ≤ MQ := by dsimp only [MQ]; linarith
      have h2 := mul_le_mul_of_nonneg_right hq_le (sq_nonneg MBi)
      have h3 : 0 ≤ MQ * MBi ^ 2 := mul_nonneg (le_of_lt hMQ_pos) (sq_nonneg MBi)
      dsimp only [M_grad]; linarith only [h1, h2, h3]
    · simp only [hj, ↓reduceDIte, Real.norm_eq_abs]
      have hq_le : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
        have hle := Finset.single_le_sum (f := fun i => |p.qCoeff i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨j.val - 1, by omega⟩ : Fin (k₀ + k₂)))
        dsimp only [MQ]; linarith only [hle]
      have h0_le : |ω_t ⟨0, by omega⟩| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω_t _) hω_n
      have hj_le : |ω_t j| ≤ MBi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω_t _) hω_n
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |ω_t ⟨0, by omega⟩| ≤ 2 * MBi := by linarith only [h0_le]
      have h2 : 2 * |ω_t ⟨0, by omega⟩| * |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ 2 * MBi * MQ :=
        mul_le_mul h1 hq_le (abs_nonneg _) (by linarith only [hMBi_pos])
      have hprod : 2 * |ω_t ⟨0, by omega⟩| * |p.qCoeff ⟨j.val - 1, by omega⟩| * |ω_t j| ≤ 2 * MBi * MQ * MBi :=
        mul_le_mul h2 hj_le (abs_nonneg _) (mul_nonneg (by linarith only [hMBi_pos]) (le_of_lt hMQ_pos))
      have hrew : 2 * MBi * MQ * MBi = 2 * MQ * MBi ^ 2 := by ring
      dsimp only [M_grad]; linarith only [hprod, hrew]
  have hBrem_n : ‖R.B *ᵥ B.rem r_t ω_t‖ ≤ MB * B.M_rem := by
    have h1 := mulVec_norm_le R.B (B.rem r_t ω_t)
    have h2 := B.hrem_bound (le_of_lt hrt_pos) hrt_lt hω_ell
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hMB_pos))
  have hg_n : ‖g_t‖ ≤ M_g := by
    dsimp only [g_t]
    have h1 : ‖-R.Binv *ᵥ gradQuadricCubicP p ω_t‖ ≤ MBi * M_grad := by
      rw [neg_mulVec, norm_neg]
      exact le_trans (mulVec_norm_le R.Binv (gradQuadricCubicP p ω_t)) (mul_le_mul_of_nonneg_left hgrad_n (le_of_lt hMBi_pos))
    have h2 : ‖r_t • (R.B *ᵥ B.rem r_t ω_t)‖ ≤ B.r₀ * (MB * B.M_rem) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrt_pos]
      exact mul_le_mul (le_of_lt hrt_lt) hBrem_n (norm_nonneg _) (le_of_lt B.hr₀)
    have htri := norm_add_le (-R.Binv *ᵥ gradQuadricCubicP p ω_t) (r_t • (R.B *ᵥ B.rem r_t ω_t))
    dsimp only [M_g]; linarith only [htri, h1, h2]
  have hdot_ug_le : |dotProduct u_t g_t| ≤ (d : ℝ) * M_g := by
    have h1 := abs_dotProduct_le u_t g_t
    have h2 : (d : ℝ) * ‖u_t‖ * ‖g_t‖ ≤ (d : ℝ) * 1 * M_g :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_n (Nat.cast_nonneg d)) hg_n (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) zero_le_one)
    dsimp only [d] at h2 ⊢; linarith only [h1, h2]
  have hdr_le : |r_t ^ 2 * dotProduct u_t g_t| ≤ C_r * r_t ^ 2 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hrt_pos), mul_comm]
    have hle : |dotProduct u_t g_t| ≤ C_r := by dsimp only [C_r]; linarith only [hdot_ug_le]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg r_t)
  have hdu_le : ‖r_t • (g_t - dotProduct u_t g_t • u_t)‖ ≤ C_u * r_t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrt_pos]
    have h1 : ‖g_t - dotProduct u_t g_t • u_t‖ ≤ ‖g_t‖ + |dotProduct u_t g_t| * ‖u_t‖ := by
      calc ‖g_t - dotProduct u_t g_t • u_t‖ ≤ ‖g_t‖ + ‖dotProduct u_t g_t • u_t‖ := norm_sub_le _ _
        _ = ‖g_t‖ + |dotProduct u_t g_t| * ‖u_t‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : |dotProduct u_t g_t| * ‖u_t‖ ≤ (d : ℝ) * M_g :=
      le_trans (mul_le_mul_of_nonneg_left hu_n (abs_nonneg _)) (by linarith only [hdot_ug_le])
    have h3 : ‖g_t - dotProduct u_t g_t • u_t‖ ≤ C_u := by dsimp only [C_u]; linarith only [h1, h2, hg_n]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 (le_of_lt hrt_pos)
  have hP_le : dotProduct (gradQuadricCubicP p ω_t) (R.Binv *ᵥ (r_t • (g_t - dotProduct u_t g_t • u_t))) ≤
      -r_t * tanGradSqGen p B.hM.1 u_t + C_p * r_t ^ 2 := by
    let v_t := R.Binv *ᵥ gradQuadricCubicP p ω_t
    let E_t := R.B *ᵥ B.rem r_t ω_t
    have hrew : dotProduct (gradQuadricCubicP p ω_t) (R.Binv *ᵥ (r_t • (g_t - dotProduct u_t g_t • u_t))) =
        r_t * (dotProduct v_t g_t - dotProduct u_t g_t * dotProduct v_t u_t) := by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, symm_bilin_comm R.hBinv_symm, dotProduct_comm,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hvu : dotProduct v_t u_t = 3 * quadricCubicP p ω_t := by
      rw [dotProduct_comm]; dsimp only [v_t]; rw [symm_bilin_comm R.hBinv_symm, dotProduct_comm]; exact quadricCubicP_euler p ω_t
    have hug_eq : dotProduct u_t g_t = -3 * quadricCubicP p ω_t + r_t * dotProduct u_t E_t := by
      dsimp only [g_t, E_t]
      rw [dotProduct_add, neg_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct u_t (R.Binv *ᵥ gradQuadricCubicP p ω_t) = 3 * quadricCubicP p ω_t := by
        rw [symm_bilin_comm R.hBinv_symm, dotProduct_comm]; exact quadricCubicP_euler p ω_t
      rw [h1]; ring
    have hvg : dotProduct v_t g_t = -(dotProduct v_t v_t) + r_t * dotProduct v_t E_t := by
      dsimp only [g_t, v_t, E_t]
      rw [dotProduct_add, neg_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have hcomb : r_t * (dotProduct v_t g_t - dotProduct u_t g_t * dotProduct v_t u_t) =
        -r_t * tanGradSqGen p B.hM.1 u_t +
        r_t ^ 2 * (dotProduct v_t E_t - dotProduct u_t E_t * (3 * quadricCubicP p ω_t)) := by
      rw [hvg, hug_eq, hvu]; unfold tanGradSqGen; dsimp only [v_t, ω_t]; rw [← hR]; ring
    rw [hrew, hcomb]
    have hcomb2 : dotProduct v_t E_t - dotProduct u_t E_t * (3 * quadricCubicP p ω_t) =
        dotProduct v_t (E_t - dotProduct u_t E_t • u_t) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hvu]
    rw [hcomb2]
    have hv_n : ‖v_t‖ ≤ MBi * M_grad :=
      le_trans (mulVec_norm_le R.Binv (gradQuadricCubicP p ω_t)) (mul_le_mul_of_nonneg_left hgrad_n (le_of_lt hMBi_pos))
    have hEt_tan : ‖E_t - dotProduct u_t E_t • u_t‖ ≤ MB * B.M_rem + (d : ℝ) * (MB * B.M_rem) := by
      have h1 : ‖E_t - dotProduct u_t E_t • u_t‖ ≤ ‖E_t‖ + |dotProduct u_t E_t| * ‖u_t‖ := by
        calc _ ≤ ‖E_t‖ + ‖dotProduct u_t E_t • u_t‖ := norm_sub_le _ _
          _ = ‖E_t‖ + |dotProduct u_t E_t| * ‖u_t‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : |dotProduct u_t E_t| ≤ (d : ℝ) * (MB * B.M_rem) := by
        have hcs := abs_dotProduct_le u_t E_t
        have h3 : (d : ℝ) * ‖u_t‖ * ‖E_t‖ ≤ (d : ℝ) * 1 * (MB * B.M_rem) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_n (Nat.cast_nonneg d)) hBrem_n (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) zero_le_one)
        dsimp only [d] at h3 ⊢; linarith only [hcs, h3]
      have h2' : |dotProduct u_t E_t| * ‖u_t‖ ≤ (d : ℝ) * (MB * B.M_rem) :=
        le_trans (mul_le_mul_of_nonneg_left hu_n (abs_nonneg _)) (by linarith only [h2])
      linarith only [h1, h2', hBrem_n]
    have hdot_le : |dotProduct v_t (E_t - dotProduct u_t E_t • u_t)| ≤ C_p := by
      have hcs := abs_dotProduct_le v_t (E_t - dotProduct u_t E_t • u_t)
      have hprod : (d : ℝ) * ‖v_t‖ * ‖E_t - dotProduct u_t E_t • u_t‖ ≤
          (d : ℝ) * (MBi * M_grad) * (MB * B.M_rem + (d : ℝ) * (MB * B.M_rem)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv_n (Nat.cast_nonneg d)) hEt_tan (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (le_of_lt hMBi_pos) (le_of_lt hMgrad_pos)))
      dsimp only [C_p, d] at hprod ⊢; linarith only [hcs, hprod]
    have hle := (abs_le.mp hdot_le).2
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg r_t)
    linarith only [hmul]
  exact ⟨hdr_le, hdu_le, hP_le⟩

/-- Polar blow-up derivatives `(r, u, ω, P(ω))` for any nonvanishing trajectory of `QuadricCubicBlowUp`. -/
lemma blowUp_polar_derivs {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) :
    ∃ C_r C_u C_p : ℝ, 0 < C_r ∧ 0 < C_u ∧ 0 < C_p ∧
      ∀ (x : ℝ → Fin (1 + k₀ + k₂) → ℝ),
        (∀ t ≥ 0, HasDerivAt x (F (x t)) t) →
        (∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2) →
        x 0 ≠ 0 →
        let R := mkSPDRoot B.hM.1
        let y := fun t => R.B *ᵥ x t
        let r := fun t => Real.sqrt (dotProduct (y t) (y t))
        let u := fun t => (r t)⁻¹ • y t
        let ω := fun t => R.Binv *ᵥ u t
        ∀ t ≥ 0,
          let g_t := -R.Binv *ᵥ gradQuadricCubicP p (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))
          0 < r t ∧ r t < B.r₀ ∧ dotProduct (u t) (u t) = 1 ∧ x t = r t • ω t ∧
          HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t ∧
          |(r t) ^ 2 * dotProduct (u t) g_t| ≤ C_r * (r t) ^ 2 ∧
          dotProduct (u t) g_t = -3 * quadricCubicP p (ω t) + r t * dotProduct (u t) (R.B *ᵥ B.rem (r t) (ω t)) ∧
          HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t ∧
          ‖r t • (g_t - dotProduct (u t) g_t • u t)‖ ≤ C_u * r t ∧
          (∃ dp : ℝ, HasDerivAt (fun s => quadricCubicP p (ω s)) dp t ∧
            dp ≤ -(r t) * tanGradSqGen p B.hM.1 (u t) + C_p * (r t) ^ 2) := by
  obtain ⟨C_r, C_u, C_p, hCr, hCu, hCp, hbnd⟩ := blowUp_polar_bounds B (mkSPDRoot B.hM.1) rfl
  refine ⟨C_r, C_u, C_p, hCr, hCu, hCp, ?_⟩
  intro x hx_d hx_in hx0 R y r u ω t ht g_t
  have hxt_ne : x t ≠ 0 := blowUp_nonzero_stays_nonzero B hx_d hx_in hx0 t ht
  obtain ⟨hysq_pos, hrt_pos, hrt_lt, hu_unit, hx_eq, hBF, hug_eq⟩ :=
    blowUp_polar_pointwise B R rfl hxt_ne (hx_in t ht)
  obtain ⟨hr_d, hu_d, hω_d⟩ := polar_hasDerivAt_r_u_ω R.B R.Binv (hx_d t ht) hysq_pos hBF
  have hP_d := quadricCubicP_hasDerivAt_const p hω_d
  obtain ⟨hdr_le, hdu_le, hP_le⟩ := hbnd (r t) (u t) hrt_pos hrt_lt hu_unit
  exact ⟨hrt_pos, hrt_lt, hu_unit, hx_eq, hr_d, hdr_le, hug_eq, hu_d, hdu_le, ⟨_, hP_d, hP_le⟩⟩

/-- Slow clock `τ(t) = ∫₀ᵗ r(max s 0) ds` is smooth, strictly increasing, and diverges to `+∞`. -/
lemma slow_clock_properties {r : ℝ → ℝ} {C_r : ℝ} (hCr : 0 < C_r)
    (hr_pos : ∀ t ≥ 0, 0 < r t)
    (hr_d : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2) :
    let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
    (∀ t ≥ 0, HasDerivAt τ (r t) t) ∧
    StrictMonoOn τ (Ici 0) ∧
    Tendsto τ atTop atTop := by
  intro τ
  have hr_contOn : ContinuousOn r (Ici 0) := fun s hs => (hr_d s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hr_ext_cont : Continuous (fun s => r (max s 0)) :=
    hr_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
  have hτ_d : ∀ t ≥ 0, HasDerivAt τ (r t) t := fun t ht => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hr_ext_cont.intervalIntegrable 0 t)
      (hr_ext_cont.stronglyMeasurableAtFilter _ _)
      hr_ext_cont.continuousAt
    simpa only [max_eq_left ht] using h1
  have hτ_mono : StrictMonoOn τ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht => (hτ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hτ_d t (le_of_lt ht)).deriv]; exact hr_pos t (le_of_lt ht))
  -- Lower bound `r(t) ≥ 1 / (1 / r(0) + C_r * t)` → `τ(t) ≥ (1 / C_r) * log (1 + C_r * r(0) * t) → +∞`!
  have hinv_le : ∀ t ≥ 0, (r t)⁻¹ ≤ (r 0)⁻¹ + C_r * t := fun t ht => by
    have hanti : AntitoneOn (fun s => (r s)⁻¹ - C_r * s) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (((hr_d s hs.1).choose_spec.1.inv (ne_of_gt (hr_pos s hs.1))).sub
          ((hasDerivAt_id s).const_mul C_r)).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (((hr_d s (le_of_lt hs.1)).choose_spec.1.inv (ne_of_gt (hr_pos s (le_of_lt hs.1)))).sub
            ((hasDerivAt_id s).const_mul C_r)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_nn : 0 ≤ s := le_of_lt hs.1
      obtain ⟨dr, hdr_d, hdr_le⟩ := hr_d s hs_nn
      have hfd : HasDerivAt (fun s => (r s)⁻¹ - C_r * s) (-dr / (r s) ^ 2 - C_r * 1) s :=
        (hdr_d.inv (ne_of_gt (hr_pos s hs_nn))).sub ((hasDerivAt_id s).const_mul C_r)
      rw [hfd.deriv]
      have hsq_pos : 0 < (r s) ^ 2 := sq_pos_of_pos (hr_pos s hs_nn)
      have hlow := (abs_le.mp hdr_le).1
      have hdiv : -dr / (r s) ^ 2 ≤ C_r := by rw [div_le_iff₀ hsq_pos]; linarith
      linarith
    have h := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only at h; linarith
  have hτ_log : ∀ t ≥ 0, (1 / C_r) * Real.log (1 + C_r * r 0 * t) ≤ τ t := fun t ht => by
    have hr0_pos : 0 < r 0 := hr_pos 0 le_rfl
    have hmono : MonotoneOn (fun s => τ s - (1 / C_r) * Real.log (1 + C_r * r 0 * s)) (Icc 0 t) := by
      have hden_pos : ∀ s ≥ 0, 0 < 1 + C_r * r 0 * s := fun s hs => by positivity
      have hlog_d : ∀ s ≥ 0, HasDerivAt (fun u => (1 / C_r) * Real.log (1 + C_r * r 0 * u))
          (r 0 / (1 + C_r * r 0 * s)) s := fun s hs => by
        have h1 : HasDerivAt (fun u => 1 + C_r * r 0 * u) (C_r * r 0) s := by
          simpa using ((hasDerivAt_id s).const_mul (C_r * r 0)).const_add 1
        have h2 := (h1.log (ne_of_gt (hden_pos s hs))).const_mul (1 / C_r)
        convert h2 using 1; field_simp [ne_of_gt hCr]
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs => ((hτ_d s hs.1).sub (hlog_d s hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact ((hτ_d s (le_of_lt hs.1)).sub (hlog_d s (le_of_lt hs.1))).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_nn : 0 ≤ s := le_of_lt hs.1
      have hmd : HasDerivAt (fun s => τ s - (1 / C_r) * Real.log (1 + C_r * r 0 * s))
          (r s - r 0 / (1 + C_r * r 0 * s)) s :=
        (hτ_d s hs_nn).sub (hlog_d s hs_nn)
      rw [hmd.deriv]
      have hinv := hinv_le s hs_nn
      have hmul : r 0 / (1 + C_r * r 0 * s) = ((r 0)⁻¹ + C_r * s)⁻¹ := by
        field_simp [ne_of_gt hr0_pos, ne_of_gt (hden_pos s hs_nn)]
      rw [hmul]
      have hle : ((r 0)⁻¹ + C_r * s)⁻¹ ≤ ((r s)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr (hr_pos s hs_nn)) hinv
      rw [inv_inv] at hle; linarith
    have h := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only at h
    have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
    rw [hτ0, mul_zero, add_zero, Real.log_one, mul_zero, sub_zero] at h
    linarith
  have hτ_top : Tendsto τ atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hr0_pos : 0 < r 0 := hr_pos 0 le_rfl
    refine Filter.eventually_atTop.mpr ⟨max 0 (Real.exp (C_r * max b 0) / (C_r * r 0)), fun t ht => ?_⟩
    have ht_nn : 0 ≤ t := le_trans (le_max_left _ _) ht
    have ht_ge : Real.exp (C_r * max b 0) / (C_r * r 0) ≤ t := le_trans (le_max_right _ _) ht
    have harg : Real.exp (C_r * max b 0) ≤ 1 + C_r * r 0 * t := by
      have h1 : Real.exp (C_r * max b 0) ≤ C_r * r 0 * t := by
        have := (div_le_iff₀ (mul_pos hCr hr0_pos)).mp ht_ge; linarith
      linarith
    have hlog : C_r * max b 0 ≤ Real.log (1 + C_r * r 0 * t) := by
      rw [← Real.log_exp (C_r * max b 0)]
      exact Real.log_le_log (Real.exp_pos _) harg
    have hdiv : max b 0 ≤ (1 / C_r) * Real.log (1 + C_r * r 0 * t) := by
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt (div_pos one_pos hCr))
      have hsimp : 1 / C_r * (C_r * max b 0) = max b 0 := by field_simp [ne_of_gt hCr]
      linarith
    linarith [le_max_left b 0, hτ_log t ht_nn]
  exact ⟨hτ_d, hτ_mono, hτ_top⟩

/-! ### Part 3: Limit Dichotomy (`Crit_+ ∪ {±pole}` vs. `ZSet p M`) -/

set_option maxHeartbeats 1600000 in
/-- **Limit Dichotomy Theorem**: Every trajectory `x(t)` of `QuadricCubicBlowUp p M F` with
`x 0 ≠ 0` and `x(t) → 0` either:
1. Converges directionally (`u(t) → B ω*`) to a single isolated critical direction
   `ω* ∈ Crit_+ ∪ {poleVec M 1, poleVec M (-1)}`, OR
2. Approaches the compact zero-level quadric `ZSet p M` (`r(t) → 0`, `ω(t) 0 → 0`, `Q(ω(t)) → 0`). -/
theorem blowUp_limit_dichotomy {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F) {x : ℝ → Fin (1 + k₀ + k₂) → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0) (hx_lim : Tendsto x atTop (nhds 0)) :
    let R := mkSPDRoot B.hM.1
    let r := fun t => Real.sqrt (dotProduct (R.B *ᵥ x t) (R.B *ᵥ x t))
    let u := fun t => (r t)⁻¹ • (R.B *ᵥ x t)
    let ω := fun t => R.Binv *ᵥ u t
    (∃ ω_star : Fin (1 + k₀ + k₂) → ℝ,
      IsEllipsoidCritQ p M ω_star ∧
      (0 < quadricCubicP p ω_star ∨ ω_star = poleVec M 1 ∨ ω_star = poleVec M (-1)) ∧
      Tendsto u atTop (nhds (R.B *ᵥ ω_star)) ∧ Tendsto r atTop (nhds 0)) ∨
    (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, r t < δ ∧ |ω t ⟨0, by omega⟩| < δ ∧ |quadForm p (ω t)| < δ) := by
  intro R r u ω
  let d : ℕ := 1 + k₀ + k₂
  obtain ⟨C_r, C_u, C_p, hCr_pos, hCu_pos, hCp_pos, hpol⟩ := blowUp_polar_derivs B
  have hpol_x := hpol x hx_d hx_in hx0
  have hr_pos : ∀ t ≥ 0, 0 < r t := fun t ht => (hpol_x t ht).1
  have hu_unit : ∀ t ≥ 0, dotProduct (u t) (u t) = 1 := fun t ht => (hpol_x t ht).2.2.1
  have hr_d_raw : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2 :=
    fun t ht => ⟨_, (hpol_x t ht).2.2.2.2.1, (hpol_x t ht).2.2.2.2.2.1⟩
  have hu_d : ∀ t ≥ 0, ∃ du : Fin d → ℝ, HasDerivAt u du t ∧ ‖du‖ ≤ C_u * r t :=
    fun t ht => ⟨_, (hpol_x t ht).2.2.2.2.2.2.2.1, (hpol_x t ht).2.2.2.2.2.2.2.2.1⟩
  have hp_d : ∀ t ≥ 0, ∃ dp : ℝ, HasDerivAt (fun s => quadricCubicP p (ω s)) dp t ∧
      dp ≤ -(r t) * tanGradSqGen p B.hM.1 (u t) + C_p * (r t) ^ 2 :=
    fun t ht => (hpol_x t ht).2.2.2.2.2.2.2.2.2
  let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
  obtain ⟨hτ_d, hτ_mono, hτ_top⟩ := slow_clock_properties hCr_pos hr_pos hr_d_raw
  have hr_lim : Tendsto r atTop (nhds 0) := by
    have hcont : Continuous (fun z : Fin d → ℝ => Real.sqrt (dotProduct (R.B *ᵥ z) (R.B *ᵥ z))) := by
      have hB_c : Continuous (fun z : Fin d → ℝ => R.B *ᵥ z) := continuous_mulVec R.B
      exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp hB_c).mul ((continuous_apply i).comp hB_c))
    have h0 := (hcont.tendsto 0).comp hx_lim
    simpa [r, Function.comp_def, mulVec_zero, dotProduct_zero] using h0
  -- Unit sphere `Sd` is compact, and `P_u '' U_crit` is FINITE!
  let Sd : Set (Fin d → ℝ) := { v | dotProduct v v = 1 }
  have hSd_comp : IsCompact Sd := by
    have hcl : IsClosed Sd :=
      isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)) continuous_const
    exact (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset hcl (fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact unit_norm_le_one_gen hv)
  let P_u : (Fin d → ℝ) → ℝ := fun v => quadricCubicP p (R.Binv *ᵥ v)
  have hPu_cont : Continuous P_u := by
    have hBi_c : Continuous (fun v : Fin d → ℝ => R.Binv *ᵥ v) := continuous_mulVec R.Binv
    have hQ_c : Continuous (quadForm p) :=
      continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply _).pow 2)
    exact ((continuous_apply _).mul hQ_c).comp hBi_c
  let U_crit : Set (Fin d → ℝ) := { v ∈ Sd | IsEllipsoidCritQ p M (R.Binv *ᵥ v) }
  have hP_crit_fin : (P_u '' U_crit).Finite := by
    have hsub : P_u '' U_crit ⊆ ({0} : Set ℝ) ∪ quadricCubicP p ''
        { z | IsEllipsoidCritQ p M z ∧ quadricCubicP p z ≠ 0 } := by
      rintro y ⟨v, hv, rfl⟩
      by_cases h0 : P_u v = 0
      · left; exact h0
      · right; exact ⟨R.Binv *ᵥ v, ⟨hv.2, h0⟩, rfl⟩
    exact ((Set.finite_singleton 0).union ((crit_nz_finite p B.hM).image _)).subset hsub
  -- Step 1: `P_u (u t)` converges to a finite limit `L_p`!
  have hp_conv : ∃ L_p : ℝ, Tendsto (fun t => P_u (u t)) atTop (nhds L_p) := by
    -- Bounded on compact `Sd`:
    have hPu_bdd : ∃ M_p : ℝ, ∀ t ≥ 0, |P_u (u t)| ≤ M_p := by
      obtain ⟨M_p, hMp⟩ := (hSd_comp.image hPu_cont).isBounded.subset_closedBall 0
      refine ⟨M_p, fun t ht => ?_⟩
      have hm := hMp ⟨u t, hu_unit t ht, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hm
    obtain ⟨M_p, hMp⟩ := hPu_bdd
    -- If `liminf < limsup`, pick `[c, d]` between them disjoint from finite `P_u '' U_crit` → contradiction!
    by_contra hnc
    -- Use `a_inf = liminf`, `b_sup = limsup` via `Filter.limsup`/`liminf` or direct oscillation characterization:
    -- Even simpler: let `a := liminf (fun t => P_u (u t)) atTop`, `b := limsup (fun t => P_u (u t)) atTop`!
    have hbdd_ab : IsBoundedUnder (· ≤ ·) atTop (fun t => P_u (u t)) :=
      ⟨M_p, Filter.eventually_atTop.mpr ⟨0, fun t ht => (abs_le.mp (hMp t ht)).2⟩⟩
    have hbdd_bl : IsBoundedUnder (· ≥ ·) atTop (fun t => P_u (u t)) :=
      ⟨-M_p, Filter.eventually_atTop.mpr ⟨0, fun t ht => (abs_le.mp (hMp t ht)).1⟩⟩
    let a := Filter.liminf (fun t => P_u (u t)) atTop
    let b := Filter.limsup (fun t => P_u (u t)) atTop
    have hab_le : a ≤ b := Filter.liminf_le_limsup hbdd_ab hbdd_bl
    have hab_lt : a < b := lt_of_le_of_ne hab_le fun heq => hnc ⟨b,
      tendsto_of_le_liminf_of_limsup_le (show b ≤ a by linarith) le_rfl hbdd_ab hbdd_bl⟩
    -- Between `a` and `b`, finite set `P_u '' U_crit` leaves an open gap containing `[c_lo, c_hi]` (`a < c_lo < c_hi < b`)!
    have hex_gap : ∃ c_lo c_hi : ℝ, a < c_lo ∧ c_lo < c_hi ∧ c_hi < b ∧
        Disjoint (Icc c_lo c_hi) (P_u '' U_crit) := by
      let F_in : Set ℝ := (P_u '' U_crit) ∩ Ioo a b
      have hF_fin : F_in.Finite := hP_crit_fin.subset Set.inter_subset_left
      rcases F_in.eq_empty_or_nonempty with hemp | hne
      · refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith, ?_⟩
        rw [Set.disjoint_left]; intro y hy1 hy2
        have hmem : y ∈ F_in := ⟨hy2, by linarith [hy1.1], by linarith [hy1.2]⟩
        rw [hemp] at hmem; exact hmem
      · obtain ⟨y_min, hy_mem, hy_min⟩ := hF_fin.exists_minimalFor id F_in hne
        have hy_gt : a < y_min := hy_mem.2.1
        refine ⟨(2 * a + y_min) / 3, (a + 2 * y_min) / 3, by linarith, by linarith, by linarith [hy_mem.2.2], ?_⟩
        rw [Set.disjoint_left]; intro y hy1 hy2
        have hmem : y ∈ F_in := ⟨hy2, by linarith [hy1.1], by linarith [hy1.2, hy_mem.2.2]⟩
        have hlt : y < y_min := by linarith [hy1.2]
        exact not_le_of_gt hlt (hy_min hmem (le_of_lt hlt))
    obtain ⟨c_lo, c_hi, hac, hcd, hdb, hdisj⟩ := hex_gap
    have hbelow : ∀ T : ℝ, ∃ t ≥ T, P_u (u t) < (a + c_lo) / 2 := fun T => by
      have hfreq := Filter.frequently_lt_of_liminf_lt (f := atTop) (u := fun t => P_u (u t))
        (hbdd_ab.isCoboundedUnder_ge) (show a < (a + c_lo) / 2 by linarith)
      exact Filter.frequently_atTop.mp hfreq T
    have habove : ∀ T : ℝ, ∃ t ≥ T, (c_hi + b) / 2 < P_u (u t) := fun T => by
      have hfreq := Filter.frequently_lt_of_lt_limsup (f := atTop) (u := fun t => P_u (u t))
        (hbdd_bl.isCoboundedUnder_le) (show (c_hi + b) / 2 < b by linarith)
      exact Filter.frequently_atTop.mp hfreq T
    let K_gap : Set (Fin d → ℝ) := { v ∈ Sd | c_lo ≤ P_u v ∧ P_u v ≤ c_hi }
    have hK_comp : IsCompact K_gap := hSd_comp.of_isClosed_subset
      (hSd_comp.isClosed.inter ((isClosed_le continuous_const hPu_cont).inter (isClosed_le hPu_cont continuous_const)))
      (fun _ hv => hv.1)
    have hK_pos : ∃ δ > 0, ∀ v ∈ K_gap, δ ≤ tanGradSqGen p B.hM.1 v := by
      rcases K_gap.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun v hv => by rw [hemp] at hv; exact hv.elim⟩
      · obtain ⟨v_min, hv_mem, hv_min⟩ := hK_comp.exists_isMinOn hne (tanGradSqGen_continuous p B.hM.1).continuousOn
        have hpos : 0 < tanGradSqGen p B.hM.1 v_min := by
          refine lt_of_le_of_ne (tanGradSqGen_nonneg p B.hM.1 hv_mem.1) fun heq => ?_
          have hvU : v_min ∈ U_crit := ⟨hv_mem.1, (tanGradSqGen_eq_zero_iff p B.hM.1 hv_mem.1).mp heq.symm⟩
          exact Set.disjoint_left.mp hdisj hv_mem.2 ⟨v_min, hvU, rfl⟩
        exact ⟨tanGradSqGen p B.hM.1 v_min, hpos, fun v hv => hv_min hv⟩
    obtain ⟨δ, hδ_pos, hK_ge⟩ := hK_pos
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hr_lim (δ / (2 * C_p)) (div_pos hδ_pos (by positivity))
    obtain ⟨t₁, ht₁_ge, ht₁_lt⟩ := hbelow (max T₀ 0)
    obtain ⟨t₂, ht₂_ge, ht₂_gt⟩ := habove (t₁ + 1)
    have ht₁_nn : 0 ≤ t₁ := le_trans (le_max_right T₀ 0) ht₁_ge
    have ht₁_lt_t₂ : t₁ < t₂ := by linarith
    let A_set : Set ℝ := { t ∈ Icc t₁ t₂ | P_u (u t) ≤ c_lo }
    have hA_ne : A_set.Nonempty := ⟨t₁, ⟨le_rfl, le_of_lt ht₁_lt_t₂⟩, by linarith⟩
    have hA_bdd : BddAbove A_set := ⟨t₂, fun t ht => ht.1.2⟩
    let t_star := sSup A_set
    have ht_star_ge : t₁ ≤ t_star := le_csSup hA_bdd ⟨⟨le_rfl, le_of_lt ht₁_lt_t₂⟩, by linarith⟩
    have ht_star_le : t_star ≤ t₂ := csSup_le hA_ne (fun t ht => ht.1.2)
    have ht_star_nn : 0 ≤ t_star := le_trans ht₁_nn ht_star_ge
    have hp_contOn : ContinuousOn (fun s => P_u (u s)) (Ici 0) :=
      fun s hs => (hp_d s hs).choose_spec.1.continuousAt.continuousWithinAt
    have hA_closed : IsClosed A_set :=
      (hp_contOn.mono (show Icc t₁ t₂ ⊆ Ici 0 from fun s hs => le_trans ht₁_nn hs.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht_star_mem : t_star ∈ A_set := hA_closed.csSup_mem hA_ne hA_bdd
    have ht_star_lt : t_star < t₂ := lt_of_le_of_ne ht_star_le fun heq => by
      have h1 := ht_star_mem.2; rw [heq] at h1; linarith
    have hp_above : ∀ t ∈ Ioo t_star t₂, c_lo < P_u (u t) := fun t ht => by
      by_contra hle; push Not at hle
      exact absurd (le_csSup hA_bdd ⟨⟨le_trans ht_star_ge (le_of_lt ht.1), le_of_lt ht.2⟩, hle⟩) (not_le_of_gt ht.1)
    have hcont_at : ContinuousAt (fun s => P_u (u s)) t_star := (hp_d t_star ht_star_nn).choose_spec.1.continuousAt
    have hp_tstar_eq : P_u (u t_star) = c_lo := by
      apply le_antisymm ht_star_mem.2
      by_contra hlt; push Not at hlt
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at (c_lo - P_u (u t_star)) (by linarith)
      let t_mid := min (t_star + η / 2) ((t_star + t₂) / 2)
      have hmid_gt : t_star < t_mid := lt_min (by linarith) (by linarith)
      have hmid_lt : t_mid < t₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hdist : dist t_mid t_star < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (t_star + η / 2) ((t_star + t₂) / 2)]
      have hlt2 := hη hdist; rw [Real.dist_eq] at hlt2
      linarith [(abs_lt.mp hlt2).2, hp_above t_mid ⟨hmid_gt, hmid_lt⟩]
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at (c_hi - c_lo) (by linarith)
    let t₃ := min (t_star + η / 2) ((t_star + t₂) / 2)
    have ht₃_gt : t_star < t₃ := lt_min (by linarith) (by linarith)
    have ht₃_lt : t₃ < t₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hp_anti : AntitoneOn (fun s => P_u (u s)) (Icc t_star t₃) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t_star t₃)
        (hp_contOn.mono fun s hs => le_trans ht_star_nn hs.1)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hp_d s (le_trans ht_star_nn (le_of_lt hs.1))).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_nn : 0 ≤ s := le_trans ht_star_nn (le_of_lt hs.1)
      have hs_T0 : T₀ ≤ s := le_trans (le_max_left T₀ 0) (le_trans ht₁_ge (le_trans ht_star_ge (le_of_lt hs.1)))
      have hr_small : r s < δ / (2 * C_p) := by
        have h := hT₀ s hs_T0; simpa [Real.dist_eq, abs_of_pos (hr_pos s hs_nn)] using h
      have hs_lo : c_lo ≤ P_u (u s) := le_of_lt (hp_above s ⟨hs.1, lt_trans hs.2 ht₃_lt⟩)
      have hs_hi : P_u (u s) ≤ c_hi := by
        have hdist : dist s t_star < η := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
          linarith [hs.2, min_le_left (t_star + η / 2) ((t_star + t₂) / 2)]
        have h := hη hdist; rw [Real.dist_eq, hp_tstar_eq] at h; linarith [(abs_lt.mp h).2]
      have htan_ge : δ ≤ tanGradSqGen p B.hM.1 (u s) := hK_ge (u s) ⟨hu_unit s hs_nn, hs_lo, hs_hi⟩
      obtain ⟨dp, hdp_d, hdp_le⟩ := hp_d s hs_nn
      rw [hdp_d.deriv]
      have hCpr : C_p * r s ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hr_small) (le_of_lt hCp_pos)
        have h2 : C_p * (δ / (2 * C_p)) = δ / 2 := by field_simp [ne_of_gt hCp_pos]
        linarith
      have hterm : C_p * (r s) ^ 2 ≤ (δ / 2) * r s := by
        have := mul_le_mul_of_nonneg_right hCpr (le_of_lt (hr_pos s hs_nn))
        linarith [show C_p * r s * r s = C_p * (r s) ^ 2 by ring]
      nlinarith [hr_pos s hs_nn]
    have hle := hp_anti (Set.left_mem_Icc.mpr (le_of_lt ht₃_gt)) (Set.right_mem_Icc.mpr (le_of_lt ht₃_gt)) (le_of_lt ht₃_gt)
    linarith [hp_above t₃ ⟨ht₃_gt, ht₃_lt⟩, hp_tstar_eq]
  obtain ⟨L_p, hp_lim⟩ := hp_conv
  -- Step 2: `0 ≤ L_p` (if `L_p < 0`, eventually `dr/dt > 0`, contradicting `r(t) → 0`!).
  have hLp_nn : 0 ≤ L_p := by
    by_contra hlt; push Not at hlt
    let MB : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.B i j| + 1
    let M_re : ℝ := (d : ℝ) * (MB * B.M_rem) + 1
    have hMre_pos : 0 < M_re := by have := B.hM_rem; positivity
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hp_lim (-L_p / 2) (by linarith)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hr_lim (-L_p / M_re) (div_pos (by linarith) hMre_pos)
    let T₀ := max 0 (max T₁ T₂)
    have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
    have hr_mono : MonotoneOn r (Ici T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
        (fun s hs => (hpol_x s (le_trans hT₀_nn hs)).2.2.2.2.1.continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (hpol_x s (le_trans hT₀_nn (le_of_lt hs))).2.2.2.2.1.differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Ici] at hs
      have hs_nn : 0 ≤ s := le_trans hT₀_nn (le_of_lt hs)
      have hs1 : T₁ ≤ s := le_trans (le_trans (le_max_left T₁ T₂) (le_max_right 0 _)) (le_of_lt hs)
      have hs2 : T₂ ≤ s := le_trans (le_trans (le_max_right T₁ T₂) (le_max_right 0 _)) (le_of_lt hs)
      rw [(hpol_x s hs_nn).2.2.2.2.1.deriv, (hpol_x s hs_nn).2.2.2.2.2.2.1]
      have hP_lt : P_u (u s) < L_p / 2 := by
        have h := hT₁ s hs1; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
      have hr_lt : r s < -L_p / M_re := by
        have h := hT₂ s hs2; simpa [Real.dist_eq, abs_of_pos (hr_pos s hs_nn)] using h
      have hre_le : |dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s))| ≤ M_re := by
        have hcs := abs_dotProduct_le (u s) (R.B *ᵥ B.rem (r s) (ω s))
        have hu1 := unit_norm_le_one_gen (hu_unit s hs_nn)
        have hω_e : dotProduct (ω s) (M *ᵥ ω s) = 1 := by dsimp only [ω]; rw [R.dot_Binv_M]; exact hu_unit s hs_nn
        have hBr : ‖R.B *ᵥ B.rem (r s) (ω s)‖ ≤ MB * B.M_rem :=
          le_trans (mulVec_norm_le R.B _) (mul_le_mul_of_nonneg_left (B.hrem_bound (le_of_lt (hr_pos s hs_nn)) (hpol_x s hs_nn).2.1 hω_e) (by positivity))
        have hprod : (d : ℝ) * ‖u s‖ * ‖R.B *ᵥ B.rem (r s) (ω s)‖ ≤ (d : ℝ) * 1 * (MB * B.M_rem) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg d)) hBr (norm_nonneg _) (by positivity)
        dsimp only [M_re]; linarith
      have hrM : r s * |dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s))| ≤ -L_p := by
        have h1 : r s * M_re ≤ -L_p := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hr_lt) (le_of_lt hMre_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hMre_pos)] at this
        have h2 := mul_le_mul_of_nonneg_left hre_le (le_of_lt (hr_pos s hs_nn))
        linarith
      have hterm : 0 ≤ -3 * quadricCubicP p (ω s) + r s * dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s)) := by
        have hlow := (abs_le.mp hre_le).1
        have h3 : -r s * |dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s))| ≤ r s * dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s)) := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (dotProduct (u s) (R.B *ᵥ B.rem (r s) (ω s)))) (le_of_lt (hr_pos s hs_nn))
          linarith
        dsimp only [P_u, ω] at hP_lt ⊢
        linarith
      exact mul_nonneg (sq_nonneg _) hterm
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hr_lim (r T₀ / 2) (half_pos (hr_pos T₀ hT₀_nn))
    let t_big := max T₀ T₃
    have hle := hr_mono Set.self_mem_Ici (le_max_left T₀ T₃) (le_max_left T₀ T₃)
    have hlt' := hT₃ t_big (le_max_right T₀ T₃)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos t_big (le_trans hT₀_nn (le_max_left T₀ T₃)))] at hlt'
    linarith [hr_pos T₀ hT₀_nn]
  -- Step 3: For every `ε > 0`, eventually `u(t)` stays within `ε` of `U_crit`!
  have hu_near_crit : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∃ v ∈ U_crit, ‖u t - v‖ < ε := by
    intro ε hε_pos
    let K_ε : Set (Fin d → ℝ) := { v ∈ Sd | ∀ w ∈ U_crit, ε / 2 ≤ ‖v - w‖ }
    have hK_closed : IsClosed K_ε := by
      have hrew : K_ε = Sd ∩ ⋂ w ∈ U_crit, { v : Fin d → ℝ | ε / 2 ≤ ‖v - w‖ } := by ext v; simp [K_ε]
      rw [hrew]
      exact hSd_comp.isClosed.inter (isClosed_biInter fun w _ =>
        isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hK_comp : IsCompact K_ε := hSd_comp.of_isClosed_subset hK_closed (fun _ hv => hv.1)
    rcases K_ε.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun t ht => ?_⟩
      by_contra hall; push Not at hall
      have hmem : u t ∈ K_ε := ⟨hu_unit t ht, fun w hw => by linarith [hall w hw]⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨v_min, hv_mem, hv_min⟩ := hK_comp.exists_isMinOn hne (tanGradSqGen_continuous p B.hM.1).continuousOn
      have hc_pos : 0 < tanGradSqGen p B.hM.1 v_min := by
        refine lt_of_le_of_ne (tanGradSqGen_nonneg p B.hM.1 hv_mem.1) fun heq => ?_
        have hvU : v_min ∈ U_crit := ⟨hv_mem.1, (tanGradSqGen_eq_zero_iff p B.hM.1 hv_mem.1).mp heq.symm⟩
        have hle := hv_mem.2 v_min hvU; rw [sub_self, norm_zero] at hle; linarith
      let c_ε := tanGradSqGen p B.hM.1 v_min
      let Δτ := ε / (2 * C_u)
      have hΔτ_pos : 0 < Δτ := div_pos hε_pos (by positivity)
      obtain ⟨T_r, hTr⟩ := Metric.tendsto_atTop.mp hr_lim (c_ε / (2 * C_p)) (div_pos hc_pos (by positivity))
      obtain ⟨T_p, hTp⟩ := Metric.tendsto_atTop.mp hp_lim ((c_ε / 8) * Δτ) (by positivity)
      let T₁ := max 0 (max T_r T_p)
      refine ⟨T₁, le_max_left _ _, fun t₀ ht₀ => ?_⟩
      by_contra hall; push Not at hall
      have ht₀_nn : 0 ≤ t₀ := le_trans (le_max_left _ _) ht₀
      obtain ⟨t_big, ht_big⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτ_top (τ t₀ + Δτ))
      let t_hi := max t₀ t_big
      have hτ_cont : ContinuousOn τ (Icc t₀ t_hi) :=
        fun s hs => (hτ_d s (le_trans ht₀_nn hs.1)).continuousAt.continuousWithinAt
      obtain ⟨t₁, ht₁_mem, hτ_eq⟩ := intermediate_value_Icc (le_max_left t₀ t_big) hτ_cont
        ⟨by linarith, ht_big t_hi (le_max_right t₀ t_big)⟩
      have ht₀_le_t₁ : t₀ ≤ t₁ := ht₁_mem.1
      have hu_in_K : ∀ t ∈ Icc t₀ t₁, u t ∈ K_ε := fun t ht => by
        have ht_nn : 0 ≤ t := le_trans ht₀_nn ht.1
        have hu_dist : ‖u t - u t₀‖ ≤ C_u * (τ t - τ t₀) := by
          have hτ_le : 0 ≤ τ t - τ t₀ := by
            rcases eq_or_lt_of_le ht.1 with rfl | hlt; simp
            exact le_of_lt (sub_pos.mpr (hτ_mono ht₀_nn ht_nn hlt))
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hCu_pos) hτ_le)]
          intro i; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          have hplus : MonotoneOn (fun s => C_u * τ s + u s i) (Icc t₀ t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
              (fun s hs => (((hτ_d s (le_trans ht₀_nn hs.1)).const_mul C_u).fun_add
                (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn hs.1)).choose_spec.1 i)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul C_u).fun_add
                  (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1 i)).differentiableAt.differentiableWithinAt)
              (fun s hs => ?_)
            rw [interior_Icc] at hs; have hs_nn := le_trans ht₀_nn (le_of_lt hs.1)
            obtain ⟨du, hdu_d, hdu_n⟩ := hu_d s hs_nn
            rw [(((hτ_d s hs_nn).const_mul C_u).fun_add (hasDerivAt_pi.mp hdu_d i)).deriv]
            have hi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm du i) hdu_n
            linarith [(abs_le.mp hi).1]
          have hminus : MonotoneOn (fun s => C_u * τ s - u s i) (Icc t₀ t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
              (fun s hs => (((hτ_d s (le_trans ht₀_nn hs.1)).const_mul C_u).fun_sub
                (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn hs.1)).choose_spec.1 i)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul C_u).fun_sub
                  (hasDerivAt_pi.mp (hu_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1 i)).differentiableAt.differentiableWithinAt)
              (fun s hs => ?_)
            rw [interior_Icc] at hs; have hs_nn := le_trans ht₀_nn (le_of_lt hs.1)
            obtain ⟨du, hdu_d, hdu_n⟩ := hu_d s hs_nn
            rw [(((hτ_d s hs_nn).const_mul C_u).fun_sub (hasDerivAt_pi.mp hdu_d i)).deriv]
            have hi := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm du i) hdu_n
            linarith [(abs_le.mp hi).2]
          constructor
          · linarith [hplus ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1]
          · linarith [hminus ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1]
        have hτ_diff : τ t - τ t₀ ≤ Δτ := by
          have hle : τ t ≤ τ t₁ := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact le_rfl
            exact le_of_lt (hτ_mono ht_nn (le_trans ht₀_nn ht₀_le_t₁) hlt)
          linarith
        have hdist_half : ‖u t - u t₀‖ ≤ ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hτ_diff (le_of_lt hCu_pos)
          have h2 : C_u * Δτ = ε / 2 := by dsimp only [Δτ]; field_simp [ne_of_gt hCu_pos]
          linarith
        refine ⟨hu_unit t ht_nn, fun w hw => ?_⟩
        have htri : ‖u t₀ - w‖ ≤ ‖u t₀ - u t‖ + ‖u t - w‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (u t₀ - u t) (u t - w)
        rw [norm_sub_rev (u t₀) (u t)] at htri
        linarith [hall w hw]
      have hdec : AntitoneOn (fun s => P_u (u s) + (c_ε / 2) * τ s) (Icc t₀ t₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
          (fun s hs => ((hp_d s (le_trans ht₀_nn hs.1)).choose_spec.1.fun_add
            ((hτ_d s (le_trans ht₀_nn hs.1)).const_mul (c_ε / 2))).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Icc] at hs
            exact ((hp_d s (le_trans ht₀_nn (le_of_lt hs.1))).choose_spec.1.fun_add
              ((hτ_d s (le_trans ht₀_nn (le_of_lt hs.1))).const_mul (c_ε / 2))).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [interior_Icc] at hs
        have hs_nn : 0 ≤ s := le_trans ht₀_nn (le_of_lt hs.1)
        have hs_Tr : T_r ≤ s := le_trans (le_trans (le_max_left T_r T_p) (le_max_right 0 _)) (le_trans ht₀ (le_of_lt hs.1))
        have hr_small : r s < c_ε / (2 * C_p) := by
          have h := hTr s hs_Tr; simpa [Real.dist_eq, abs_of_pos (hr_pos s hs_nn)] using h
        have htan_ge : c_ε ≤ tanGradSqGen p B.hM.1 (u s) := hv_min (hu_in_K s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
        obtain ⟨dp, hdp_d, hdp_le⟩ := hp_d s hs_nn
        rw [(hdp_d.fun_add ((hτ_d s hs_nn).const_mul (c_ε / 2))).deriv]
        have hCpr : C_p * r s ≤ c_ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt hr_small) (le_of_lt hCp_pos)
          have h2 : C_p * (c_ε / (2 * C_p)) = c_ε / 2 := by field_simp [ne_of_gt hCp_pos]
          linarith
        have hterm : C_p * (r s) ^ 2 ≤ (c_ε / 2) * r s := by
          have := mul_le_mul_of_nonneg_right hCpr (le_of_lt (hr_pos s hs_nn))
          linarith [show C_p * r s * r s = C_p * (r s) ^ 2 by ring]
        nlinarith [hr_pos s hs_nn]
      have hdrop := hdec ⟨le_rfl, ht₀_le_t₁⟩ ⟨ht₀_le_t₁, le_rfl⟩ ht₀_le_t₁
      dsimp only at hdrop; rw [hτ_eq] at hdrop
      have hp0 := hTp t₀ (le_trans (le_trans (le_max_right T_r T_p) (le_max_right 0 _)) ht₀)
      have hp1 := hTp t₁ (le_trans (le_trans (le_max_right T_r T_p) (le_max_right 0 _)) (le_trans ht₀ ht₀_le_t₁))
      rw [Real.dist_eq] at hp0 hp1
      nlinarith [hc_pos, hΔτ_pos, (abs_lt.mp hp0).1, (abs_lt.mp hp0).2, (abs_lt.mp hp1).1, (abs_lt.mp hp1).2]
  -- Helper: `u` eventually near `{ v ∈ U_crit | P_u v = L_p }`!
  let U_lvl : Set (Fin d → ℝ) := { v ∈ U_crit | P_u v = L_p }
  have hu_near_lvl : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∃ v ∈ U_lvl, ‖u t - v‖ < ε := by
    intro ε hε_pos
    -- Since `P_u '' U_crit` is finite, `min_{y ∈ P_u '' U_crit, y ≠ L_p} |y - L_p| > 0`!
    let Diffs : Set ℝ := { d_v | ∃ y ∈ P_u '' U_crit, y ≠ L_p ∧ d_v = |y - L_p| }
    have hDiffs_fin : Diffs.Finite := by
      have hsub : Diffs ⊆ (fun y => |y - L_p|) '' (P_u '' U_crit) := by
        rintro d_v ⟨y, hy, _, rfl⟩; exact ⟨y, hy, rfl⟩
      exact (hP_crit_fin.image _).subset hsub
    have hgap_lvl : ∃ η > 0, ∀ v ∈ U_crit, |P_u v - L_p| < η → P_u v = L_p := by
      rcases Diffs.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, one_pos, fun v hv _ => ?_⟩
        by_contra hne_l
        have hm : |P_u v - L_p| ∈ Diffs := ⟨P_u v, ⟨v, hv, rfl⟩, hne_l, rfl⟩
        rw [hemp] at hm; exact hm
      · obtain ⟨d_min, hd_mem, hd_min⟩ := hDiffs_fin.exists_minimalFor id Diffs hne
        obtain ⟨y, _, hy_ne, rfl⟩ := hd_mem
        refine ⟨|y - L_p|, abs_pos.mpr (sub_ne_zero.mpr hy_ne), fun v hv hlt => ?_⟩
        by_contra hne_l
        have hm : |P_u v - L_p| ∈ Diffs := ⟨P_u v, ⟨v, hv, rfl⟩, hne_l, rfl⟩
        exact absurd (hd_min hm (le_of_lt hlt)) (not_le_of_gt hlt)
    obtain ⟨η, hη_pos, hη_lvl⟩ := hgap_lvl
    -- Uniform continuity of `P_u` on compact `Sd`!
    obtain ⟨δ_uc, hδ_uc, huc⟩ := Metric.uniformContinuousOn_iff.mp (hSd_comp.uniformContinuousOn_of_continuous hPu_cont.continuousOn)
      (η / 2) (half_pos hη_pos)
    obtain ⟨T₁, hT₁_nn, hnear1⟩ := hu_near_crit (min ε δ_uc) (lt_min hε_pos hδ_uc)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hp_lim (η / 2) (half_pos hη_pos)
    refine ⟨max T₁ T₂, le_trans hT₁_nn (le_max_left _ _), fun t ht => ?_⟩
    obtain ⟨v, hv_mem, hv_near⟩ := hnear1 t (le_trans (le_max_left _ _) ht)
    have ht_nn : 0 ≤ t := le_trans hT₁_nn (le_trans (le_max_left _ _) ht)
    have huc_v := huc (u t) (hu_unit t ht_nn) v hv_mem.1 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (min_le_right _ _))
    have hp_t := hT₂ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq] at huc_v hp_t
    have hPv_eq : P_u v = L_p := hη_lvl v hv_mem (by
      have htri := abs_add_le (P_u v - P_u (u t)) (P_u (u t) - L_p)
      rw [sub_add_sub_cancel, abs_sub_comm (P_u v) (P_u (u t))] at htri; linarith)
    exact ⟨v, ⟨hv_mem, hPv_eq⟩, lt_of_lt_of_le hv_near (min_le_left _ _)⟩
  -- Step 4: Case split on `0 < L_p` vs `L_p = 0`!
  rcases lt_or_eq_of_le hLp_nn with hLp_pos | hLp_zero
  · -- Case 1: `0 < L_p` → `U_lvl` is FINITE → connectedness gives convergence to a SINGLE `u* ∈ U_lvl`!
    left
    have hU_lvl_fin : U_lvl.Finite := by
      have hsub : U_lvl ⊆ (fun z => R.B *ᵥ z) '' { z | IsEllipsoidCritQ p M z ∧ quadricCubicP p z ≠ 0 } := by
        rintro v ⟨⟨_, hcrit⟩, hPv⟩
        refine ⟨R.Binv *ᵥ v, ⟨hcrit, by dsimp only [P_u] at hPv; linarith⟩, ?_⟩
        dsimp only; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]
      exact ((crit_nz_finite p B.hM).image _).subset hsub
    -- Pairwise separation of finite set `U_lvl`:
    have hsep : ∃ δ_sep > 0, ∀ v₁ ∈ U_lvl, ∀ v₂ ∈ U_lvl, v₁ ≠ v₂ → 3 * δ_sep ≤ ‖v₁ - v₂‖ := by
      let P_set : Set ℝ := { dv | ∃ v₁ ∈ U_lvl, ∃ v₂ ∈ U_lvl, v₁ ≠ v₂ ∧ dv = ‖v₁ - v₂‖ }
      have hP_fin : P_set.Finite :=
        ((hU_lvl_fin.prod hU_lvl_fin).image (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ‖q.1 - q.2‖)).subset
          (by rintro dv ⟨v₁, hv₁, v₂, hv₂, _, rfl⟩; exact ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, rfl⟩)
      rcases P_set.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, one_pos, fun v₁ hv₁ v₂ hv₂ hne' => ?_⟩
        have hm : ‖v₁ - v₂‖ ∈ P_set := ⟨v₁, hv₁, v₂, hv₂, hne', rfl⟩
        rw [hemp] at hm; exact hm.elim
      · obtain ⟨d_min, hd_mem, hd_min⟩ := hP_fin.exists_minimalFor id P_set hne
        obtain ⟨v₁, _, v₂, _, hv_ne, rfl⟩ := hd_mem
        have hd_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
        refine ⟨‖v₁ - v₂‖ / 3, by linarith, fun w₁ hw₁ w₂ hw₂ hne' => ?_⟩
        have hle : ‖v₁ - v₂‖ ≤ ‖w₁ - w₂‖ := by
          by_contra hlt; push Not at hlt
          exact absurd (hd_min ⟨w₁, hw₁, w₂, hw₂, hne', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)
        linarith
    obtain ⟨δ_sep, hδ_sep, hsep_le⟩ := hsep
    obtain ⟨T_sep, hT_sep_nn, hnear_sep⟩ := hu_near_lvl δ_sep hδ_sep
    obtain ⟨u_star, hu_star_mem, hu_T_near⟩ := hnear_sep T_sep le_rfl
    have hu_stay : ∀ t ≥ T_sep, ‖u t - u_star‖ < δ_sep := by
      let u_ext : ℝ → Fin d → ℝ := fun t => u (max t 0)
      have hu_contOn : ContinuousOn u (Ici 0) := fun s hs => (hu_d s hs).choose_spec.1.continuousAt.continuousWithinAt
      have hu_ext_cont : Continuous u_ext :=
        hu_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
      let U₁ : Set ℝ := u_ext ⁻¹' ball u_star δ_sep
      let U₂ : Set ℝ := ⋃ v ∈ U_lvl \ {u_star}, u_ext ⁻¹' ball v δ_sep
      have hU₁_open : IsOpen U₁ := isOpen_ball.preimage hu_ext_cont
      have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ => isOpen_ball.preimage hu_ext_cont
      have hcov : Ici T_sep ⊆ U₁ ∪ U₂ := fun t ht => by
        have ht_nn : 0 ≤ t := le_trans hT_sep_nn ht
        obtain ⟨v, hv_mem, hv_near⟩ := hnear_sep t ht
        by_cases hvu : v = u_star
        · left; subst hvu
          simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near
        · right; rw [Set.mem_iUnion₂]
          exact ⟨v, ⟨hv_mem, hvu⟩, by simpa only [u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near⟩
      have hdisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]; intro t ht1 ht2
        rw [Set.mem_iUnion₂] at ht2; obtain ⟨v, ⟨hv_mem, hvu⟩, ht2⟩ := ht2
        have h1 : ‖u_ext t - u_star‖ < δ_sep := by simpa only [U₁, mem_preimage, Metric.mem_ball, dist_eq_norm] using ht1
        have h2 : ‖u_ext t - v‖ < δ_sep := by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using ht2
        have hsep_v := hsep_le u_star hu_star_mem v hv_mem (Ne.symm hvu)
        have htri : ‖u_star - v‖ ≤ ‖u_star - u_ext t‖ + ‖u_ext t - v‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (u_star - u_ext t) (u_ext t - v)
        rw [norm_sub_rev u_star (u_ext t)] at htri; linarith
      have h1_ne : (Ici T_sep ∩ U₁).Nonempty := ⟨T_sep, Set.self_mem_Ici,
        by simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left hT_sep_nn] using hu_T_near⟩
      intro t ht; rcases hcov ht with ht1 | ht2
      · simpa only [U₁, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left (le_trans hT_sep_nn ht)] using ht1
      · exfalso
        obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_Ici (a := T_sep) U₁ U₂ hU₁_open hU₂_open hcov h1_ne ⟨t, ht, ht2⟩
        exact Set.disjoint_left.mp hdisj hs1 hs2
    have hu_lim : Tendsto u atTop (nhds u_star) := by
      rw [Metric.tendsto_atTop]; intro ε hε_pos
      obtain ⟨T_ε, _, hnear_ε⟩ := hu_near_lvl (min ε δ_sep) (lt_min hε_pos hδ_sep)
      refine ⟨max T_sep T_ε, fun t ht => ?_⟩
      obtain ⟨v, hv_mem, hv_near⟩ := hnear_ε t (le_trans (le_max_right _ _) ht)
      have hstay := hu_stay t (le_trans (le_max_left _ _) ht)
      have hveq : v = u_star := by
        by_contra hne
        have hsep_v := hsep_le u_star hu_star_mem v hv_mem (Ne.symm hne)
        have htri : ‖u_star - v‖ ≤ ‖u_star - u t‖ + ‖u t - v‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (u_star - u t) (u t - v)
        rw [norm_sub_rev u_star (u t)] at htri; linarith [min_le_right ε δ_sep]
      subst hveq; rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (min_le_left ε δ_sep)
    refine ⟨R.Binv *ᵥ u_star, hu_star_mem.1.2, Or.inl (by have := hu_star_mem.2; dsimp only [P_u] at this; linarith), ?_, hr_lim⟩
    rw [mulVec_mulVec, R.hB_Binv, one_mulVec]; exact hu_lim
  · -- Case 2: `L_p = 0` → `U_lvl ⊆ {u_pos, u_neg} ∪ (R.B '' ZSet)` (3 pairwise-disjoint compact sets)!
    let u_pos : Fin d → ℝ := R.B *ᵥ poleVec M 1
    let u_neg : Fin d → ℝ := R.B *ᵥ poleVec M (-1)
    let U_Z : Set (Fin d → ℝ) := (fun z => R.B *ᵥ z) '' ZSet p M
    have hUZ_comp : IsCompact U_Z :=
      (ZSet_isCompact p B.hM.1).image (continuous_mulVec R.B)
    have hsep_3 : ∃ δ_sep > 0,
        3 * δ_sep ≤ ‖u_pos - u_neg‖ ∧
        (∀ z ∈ U_Z, 3 * δ_sep ≤ ‖u_pos - z‖ ∧ 3 * δ_sep ≤ ‖u_neg - z‖) := by
      have hm00 := M00_pos B.hM.1
      have hpos_ne_neg : u_pos ≠ u_neg := fun h => by
        have h1 := congr_arg (R.Binv *ᵥ ·) h
        simp only [u_pos, u_neg, mulVec_mulVec, R.hBinv_B, one_mulVec] at h1
        have h0 := congr_fun h1 ⟨0, by omega⟩
        simp only [poleVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
        have hsp : 0 < Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := Real.sqrt_pos.mpr hm00
        have hneg : -1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) = -(1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) := by ring
        rw [hneg] at h0
        have : 1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) = 0 := by linarith
        exact div_ne_zero one_ne_zero (ne_of_gt hsp) this
      have hnotin : ∀ sgn : ℝ, sgn ^ 2 = 1 → R.B *ᵥ poleVec M sgn ∉ U_Z := fun sgn hsgn ⟨z, hz, heq⟩ => by
        have h1 := congr_arg (R.Binv *ᵥ ·) heq
        simp only [mulVec_mulVec, R.hBinv_B, one_mulVec] at h1
        have h0 := congr_fun h1 ⟨0, by omega⟩
        rw [hz.2.1] at h0
        simp only [poleVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
        have hsp : 0 < Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := Real.sqrt_pos.mpr hm00
        have hs0 : sgn = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right (ne_of_gt hsp)
        rw [hs0] at hsgn; norm_num at hsgn
      have hdist_Z : ∀ u₀, u₀ ∉ U_Z → ∃ δ₀ > 0, ∀ z ∈ U_Z, δ₀ ≤ ‖u₀ - z‖ := fun u₀ hu₀ => by
        rcases U_Z.eq_empty_or_nonempty with hemp | hne
        · exact ⟨1, one_pos, fun z hz => by rw [hemp] at hz; exact hz.elim⟩
        · obtain ⟨z_min, hz_mem, hz_min⟩ := hUZ_comp.exists_isMinOn hne
            (continuous_norm.comp (continuous_const.sub continuous_id)).continuousOn
          have hpos : 0 < ‖u₀ - z_min‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hu₀ (h ▸ hz_mem))
          exact ⟨‖u₀ - z_min‖, hpos, fun z hz => hz_min hz⟩
      obtain ⟨δ₁, hδ₁, h1⟩ := hdist_Z u_pos (hnotin 1 (by norm_num))
      obtain ⟨δ₂, hδ₂, h2⟩ := hdist_Z u_neg (hnotin (-1) (by norm_num))
      let δ_s := min (‖u_pos - u_neg‖ / 3) (min (δ₁ / 3) (δ₂ / 3))
      have hδs_pos : 0 < δ_s := lt_min (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpos_ne_neg)) (by norm_num))
        (lt_min (by linarith) (by linarith))
      refine ⟨δ_s, hδs_pos, by linarith [min_le_left (‖u_pos - u_neg‖ / 3) (min (δ₁ / 3) (δ₂ / 3))], fun z hz => ?_⟩
      constructor
      · have hle1 : δ_s ≤ δ₁ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [h1 z hz]
      · have hle2 : δ_s ≤ δ₂ / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [h2 z hz]
    obtain ⟨δ_sep, hδ_sep, hsep_pn, hsep_Z⟩ := hsep_3
    have hUlvl_sub : U_lvl ⊆ {u_pos} ∪ {u_neg} ∪ U_Z := by
      intro v ⟨⟨_, hcrit⟩, hPv⟩
      rw [← hLp_zero] at hPv
      rcases crit_zero_classification p B.hM.1 hcrit hPv with h1 | h2 | h3
      · left; left; show v = u_pos
        have := congr_arg (R.B *ᵥ ·) h1; simpa [u_pos, mulVec_mulVec, R.hB_Binv] using this
      · left; right; show v = u_neg
        have := congr_arg (R.B *ᵥ ·) h2; simpa [u_neg, mulVec_mulVec, R.hB_Binv] using this
      · right; exact ⟨R.Binv *ᵥ v, h3, by dsimp only; rw [mulVec_mulVec, R.hB_Binv, one_mulVec]⟩
    -- Connectedness of `Ici T_sep` locks `u(t)` permanently into ONE of the 3 open neighborhoods!
    obtain ⟨T_sep, hT_sep_nn, hnear_sep⟩ := hu_near_lvl δ_sep hδ_sep
    obtain ⟨v₀, hv₀_lvl, hv₀_near⟩ := hnear_sep T_sep le_rfl
    let u_ext : ℝ → Fin d → ℝ := fun t => u (max t 0)
    have hu_contOn : ContinuousOn u (Ici 0) := fun s hs => (hu_d s hs).choose_spec.1.continuousAt.continuousWithinAt
    have hu_ext_cont : Continuous u_ext :=
      hu_contOn.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    let N_pos : Set ℝ := u_ext ⁻¹' ball u_pos δ_sep
    let N_neg : Set ℝ := u_ext ⁻¹' ball u_neg δ_sep
    let N_Z : Set ℝ := ⋃ z ∈ U_Z, u_ext ⁻¹' ball z δ_sep
    have hNp_open : IsOpen N_pos := isOpen_ball.preimage hu_ext_cont
    have hNn_open : IsOpen N_neg := isOpen_ball.preimage hu_ext_cont
    have hNZ_open : IsOpen N_Z := isOpen_biUnion fun _ _ => isOpen_ball.preimage hu_ext_cont
    have hcov3 : Ici T_sep ⊆ N_pos ∪ N_neg ∪ N_Z := fun t ht => by
      have ht_nn : 0 ≤ t := le_trans hT_sep_nn ht
      obtain ⟨v, hv_lvl, hv_near⟩ := hnear_sep t ht
      rcases hUlvl_sub hv_lvl with (rfl | rfl) | hvZ
      · left; left; simpa only [N_pos, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near
      · left; right; simpa only [N_neg, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near
      · right; rw [Set.mem_iUnion₂]
        exact ⟨v, hvZ, by simpa only [u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left ht_nn] using hv_near⟩
    have hd_pn : Disjoint N_pos N_neg := by
      rw [Set.disjoint_left]; intro t h1 h2
      have d1 : ‖u_ext t - u_pos‖ < δ_sep := by simpa only [N_pos, mem_preimage, Metric.mem_ball, dist_eq_norm] using h1
      have d2 : ‖u_ext t - u_neg‖ < δ_sep := by simpa only [N_neg, mem_preimage, Metric.mem_ball, dist_eq_norm] using h2
      have htri : ‖u_pos - u_neg‖ ≤ ‖u_pos - u_ext t‖ + ‖u_ext t - u_neg‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u_ext t) (u_ext t - u_neg)
      rw [norm_sub_rev u_pos (u_ext t)] at htri; linarith
    have hd_pZ : Disjoint N_pos N_Z := by
      rw [Set.disjoint_left]; intro t h1 h2
      rw [Set.mem_iUnion₂] at h2; obtain ⟨z, hz, h2⟩ := h2
      have d1 : ‖u_ext t - u_pos‖ < δ_sep := by simpa only [N_pos, mem_preimage, Metric.mem_ball, dist_eq_norm] using h1
      have d2 : ‖u_ext t - z‖ < δ_sep := by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using h2
      have htri : ‖u_pos - z‖ ≤ ‖u_pos - u_ext t‖ + ‖u_ext t - z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u_ext t) (u_ext t - z)
      rw [norm_sub_rev u_pos (u_ext t)] at htri; linarith [(hsep_Z z hz).1]
    have hd_nZ : Disjoint N_neg N_Z := by
      rw [Set.disjoint_left]; intro t h1 h2
      rw [Set.mem_iUnion₂] at h2; obtain ⟨z, hz, h2⟩ := h2
      have d1 : ‖u_ext t - u_neg‖ < δ_sep := by simpa only [N_neg, mem_preimage, Metric.mem_ball, dist_eq_norm] using h1
      have d2 : ‖u_ext t - z‖ < δ_sep := by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using h2
      have htri : ‖u_neg - z‖ ≤ ‖u_neg - u_ext t‖ + ‖u_ext t - z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u_neg - u_ext t) (u_ext t - z)
      rw [norm_sub_rev u_neg (u_ext t)] at htri; linarith [(hsep_Z z hz).2]
    rcases hUlvl_sub hv₀_lvl with (rfl | rfl) | hv₀Z
    · -- Locked in `N_pos` → `u(t) → u_pos`!
      left
      have hstay : ∀ t ≥ T_sep, ‖u t - u_pos‖ < δ_sep := fun t ht => by
        have h1_ne : (Ici T_sep ∩ N_pos).Nonempty := ⟨T_sep, Set.self_mem_Ici,
          by simpa only [N_pos, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left hT_sep_nn] using hv₀_near⟩
        have hcov' : Ici T_sep ⊆ N_pos ∪ (N_neg ∪ N_Z) := fun s hs => by
          rcases hcov3 hs with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
        rcases hcov' ht with h1 | h2
        · simpa only [N_pos, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left (le_trans hT_sep_nn ht)] using h1
        · exfalso
          obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_Ici (a := T_sep) N_pos (N_neg ∪ N_Z) hNp_open (hNn_open.union hNZ_open) hcov' h1_ne ⟨t, ht, h2⟩
          rcases hs2 with h | h; exact Set.disjoint_left.mp hd_pn hs1 h; exact Set.disjoint_left.mp hd_pZ hs1 h
      have hu_lim : Tendsto u atTop (nhds u_pos) := by
        rw [Metric.tendsto_atTop]; intro ε hε_pos
        obtain ⟨T_ε, _, hnear_ε⟩ := hu_near_lvl (min ε δ_sep) (lt_min hε_pos hδ_sep)
        refine ⟨max T_sep T_ε, fun t ht => ?_⟩
        obtain ⟨v, hv_lvl, hv_near⟩ := hnear_ε t (le_trans (le_max_right _ _) ht)
        have hst := hstay t (le_trans (le_max_left _ _) ht)
        have hveq : v = u_pos := by
          rcases hUlvl_sub hv_lvl with (rfl | rfl) | hvZ
          · rfl
          · exfalso
            have htri : ‖u_pos - u_neg‖ ≤ ‖u_pos - u t‖ + ‖u t - u_neg‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u t) (u t - u_neg)
            rw [norm_sub_rev u_pos (u t)] at htri; linarith [min_le_right ε δ_sep]
          · exfalso
            have htri : ‖u_pos - v‖ ≤ ‖u_pos - u t‖ + ‖u t - v‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u t) (u t - v)
            rw [norm_sub_rev u_pos (u t)] at htri; linarith [min_le_right ε δ_sep, (hsep_Z v hvZ).1]
        subst hveq; rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (min_le_left ε δ_sep)
      have hcrit_pos : IsEllipsoidCritQ p M (poleVec M 1) := by
        have h := hv₀_lvl.1.2
        have heq : R.Binv *ᵥ u_pos = poleVec M 1 := by dsimp only [u_pos]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
        rwa [heq] at h
      exact ⟨poleVec M 1, hcrit_pos, Or.inr (Or.inl rfl), hu_lim, hr_lim⟩
    · -- Locked in `N_neg` → `u(t) → u_neg`!
      left
      have hstay : ∀ t ≥ T_sep, ‖u t - u_neg‖ < δ_sep := fun t ht => by
        have h1_ne : (Ici T_sep ∩ N_neg).Nonempty := ⟨T_sep, Set.self_mem_Ici,
          by simpa only [N_neg, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left hT_sep_nn] using hv₀_near⟩
        have hcov' : Ici T_sep ⊆ N_neg ∪ (N_pos ∪ N_Z) := fun s hs => by
          rcases hcov3 hs with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
        rcases hcov' ht with h1 | h2
        · simpa only [N_neg, u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left (le_trans hT_sep_nn ht)] using h1
        · exfalso
          obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_Ici (a := T_sep) N_neg (N_pos ∪ N_Z) hNn_open (hNp_open.union hNZ_open) hcov' h1_ne ⟨t, ht, h2⟩
          rcases hs2 with h | h; exact Set.disjoint_left.mp hd_pn h hs1; exact Set.disjoint_left.mp hd_nZ hs1 h
      have hu_lim : Tendsto u atTop (nhds u_neg) := by
        rw [Metric.tendsto_atTop]; intro ε hε_pos
        obtain ⟨T_ε, _, hnear_ε⟩ := hu_near_lvl (min ε δ_sep) (lt_min hε_pos hδ_sep)
        refine ⟨max T_sep T_ε, fun t ht => ?_⟩
        obtain ⟨v, hv_lvl, hv_near⟩ := hnear_ε t (le_trans (le_max_right _ _) ht)
        have hst := hstay t (le_trans (le_max_left _ _) ht)
        have hveq : v = u_neg := by
          rcases hUlvl_sub hv_lvl with (rfl | rfl) | hvZ
          · exfalso
            have htri : ‖u_pos - u_neg‖ ≤ ‖u_pos - u t‖ + ‖u t - u_neg‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u t) (u t - u_neg)
            rw [norm_sub_rev u_pos (u t)] at htri; linarith [min_le_right ε δ_sep]
          · rfl
          · exfalso
            have htri : ‖u_neg - v‖ ≤ ‖u_neg - u t‖ + ‖u t - v‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (u_neg - u t) (u t - v)
            rw [norm_sub_rev u_neg (u t)] at htri; linarith [min_le_right ε δ_sep, (hsep_Z v hvZ).2]
        subst hveq; rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (min_le_left ε δ_sep)
      have hcrit_neg : IsEllipsoidCritQ p M (poleVec M (-1)) := by
        have h := hv₀_lvl.1.2
        have heq : R.Binv *ᵥ u_neg = poleVec M (-1) := by dsimp only [u_neg]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
        rwa [heq] at h
      exact ⟨poleVec M (-1), hcrit_neg, Or.inr (Or.inr rfl), hu_lim, hr_lim⟩
    · -- Locked in `N_Z` → `dist(u(t), U_Z) → 0`, hence `|ω(t) 0| → 0` and `|Q(ω(t))| → 0`!
      right
      have hstay_Z : ∀ t ≥ T_sep, ∃ z ∈ U_Z, ‖u t - z‖ < δ_sep := fun t ht => by
        have h1_ne : (Ici T_sep ∩ N_Z).Nonempty := ⟨T_sep, Set.self_mem_Ici, Set.mem_iUnion₂.mpr
          ⟨v₀, hv₀Z, by simpa only [u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left hT_sep_nn] using hv₀_near⟩⟩
        have hcov' : Ici T_sep ⊆ N_Z ∪ (N_pos ∪ N_neg) := fun s hs => by
          rcases hcov3 hs with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
        rcases hcov' ht with h1 | h2
        · rw [Set.mem_iUnion₂] at h1; obtain ⟨z, hz, h1⟩ := h1
          exact ⟨z, hz, by simpa only [u_ext, mem_preimage, Metric.mem_ball, dist_eq_norm, max_eq_left (le_trans hT_sep_nn ht)] using h1⟩
        · exfalso
          obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_Ici (a := T_sep) N_Z (N_pos ∪ N_neg) hNZ_open (hNp_open.union hNn_open) hcov' h1_ne ⟨t, ht, h2⟩
          rcases hs2 with h | h; exact Set.disjoint_left.mp hd_pZ h hs1; exact Set.disjoint_left.mp hd_nZ h hs1
      intro δ hδ_pos
      -- Continuity of `v ↦ (R.Binv *ᵥ v) 0` and `v ↦ quadForm p (R.Binv *ᵥ v)` on compact `Sd`!
      have hs_uc := Metric.uniformContinuousOn_iff.mp (hSd_comp.uniformContinuousOn_of_continuous
        ((continuous_apply (⟨0, by omega⟩ : Fin d)).comp (continuous_mulVec R.Binv)).continuousOn) δ hδ_pos
      have hQ_uc := Metric.uniformContinuousOn_iff.mp (hSd_comp.uniformContinuousOn_of_continuous
        ((continuous_finset_sum Finset.univ
          (f := fun (i : Fin (k₀ + k₂)) (v : Fin d → ℝ) => p.qCoeff i * (v ⟨1 + i.val, by omega⟩) ^ 2)
          fun i _ => continuous_const.mul ((continuous_apply (⟨1 + i.val, by omega⟩ : Fin d)).pow 2)).comp
          (continuous_mulVec R.Binv)).continuousOn) δ hδ_pos
      obtain ⟨η₁, hη₁, huc₁⟩ := hs_uc
      obtain ⟨η₂, hη₂, huc₂⟩ := hQ_uc
      let ε_u := min δ_sep (min η₁ η₂)
      have hεu_pos : 0 < ε_u := lt_min hδ_sep (lt_min hη₁ hη₂)
      obtain ⟨T_ε, hT_ε_nn, hnear_ε⟩ := hu_near_lvl ε_u hεu_pos
      obtain ⟨T_r, hTr⟩ := Metric.tendsto_atTop.mp hr_lim δ hδ_pos
      let T_fin := max T_sep (max T_ε T_r)
      refine ⟨T_fin, le_trans hT_sep_nn (le_max_left _ _), fun t ht => ?_⟩
      have ht_nn : 0 ≤ t := le_trans hT_sep_nn (le_trans (le_max_left _ _) ht)
      have hr_small : r t < δ := by
        have h := hTr t (le_trans (le_trans (le_max_right T_ε T_r) (le_max_right T_sep _)) ht)
        simpa [Real.dist_eq, abs_of_pos (hr_pos t ht_nn)] using h
      obtain ⟨v, hv_lvl, hv_near⟩ := hnear_ε t (le_trans (le_trans (le_max_left T_ε T_r) (le_max_right T_sep _)) ht)
      obtain ⟨z_st, hz_st, hst⟩ := hstay_Z t (le_trans (le_max_left _ _) ht)
      have hv_Z : v ∈ U_Z := by
        rcases hUlvl_sub hv_lvl with (rfl | rfl) | hvZ
        · exfalso
          have htri : ‖u_pos - z_st‖ ≤ ‖u_pos - u t‖ + ‖u t - z_st‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (u_pos - u t) (u t - z_st)
          rw [norm_sub_rev u_pos (u t)] at htri
          linarith [min_le_left δ_sep (min η₁ η₂), (hsep_Z z_st hz_st).1]
        · exfalso
          have htri : ‖u_neg - z_st‖ ≤ ‖u_neg - u t‖ + ‖u t - z_st‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (u_neg - u t) (u t - z_st)
          rw [norm_sub_rev u_neg (u t)] at htri
          linarith [min_le_left δ_sep (min η₁ η₂), (hsep_Z z_st hz_st).2]
        · exact hvZ
      obtain ⟨ω_v, hωv_Z, rfl⟩ := hv_Z
      have hv_unit : dotProduct (R.B *ᵥ ω_v) (R.B *ᵥ ω_v) = 1 := by rw [R.dot_B, hωv_Z.1]
      have hBiB : R.Binv *ᵥ (R.B *ᵥ ω_v) = ω_v := by rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
      have h1 := huc₁ (u t) (hu_unit t ht_nn) (R.B *ᵥ ω_v) hv_unit
        (by rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h2 := huc₂ (u t) (hu_unit t ht_nn) (R.B *ᵥ ω_v) hv_unit
        (by rw [dist_eq_norm]; exact lt_of_lt_of_le hv_near (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hBiB, hωv_Z.2.1, sub_zero] at h1
      rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hBiB] at h2
      change |quadForm p (ω t) - quadForm p ω_v| < δ at h2
      rw [hωv_Z.2.2, sub_zero] at h2
      exact ⟨hr_small, h1, h2⟩

/-! ### Part 4: Isolated Critical Direction Orthographic Chart & Cone Exclusion -/

/-- Extract the tail `Fin (d - 1) → ℝ` of a `Fin d → ℝ` vector (`d = 1 + k₀ + k₂`). -/
def vecTail {k₀ k₂ : ℕ} (q : Fin (1 + k₀ + k₂) → ℝ) : Fin (1 + k₀ + k₂ - 1) → ℝ :=
  fun i => q ⟨1 + i.val, by omega⟩

/-- Assemble `(r, s)` into `Fin (1 + k₀ + k₂) → ℝ`. -/
def vecCons {k₀ k₂ : ℕ} (r : ℝ) (s : Fin (1 + k₀ + k₂ - 1) → ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  fun j => if h : j.val = 0 then r else s ⟨j.val - 1, by omega⟩

/-- Blow-down map `q = (r, κ s) ↦ r • (Binv *ᵥ sphereChartGen u* F s)` on `Fin (1 + k₀ + k₂) → ℝ`. -/
noncomputable def blowDownGen {k₀ k₂ : ℕ}
    (Binv : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (u_star : Fin (1 + k₀ + k₂) → ℝ) (F : TangentFrame u_star)
    (κ : ℝ) (q : Fin (1 + k₀ + k₂) → ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  q ⟨0, by omega⟩ • (Binv *ᵥ sphereChartGen u_star F ((1 / κ) • vecTail q))

/-- Rescaled chart vector field on `Fin (1 + k₀ + k₂) → ℝ` around `u*`. -/
noncomputable def chartFieldGen {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F_vf : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F_vf)
    (u_star : Fin (1 + k₀ + k₂) → ℝ) (TF : TangentFrame u_star)
    (κ : ℝ) (q : Fin (1 + k₀ + k₂) → ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  let R := mkSPDRoot B.hM.1
  let r := q ⟨0, by omega⟩
  let s := (1 / κ) • vecTail q
  let D := Real.sqrt (1 + dotProduct s s)
  let u := sphereChartGen u_star TF s
  let ω := R.Binv *ᵥ u
  let g := -R.Binv *ᵥ gradQuadricCubicP p ω + r • (R.B *ᵥ B.rem (max r 0) ω)
  vecCons (r * dotProduct u g)
    ((κ * D) • (TF.Eᵀ *ᵥ g - dotProduct g u_star • s))

/-- Block-diagonal symmetric linearization matrix `A_chart` at a critical direction `ω*`. -/
noncomputable def critLinMatGen {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    (ω_star u_star : Fin (1 + k₀ + k₂) → ℝ) (TF : TangentFrame u_star) :
    Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ :=
  let R := mkSPDRoot hM
  let P0 := quadricCubicP p ω_star
  let A_ang : Matrix (Fin (1 + k₀ + k₂ - 1)) (Fin (1 + k₀ + k₂ - 1)) ℝ :=
    TF.Eᵀ * ((3 * P0) • (1 : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) -
      R.Binv * hessQuadricCubicP p ω_star * R.Binv) * TF.E
  fun i j =>
    if hi : i.val = 0 then
      if hj : j.val = 0 then -3 * P0 else 0
    else
      if hj : j.val = 0 then 0 else A_ang ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

lemma critLinMatGen_isSymm {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M)
    (ω_star u_star : Fin (1 + k₀ + k₂) → ℝ) (TF : TangentFrame u_star) :
    (critLinMatGen p hM ω_star u_star TF).IsSymm := by
  let R := mkSPDRoot hM
  let H := hessQuadricCubicP p ω_star
  have hBHB : (R.Binv * H * R.Binv).IsSymm := by
    show (R.Binv * H * R.Binv)ᵀ = R.Binv * H * R.Binv
    rw [Matrix.transpose_mul, Matrix.transpose_mul, R.hBinv_symm.eq, (hessQuadricCubicP_isSymm p ω_star).eq, Matrix.mul_assoc]
  have hmid : (((3 * quadricCubicP p ω_star) • (1 : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) -
      R.Binv * H * R.Binv)).IsSymm := by
    show _ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hBHB.eq]
  have hA_symm : (TF.Eᵀ * ((3 * quadricCubicP p ω_star) • (1 : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) -
      R.Binv * H * R.Binv) * TF.E).IsSymm := by
    show _ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hmid.eq, ← Matrix.mul_assoc]
  ext i j
  change critLinMatGen p hM ω_star u_star TF j i = critLinMatGen p hM ω_star u_star TF i j
  unfold critLinMatGen
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte]
    exact congr_fun (congr_fun hA_symm.eq ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩

set_option maxHeartbeats 800000 in
/-- Exact quadratic-increment identity `∇P(x + y) = ∇P(x) + H_P(x) y + ∇P(y)`! -/
lemma gradQuadricCubicP_add {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (x y : Fin (1 + k₀ + k₂) → ℝ) :
    gradQuadricCubicP p (x + y) =
      gradQuadricCubicP p x + hessQuadricCubicP p x *ᵥ y + gradQuadricCubicP p y := by
  let s0 : Finset (Fin (1 + k₀ + k₂)) := {⟨0, by omega⟩}
  let s1 : Finset (Fin (1 + k₀ + k₂)) :=
    Finset.univ.image (fun i : Fin (k₀ + k₂) => (⟨1 + i.val, by omega⟩ : Fin (1 + k₀ + k₂)))
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro j h0 h1
    simp only [s0, s1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨i, hi⟩ := h1; subst h0; have := congr_arg Fin.val hi; dsimp at this; omega
  have hunion : s0 ∪ s1 = Finset.univ := by
    ext j; simp only [s0, s1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, iff_true]
    by_cases hj : j.val = 0; · left; ext; exact hj
    · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
  ext j
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, by omega⟩ := by ext; exact hj
    rw [hj0]
    simp only [Pi.add_apply, gradQuadricCubicP, ↓reduceDIte, mulVec, dotProduct]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
    simp only [hessQuadricCubicP, ↓reduceDIte, zero_mul, zero_add]
    unfold quadForm; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : 1 + i.val ≠ 0 := by omega
    have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
    simp only [hne, ↓reduceDIte, hidx, Pi.add_apply]; ring
  · let i : Fin (k₀ + k₂) := ⟨j.val - 1, by omega⟩
    have hji : j = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
    rw [hji]
    have hne : 1 + i.val ≠ 0 := by omega
    have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
    simp only [Pi.add_apply, gradQuadricCubicP, hne, ↓reduceDIte, hidx, mulVec, dotProduct]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
    have ht0 : hessQuadricCubicP p x ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ * y ⟨0, by omega⟩ =
        2 * p.qCoeff i * x ⟨1 + i.val, by omega⟩ * y ⟨0, by omega⟩ := by
      simp [hessQuadricCubicP, hne, hidx]
    have hts : ∑ k : Fin (k₀ + k₂),
        hessQuadricCubicP p x ⟨1 + i.val, by omega⟩ ⟨1 + k.val, by omega⟩ * y ⟨1 + k.val, by omega⟩ =
        2 * x ⟨0, by omega⟩ * p.qCoeff i * y ⟨1 + i.val, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [hessQuadricCubicP, hne, hidx]
      · intro k _ hki
        have hnek : (⟨1 + i.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ ⟨1 + k.val, by omega⟩ := fun h =>
          hki (by ext; have := congr_arg Fin.val h; dsimp at this; omega)
        simp [hessQuadricCubicP, hne, show 1 + k.val ≠ 0 by omega, hnek]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [ht0, hts]; ring

/-- Quadratic Lipschitz bound for `gradQuadricCubicP p`:
`‖∇P(v₁) - ∇P(v₂)‖ ≤ C_g * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖`! -/
lemma gradQuadricCubicP_lip_quad {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (v₁ v₂ : Fin (1 + k₀ + k₂) → ℝ) :
    ‖gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂‖ ≤
      (2 * (∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1)) * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
  let MQ : ℝ := ∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j; simp only [Pi.sub_apply, Real.norm_eq_abs, gradQuadricCubicP]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte]
    unfold quadForm; rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin (k₀ + k₂), (p.qCoeff i * v₁ ⟨1 + i.val, by omega⟩ ^ 2 - p.qCoeff i * v₂ ⟨1 + i.val, by omega⟩ ^ 2)|
        ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i * (v₁ ⟨1 + i.val, by omega⟩ + v₂ ⟨1 + i.val, by omega⟩) *
            (v₁ ⟨1 + i.val, by omega⟩ - v₂ ⟨1 + i.val, by omega⟩)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => le_of_eq ?_)
          congr 1; ring
      _ ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |v₁ ⟨1 + i.val, by omega⟩ + v₂ ⟨1 + i.val, by omega⟩| ≤ ‖v₁‖ + ‖v₂‖ :=
            le_trans (abs_add_le _ _) (add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₁ _)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₂ _))
          have h2 : |v₁ ⟨1 + i.val, by omega⟩ - v₂ ⟨1 + i.val, by omega⟩| ≤ ‖v₁ - v₂‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _) (by positivity)
      _ = (∑ i : Fin (k₀ + k₂), |p.qCoeff i|) * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 2 * MQ * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
          have hnn : 0 ≤ (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by positivity
          have hsum_le : ∑ i : Fin (k₀ + k₂), |p.qCoeff i| ≤ 2 * MQ := by
            have h0 : 0 ≤ ∑ i : Fin (k₀ + k₂), |p.qCoeff i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            dsimp only [MQ]; linarith
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsum_le hnn
  · simp only [hj, ↓reduceDIte]
    have hq_le : |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ MQ := by
      have hle := Finset.single_le_sum (f := fun i => |p.qCoeff i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (⟨j.val - 1, by omega⟩ : Fin (k₀ + k₂)))
      dsimp only [MQ]; linarith
    have hrew : 2 * v₁ ⟨0, by omega⟩ * p.qCoeff ⟨j.val - 1, by omega⟩ * v₁ j -
        2 * v₂ ⟨0, by omega⟩ * p.qCoeff ⟨j.val - 1, by omega⟩ * v₂ j =
        2 * p.qCoeff ⟨j.val - 1, by omega⟩ *
          ((v₁ ⟨0, by omega⟩ - v₂ ⟨0, by omega⟩) * v₁ j + v₂ ⟨0, by omega⟩ * (v₁ j - v₂ j)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |(v₁ ⟨0, by omega⟩ - v₂ ⟨0, by omega⟩) * v₁ j + v₂ ⟨0, by omega⟩ * (v₁ j - v₂ j)| ≤
        (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
      have ha : |(v₁ ⟨0, by omega⟩ - v₂ ⟨0, by omega⟩) * v₁ j| ≤ ‖v₁ - v₂‖ * ‖v₁‖ := by
        rw [abs_mul]; exact mul_le_mul (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₁ _) (abs_nonneg _) (norm_nonneg _)
      have hb : |v₂ ⟨0, by omega⟩ * (v₁ j - v₂ j)| ≤ ‖v₂‖ * ‖v₁ - v₂‖ := by
        rw [abs_mul]; exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v₂ _)
          (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) _) (abs_nonneg _) (norm_nonneg _)
      linarith [abs_add_le ((v₁ ⟨0, by omega⟩ - v₂ ⟨0, by omega⟩) * v₁ j) (v₂ ⟨0, by omega⟩ * (v₁ j - v₂ j))]
    have h2 : 2 * |p.qCoeff ⟨j.val - 1, by omega⟩| ≤ 2 * MQ := by linarith
    have h3 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    linarith

set_option maxHeartbeats 1600000 in
/-- Local chart cone exclusion at ANY isolated critical direction `ω*` possessing a strictly
expanding tangent vector `w` (`wᵀ M ω* = 0`, `0 < wᵀ (3 P(ω*) M - H_P(ω*)) w`)! -/
theorem isolated_crit_blowDown_trapped_null {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F_vf : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F_vf) {ω_star : Fin (1 + k₀ + k₂) → ℝ}
    (hcrit : IsEllipsoidCritQ p M ω_star)
    (hexp : ∃ w : Fin (1 + k₀ + k₂) → ℝ, dotProduct w (M *ᵥ ω_star) = 0 ∧
      0 < dotProduct w (((3 * quadricCubicP p ω_star) • M - hessQuadricCubicP p ω_star) *ᵥ w)) :
    let R := mkSPDRoot B.hM.1
    let u_star := R.B *ᵥ ω_star
    ∃ (TF : TangentFrame u_star) (κ ρ : ℝ),
      0 < κ ∧ 0 < ρ ∧ κ * ρ < B.r₀ ∧
      volume (blowDownGen R.Binv u_star TF κ ''
        { q₀ ∈ ball (0 : Fin (1 + k₀ + k₂) → ℝ) (κ * ρ) |
          ∃ q : ℝ → Fin (1 + k₀ + k₂) → ℝ, q 0 = q₀ ∧
            (∀ τ ≥ 0, q τ ∈ ball (0 : Fin (1 + k₀ + k₂) → ℝ) (κ * ρ)) ∧
            (∀ τ ≥ 0, HasDerivAt q (chartFieldGen B u_star TF κ (q τ)) τ) }) = 0 := by
  intro R u_star
  let d : ℕ := 1 + k₀ + k₂
  have hu_unit : dotProduct u_star u_star = 1 := by dsimp only [u_star]; rw [R.dot_B, hcrit.1]
  obtain ⟨TF⟩ := exists_tangentFrame (d := d) (by omega) hu_unit
  let A := critLinMatGen p B.hM.1 ω_star u_star TF
  have hA_symm : A.IsSymm := critLinMatGen_isSymm p B.hM.1 ω_star u_star TF
  have hA_pos : ∃ z : Fin d → ℝ, 0 < dotProduct z (A *ᵥ z) := by
    obtain ⟨w, hw_orth, hw_pos⟩ := hexp
    let y : Fin d → ℝ := R.B *ᵥ w
    have hy_orth : dotProduct y u_star = 0 := by
      dsimp only [y, u_star]; rw [R.dot_B]; exact hw_orth
    let a : Fin (d - 1) → ℝ := TF.Eᵀ *ᵥ y
    have hy_eq : y = TF.E *ᵥ a := by
      have h := TF.hexpand y; rw [hy_orth, zero_smul, zero_add] at h; exact h
    have hw_eq : w = R.Binv *ᵥ (TF.E *ᵥ a) := by
      rw [← hy_eq]; dsimp only [y]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    refine ⟨vecCons 0 a, ?_⟩
    -- Evaluate `(vecCons 0 a) ⬝ᵥ (A *ᵥ vecCons 0 a)` = `w ⬝ᵥ ((3 P M - H) *ᵥ w)`!
    let A_ang : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      TF.Eᵀ * ((3 * quadricCubicP p ω_star) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        R.Binv * hessQuadricCubicP p ω_star * R.Binv) * TF.E
    have hdot_eq : dotProduct (vecCons 0 a) (A *ᵥ vecCons 0 a) = dotProduct a (A_ang *ᵥ a) := by
      let s0 : Finset (Fin d) := {⟨0, by omega⟩}
      let s1 : Finset (Fin d) := Finset.univ.image (fun i : Fin (d - 1) => (⟨1 + i.val, by omega⟩ : Fin d))
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]; intro j h0 h1
        simp only [s0, s1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
        obtain ⟨i, hi⟩ := h1; subst h0; have := congr_arg Fin.val hi; dsimp at this; omega
      have hunion : s0 ∪ s1 = Finset.univ := by
        ext j; simp only [s0, s1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, iff_true]
        by_cases hj : j.val = 0; · left; ext; exact hj
        · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
      unfold dotProduct; rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [vecCons, ↓reduceDIte, zero_mul, zero_add]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (d - 1)) = i := by ext; dsimp; omega
      simp only [hne, ↓reduceDIte, hidx]
      congr 1
      simp only [mulVec, dotProduct]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [vecCons, ↓reduceDIte, mul_zero, zero_add]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnej : 1 + j.val ≠ 0 := by omega
      have hidxj : (⟨1 + j.val - 1, by omega⟩ : Fin (d - 1)) = j := by ext; dsimp; omega
      simp only [A, critLinMatGen, R, hne, hnej, ↓reduceDIte, hidx, hidxj, A_ang]
    rw [hdot_eq]
    have hA_ang_eq : dotProduct a (A_ang *ᵥ a) =
        dotProduct w (((3 * quadricCubicP p ω_star) • M - hessQuadricCubicP p ω_star) *ᵥ w) := by
      dsimp only [A_ang]
      rw [← mulVec_mulVec, ← hy_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hy_eq]
      rw [sub_mulVec, smul_mat_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct y y = dotProduct w (M *ᵥ w) := by dsimp only [y]; rw [R.dot_B]
      have h2 : dotProduct y ((R.Binv * hessQuadricCubicP p ω_star * R.Binv) *ᵥ y) =
          dotProduct w (hessQuadricCubicP p ω_star *ᵥ w) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec,
          show R.Binv *ᵥ y = w by dsimp only [y]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]]
        rw [symm_bilin_comm R.hBinv_symm, dotProduct_comm,
          show R.Binv *ᵥ y = w by dsimp only [y]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]]
      rw [h1, h2, sub_mulVec, smul_mat_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hA_ang_eq]; exact hw_pos
  obtain ⟨δ_lip, hδ_lip_pos, hlocal_null⟩ := local_expanding_saddle_trapped_null hA_symm hA_pos
  -- Prove uniform Lipschitz remainder bound `‖chartFieldGen q₁ - chartFieldGen q₂ - A (q₁ - q₂)‖ ≤ C * (κ + ρ) * ‖q₁ - q₂‖`
  -- on `ball 0 (κ * ρ)` for all `0 < κ ≤ 1`, `0 < ρ ≤ 1/2`, `κ * ρ < B.r₀`!
  let MB : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.B i j| + 1
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  let ME : ℝ := ∑ i : Fin d, ∑ j : Fin (d - 1), |TF.E i j| + 1
  let MEt : ℝ := ∑ i : Fin (d - 1), ∑ j : Fin d, |TF.Eᵀ i j| + 1
  let MQ : ℝ := ∑ i : Fin (k₀ + k₂), |p.qCoeff i| + 1
  let MH : ℝ := ∑ i : Fin d, ∑ j : Fin d, |hessQuadricCubicP p ω_star i j| + 1
  let M_grad0 : ℝ := 2 * MQ * MBi ^ 2 + 1
  let M_Erem : ℝ := MB * B.M_rem + 1
  let L_u : ℝ := 2 * ((d : ℝ) + 1)
  let L_Erem : ℝ := MB * B.L_rem * (1 + L_u * MBi) + 1
  let L_g0 : ℝ := MBi * (MH * MBi + 2 * MQ * (2 * MBi) * MBi) + 1
  have hMErem_nn : 0 ≤ M_Erem := by have := B.hM_rem; positivity
  have hLErem_nn : 0 ≤ L_Erem := by have := B.hL_rem; positivity
  have hLg0_nn : 0 ≤ L_g0 := by dsimp only [L_g0, MBi, MH, MQ]; positivity
  have hrem_ex : ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ κ * ρ < B.r₀ ∧
      ∀ q₁ ∈ ball (0 : Fin d → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin d → ℝ) (κ * ρ),
        ‖chartFieldGen B u_star TF κ q₁ - chartFieldGen B u_star TF κ q₂ - A *ᵥ (q₁ - q₂)‖ ≤
          δ_lip * ‖q₁ - q₂‖ := by
    -- Helper bounds for ANY `κ ∈ (0, 1]`, `ρ ∈ (0, 1/2]` with `κ * ρ < B.r₀` and `q₁, q₂ ∈ ball 0 (κ * ρ)`:
    have hdiff_bound : ∃ C_all : ℝ, 0 < C_all ∧
        ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ 1 → 0 < ρ → ρ ≤ 1 / 2 → κ * ρ < B.r₀ →
          ∀ q₁ ∈ ball (0 : Fin d → ℝ) (κ * ρ), ∀ q₂ ∈ ball (0 : Fin d → ℝ) (κ * ρ),
            ‖chartFieldGen B u_star TF κ q₁ - chartFieldGen B u_star TF κ q₂ - A *ᵥ (q₁ - q₂)‖ ≤
              C_all * (κ + ρ) * ‖q₁ - q₂‖ := by
      -- Prove separately for component `0` (radial) and components `1 + k` (angular)!
      -- Let `D(s) = √(1 + s·s)`, `s_i = (1/κ) • vecTail q_i`, `u_i = sphereChartGen u* TF s_i`, `ω_i = Binv *ᵥ u_i`.
      -- Key algebraic facts at `s = 0`:
      -- (i) `u_i = (1/D_i) (u* + E s_i)`, `D_i - 1 = (s_i · s_i) / (D_i + 1)`, so `|D_i - 1| ≤ d ρ²` and `|D_1 - D_2| ≤ d ρ ‖s_1 - s_2‖`!
      -- (ii) `‖u_i - u* - E s_i‖ = |1/D_i - 1| ‖u* + E s_i‖ ≤ d ρ²`, and
      --      `‖(u_1 - u_2) - E (s_1 - s_2)‖ ≤ C₁ ρ ‖s_1 - s_2‖`!
      -- (iii) Since `gradQuadricCubicP p ω* = 3 P(ω*) M ω*`, we have `R.Binv *ᵥ gradQuadricCubicP p ω* = 3 P(ω*) u*`!
      -- (iv) Therefore `-R.Binv *ᵥ gradQuadricCubicP p ω_i = -3 P(ω*) u* - R.Binv *ᵥ (H_P(ω*) (ω_i - ω*)) - R.Binv *ᵥ gradQuadricCubicP p (ω_i - ω*)`!
      have hgrad_crit_u : R.Binv *ᵥ gradQuadricCubicP p ω_star = (3 * quadricCubicP p ω_star) • u_star := by
        have hBiM : R.Binv * (R.B * R.B) = R.Binv * M := congr_arg (R.Binv * ·) R.hB_sq
        rw [← Matrix.mul_assoc, R.hBinv_B, Matrix.one_mul] at hBiM
        rw [hcrit.2, mulVec_smul]; dsimp only [u_star]
        rw [mulVec_mulVec, ← hBiM]
      -- Explicit polynomial bound on `1/D` and `D`:
      have hD_lip : ∀ {ρ : ℝ} {s₁ s₂ : Fin (d - 1) → ℝ}, 0 < ρ → ρ ≤ 1 / 2 →
          ‖s₁‖ ≤ ρ → ‖s₂‖ ≤ ρ →
          let D₁ := Real.sqrt (1 + dotProduct s₁ s₁)
          let D₂ := Real.sqrt (1 + dotProduct s₂ s₂)
          1 ≤ D₁ ∧ D₁ ≤ (d : ℝ) + 1 ∧ |D₁ - 1| ≤ (d : ℝ) * ρ ^ 2 ∧
          |D₁ - D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ ∧
          |1 / D₁ - 1 / D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
        intro ρ s₁ s₂ hρ hρh hs₁ hs₂ D₁ D₂
        have hss1 : 0 ≤ dotProduct s₁ s₁ ∧ dotProduct s₁ s₁ ≤ (d : ℝ) * ρ ^ 2 := by
          refine ⟨by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ : Fin (d - 1) => fun _ => sq_nonneg _, ?_⟩
          have h1 : ∑ i : Fin (d - 1), (s₁ i) ^ 2 ≤ ((d - 1 : ℕ) : ℝ) * ‖s₁‖ ^ 2 := sum_sq_le_card_mul_norm_sq s₁
          have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
          have h3 : ‖s₁‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg s₁]
          simpa [dotProduct, sq] using le_trans h1 (mul_le_mul h2 h3 (sq_nonneg _) (Nat.cast_nonneg d))
        have hss2 : 0 ≤ dotProduct s₂ s₂ ∧ dotProduct s₂ s₂ ≤ (d : ℝ) * ρ ^ 2 := by
          refine ⟨by simpa [dotProduct, sq] using Finset.sum_nonneg fun _ : Fin (d - 1) => fun _ => sq_nonneg _, ?_⟩
          have h1 : ∑ i : Fin (d - 1), (s₂ i) ^ 2 ≤ ((d - 1 : ℕ) : ℝ) * ‖s₂‖ ^ 2 := sum_sq_le_card_mul_norm_sq s₂
          have h2 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
          have h3 : ‖s₂‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg s₂]
          simpa [dotProduct, sq] using le_trans h1 (mul_le_mul h2 h3 (sq_nonneg _) (Nat.cast_nonneg d))
        have hD1_ge : 1 ≤ D₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss1.1])
        have hD2_ge : 1 ≤ D₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss2.1])
        have hD1_le : D₁ ≤ (d : ℝ) + 1 := by
          have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ, hρh]
          have : 1 + dotProduct s₁ s₁ ≤ ((d : ℝ) + 1) ^ 2 := by
            nlinarith only [hss1.2, Nat.cast_nonneg (α := ℝ) d, hρ2]
          have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq (by positivity)] at this
        have hD1_sub : |D₁ - 1| ≤ (d : ℝ) * ρ ^ 2 := by
          rw [abs_of_nonneg (by linarith)]
          have hsq : (D₁ - 1) * (D₁ + 1) = dotProduct s₁ s₁ := by
            have := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₁ s₁ by linarith [hss1.1]); nlinarith
          nlinarith [hss1.2]
        have hD_diff : |D₁ - D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
          have hsq : |D₁ - D₂| * (D₁ + D₂) = |dotProduct s₁ s₁ - dotProduct s₂ s₂| := by
            rw [← abs_of_pos (show 0 < D₁ + D₂ by linarith), ← abs_mul]
            have h1 := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₁ s₁ by linarith [hss1.1])
            have h2 := Real.sq_sqrt (show 0 ≤ 1 + dotProduct s₂ s₂ by linarith [hss2.1])
            congr 1; nlinarith
          have hid : dotProduct s₁ s₁ - dotProduct s₂ s₂ = dotProduct (s₁ - s₂) (s₁ + s₂) := by
            rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm s₁ s₂]; ring
          have hdot : |dotProduct (s₁ - s₂) (s₁ + s₂)| ≤ 2 * (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
            have hcs := abs_dotProduct_le (s₁ - s₂) (s₁ + s₂)
            have hadd : ‖s₁ + s₂‖ ≤ 2 * ρ := le_trans (norm_add_le _ _) (by linarith)
            have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
            have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hd1 (norm_nonneg (s₁ - s₂))) hadd (norm_nonneg _) (by positivity)
            linarith
          rw [hid] at hsq; nlinarith [abs_nonneg (D₁ - D₂)]
        have hinv_diff : |1 / D₁ - 1 / D₂| ≤ (d : ℝ) * ρ * ‖s₁ - s₂‖ := by
          have hD1_pos : 0 < D₁ := by linarith only [hD1_ge]
          have hD2_pos : 0 < D₂ := by linarith only [hD2_ge]
          have hrew : 1 / D₁ - 1 / D₂ = -(D₁ - D₂) / (D₁ * D₂) := by
            field_simp [ne_of_gt hD1_pos, ne_of_gt hD2_pos]; ring
          rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hD1_pos hD2_pos)]
          have hle1 : |D₁ - D₂| / (D₁ * D₂) ≤ |D₁ - D₂| := by
            rw [div_le_iff₀ (mul_pos hD1_pos hD2_pos)]
            have h12 : 1 ≤ D₁ * D₂ := one_le_mul_of_one_le_of_one_le hD1_ge hD2_ge
            nlinarith only [h12, abs_nonneg (D₁ - D₂)]
          linarith only [hle1, hD_diff]
        exact ⟨hD1_ge, hD1_le, hD1_sub, hD_diff, hinv_diff⟩
      -- Explicit constants for radial & angular differences:
      let M_P0 : ℝ := 3 * |quadricCubicP p ω_star| + 1
      let C_u_nl : ℝ := (d : ℝ) * (1 + ME) + (d : ℝ) * ME + 1
      let C_g_nl : ℝ := MBi * (MH * MBi * C_u_nl + 2 * MQ * (2 * MBi * L_u) * (MBi * L_u)) + 1
      let C_0 : ℝ :=
        (d : ℝ) * (M_P0 * L_u + L_g0 * L_u + M_Erem) +
        (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + M_Erem + L_Erem)
      let C_1 : ℝ :=
        (d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0) +
        (d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) +
        (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) +
        (d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem) +
        ((d : ℝ) + 1) * (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)))
      refine ⟨C_0 + C_1 + 1, by have := B.hM_rem; have := B.hL_rem; positivity, ?_⟩
      intro κ ρ hκ_pos hκ_le1 hρ_pos hρ_half hκρ_lt q₁ hq₁ q₂ hq₂
      have hq1_n : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
      have hq2_n : ‖q₂‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₂
      let r₁ := q₁ ⟨0, by omega⟩; let r₂ := q₂ ⟨0, by omega⟩
      let s₁ := (1 / κ) • vecTail q₁; let s₂ := (1 / κ) • vecTail q₂
      have hr1_le : |r₁| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ _) (le_of_lt hq1_n)
      have hr2_le : |r₂| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ _) (le_of_lt hq2_n)
      have hdr_le : |r₁ - r₂| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
      have hs1_le : ‖s₁‖ ≤ ρ := by
        rw [pi_norm_le_iff_of_nonneg (le_of_lt hρ_pos)]; intro i
        simp only [s₁, vecTail, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hκ_pos)]
        have hi : |q₁ ⟨1 + i.val, by omega⟩| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ _) (le_of_lt hq1_n)
        calc 1 / κ * |q₁ ⟨1 + i.val, by omega⟩| ≤ 1 / κ * (κ * ρ) := mul_le_mul_of_nonneg_left hi (by positivity)
          _ = ρ := by field_simp [ne_of_gt hκ_pos]
      have hs2_le : ‖s₂‖ ≤ ρ := by
        rw [pi_norm_le_iff_of_nonneg (le_of_lt hρ_pos)]; intro i
        simp only [s₂, vecTail, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hκ_pos)]
        have hi : |q₂ ⟨1 + i.val, by omega⟩| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₂ _) (le_of_lt hq2_n)
        calc 1 / κ * |q₂ ⟨1 + i.val, by omega⟩| ≤ 1 / κ * (κ * ρ) := mul_le_mul_of_nonneg_left hi (by positivity)
          _ = ρ := by field_simp [ne_of_gt hκ_pos]
      have hds_le : ‖s₁ - s₂‖ ≤ ‖q₁ - q₂‖ / κ := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hκ_pos))]; intro i
        simp only [s₁, s₂, vecTail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs,
          abs_mul, abs_of_pos (div_pos one_pos hκ_pos)]
        have hi : |q₁ ⟨1 + i.val, by omega⟩ - q₂ ⟨1 + i.val, by omega⟩| ≤ ‖q₁ - q₂‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hi (le_of_lt hκ_pos)
      let D₁ := Real.sqrt (1 + dotProduct s₁ s₁); let D₂ := Real.sqrt (1 + dotProduct s₂ s₂)
      obtain ⟨hD1_ge, hD1_le, hD1_sub, hD_diff, hDinv_diff⟩ := hD_lip hρ_pos hρ_half hs1_le hs2_le
      obtain ⟨hD2_ge, hD2_le, hD2_sub, _, _⟩ := hD_lip hρ_pos hρ_half hs2_le hs1_le
      let u₁ := sphereChartGen u_star TF s₁; let u₂ := sphereChartGen u_star TF s₂
      let ω₁ := R.Binv *ᵥ u₁; let ω₂ := R.Binv *ᵥ u₂
      let E₁ := R.B *ᵥ B.rem (max r₁ 0) ω₁; let E₂ := R.B *ᵥ B.rem (max r₂ 0) ω₂
      let g₁_0 := -R.Binv *ᵥ gradQuadricCubicP p ω₁; let g₂_0 := -R.Binv *ᵥ gradQuadricCubicP p ω₂
      let g₁ := g₁_0 + r₁ • E₁; let g₂ := g₂_0 + r₂ • E₂
      have hu1_u : dotProduct u₁ u₁ = 1 := sphereChartGen_unit hu_unit TF s₁
      have hu2_u : dotProduct u₂ u₂ = 1 := sphereChartGen_unit hu_unit TF s₂
      have hω1_e : dotProduct ω₁ (M *ᵥ ω₁) = 1 := by dsimp only [ω₁]; rw [R.dot_Binv_M, hu1_u]
      have hω2_e : dotProduct ω₂ (M *ᵥ ω₂) = 1 := by dsimp only [ω₂]; rw [R.dot_Binv_M, hu2_u]
      have hu1_n : ‖u₁‖ ≤ 1 := unit_norm_le_one_gen hu1_u
      have hu2_n : ‖u₂‖ ≤ 1 := unit_norm_le_one_gen hu2_u
      have hu_star_n : ‖u_star‖ ≤ 1 := unit_norm_le_one_gen hu_unit
      have hω1_n : ‖ω₁‖ ≤ MBi :=
        le_trans (mulVec_norm_le R.Binv u₁) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hu1_n (by positivity : 0 ≤ MBi))
      have hω2_n : ‖ω₂‖ ≤ MBi :=
        le_trans (mulVec_norm_le R.Binv u₂) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hu2_n (by positivity : 0 ≤ MBi))
      have hu_diff : ‖u₁ - u₂‖ ≤ L_u * ‖s₁ - s₂‖ := sphereChartGen_lipschitz hu_unit TF s₁ s₂
      have hu1_star : ‖u₁ - u_star‖ ≤ L_u * ρ := by
        have h0 : sphereChartGen u_star TF 0 = u_star := by
          unfold sphereChartGen; simp [mulVec_zero, dotProduct_zero]
        have h1 := sphereChartGen_lipschitz hu_unit TF s₁ 0
        rw [h0, sub_zero] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left hs1_le (by positivity))
      have hu2_star : ‖u₂ - u_star‖ ≤ L_u * ρ := by
        have h0 : sphereChartGen u_star TF 0 = u_star := by
          unfold sphereChartGen; simp [mulVec_zero, dotProduct_zero]
        have h1 := sphereChartGen_lipschitz hu_unit TF s₂ 0
        rw [h0, sub_zero] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left hs2_le (by positivity))
      have hω_diff : ‖ω₁ - ω₂‖ ≤ MBi * L_u * ‖s₁ - s₂‖ := by
        dsimp only [ω₁, ω₂]; rw [← mulVec_sub]
        calc ‖R.Binv *ᵥ (u₁ - u₂)‖ ≤ MBi * ‖u₁ - u₂‖ := mulVec_norm_le R.Binv _
          _ ≤ MBi * (L_u * ‖s₁ - s₂‖) := mul_le_mul_of_nonneg_left hu_diff (by positivity)
          _ = _ := by ring
      have hω1_star : ‖ω₁ - ω_star‖ ≤ MBi * L_u * ρ := by
        have hrew : ω₁ - ω_star = R.Binv *ᵥ (u₁ - u_star) := by
          rw [mulVec_sub]; dsimp only [ω₁, u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
        rw [hrew]
        exact le_trans (mulVec_norm_le R.Binv _) (by have := mul_le_mul_of_nonneg_left hu1_star (by positivity : 0 ≤ MBi); linarith)
      have hω2_star : ‖ω₂ - ω_star‖ ≤ MBi * L_u * ρ := by
        have hrew : ω₂ - ω_star = R.Binv *ᵥ (u₂ - u_star) := by
          rw [mulVec_sub]; dsimp only [ω₂, u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
        rw [hrew]
        exact le_trans (mulVec_norm_le R.Binv _) (by have := mul_le_mul_of_nonneg_left hu2_star (by positivity : 0 ≤ MBi); linarith)
      -- Bounds on `E₁, E₂, E₁ - E₂`:
      have hmr1_lt : max r₁ 0 < B.r₀ := max_lt (lt_of_le_of_lt (le_trans (le_abs_self _) hr1_le) hκρ_lt) B.hr₀
      have hmr2_lt : max r₂ 0 < B.r₀ := max_lt (lt_of_le_of_lt (le_trans (le_abs_self _) hr2_le) hκρ_lt) B.hr₀
      have hE1_n : ‖E₁‖ ≤ M_Erem := by
        have h1 := le_trans (mulVec_norm_le R.B _) (mul_le_mul_of_nonneg_left (B.hrem_bound (le_max_right _ _) hmr1_lt hω1_e) (by positivity))
        dsimp only [M_Erem]; linarith
      have hE2_n : ‖E₂‖ ≤ M_Erem := by
        have h1 := le_trans (mulVec_norm_le R.B _) (mul_le_mul_of_nonneg_left (B.hrem_bound (le_max_right _ _) hmr2_lt hω2_e) (by positivity))
        dsimp only [M_Erem]; linarith
      have hE_diff : ‖E₁ - E₂‖ ≤ L_Erem * ‖q₁ - q₂‖ / κ := by
        have hmr_lip : |max r₁ 0 - max r₂ 0| ≤ ‖q₁ - q₂‖ := by
          have h1 : |max r₁ 0 - max r₂ 0| ≤ |r₁ - r₂| := by
            rcases le_total r₁ 0 with h1 | h1 <;> rcases le_total r₂ 0 with h2 | h2
            · simp [max_eq_right h1, max_eq_right h2]
            · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2, abs_of_nonpos (by linarith)]; linarith
            · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
            · rw [max_eq_left h1, max_eq_left h2]
          exact le_trans h1 hdr_le
        have hrem_d := B.hrem_lip (le_max_right _ _) hmr1_lt (le_max_right _ _) hmr2_lt hω1_e hω2_e
        have hω_dk : ‖ω₁ - ω₂‖ ≤ MBi * L_u * ‖q₁ - q₂‖ / κ := by
          have := mul_le_mul_of_nonneg_left hds_le (by positivity : 0 ≤ MBi * L_u)
          linarith [show MBi * L_u * (‖q₁ - q₂‖ / κ) = MBi * L_u * ‖q₁ - q₂‖ / κ by ring]
        have hq_le_k : ‖q₁ - q₂‖ ≤ ‖q₁ - q₂‖ / κ := by rw [le_div_iff₀ hκ_pos]; nlinarith only [hκ_le1, norm_nonneg (q₁ - q₂)]
        have hsum_d : |max r₁ 0 - max r₂ 0| + ‖ω₁ - ω₂‖ ≤ (1 + L_u * MBi) * ‖q₁ - q₂‖ / κ := by
          linarith [show ‖q₁ - q₂‖ / κ + MBi * L_u * ‖q₁ - q₂‖ / κ = (1 + L_u * MBi) * ‖q₁ - q₂‖ / κ by ring]
        dsimp only [E₁, E₂]; rw [← mulVec_sub]
        have h1 : ‖R.B *ᵥ (B.rem (max r₁ 0) ω₁ - B.rem (max r₂ 0) ω₂)‖ ≤
            MB * B.L_rem * (1 + L_u * MBi) * ‖q₁ - q₂‖ / κ := by
          calc _ ≤ MB * ‖B.rem (max r₁ 0) ω₁ - B.rem (max r₂ 0) ω₂‖ := mulVec_norm_le R.B _
            _ ≤ MB * (B.L_rem * ((1 + L_u * MBi) * ‖q₁ - q₂‖ / κ)) :=
                mul_le_mul_of_nonneg_left (le_trans hrem_d (mul_le_mul_of_nonneg_left hsum_d B.hL_rem)) (by positivity)
            _ = _ := by ring
        dsimp only [L_Erem]
        have : 0 ≤ ‖q₁ - q₂‖ / κ := div_nonneg (norm_nonneg _) (le_of_lt hκ_pos)
        linarith [show (MB * B.L_rem * (1 + L_u * MBi) + 1) * ‖q₁ - q₂‖ / κ =
          MB * B.L_rem * (1 + L_u * MBi) * ‖q₁ - q₂‖ / κ + ‖q₁ - q₂‖ / κ by ring]
      -- Bounds on `g₁_0, g₂_0, g₁_0 - g₂_0`:
      have hg0_n : ∀ u_v : Fin d → ℝ, dotProduct u_v u_v = 1 → ‖-R.Binv *ᵥ gradQuadricCubicP p (R.Binv *ᵥ u_v)‖ ≤ MBi * M_grad0 := by
        intro u_v huv
        have hωv : ‖R.Binv *ᵥ u_v‖ ≤ MBi :=
          le_trans (mulVec_norm_le R.Binv u_v) (by simpa [mul_one] using mul_le_mul_of_nonneg_left (unit_norm_le_one_gen huv) (by positivity : 0 ≤ MBi))
        have hgn : ‖gradQuadricCubicP p (R.Binv *ᵥ u_v)‖ ≤ M_grad0 := by
          have h0 := gradQuadricCubicP_lip_quad p (R.Binv *ᵥ u_v) 0
          have hgz : gradQuadricCubicP p 0 = 0 := by ext j; unfold gradQuadricCubicP; split_ifs <;> simp [quadForm]
          rw [hgz, sub_zero, sub_zero, norm_zero, add_zero] at h0
          have hsq : ‖R.Binv *ᵥ u_v‖ * ‖R.Binv *ᵥ u_v‖ ≤ MBi ^ 2 := by nlinarith only [hωv, norm_nonneg (R.Binv *ᵥ u_v)]
          have hMQ_nn : 0 ≤ 2 * MQ := by positivity
          have h1 : 2 * MQ * ‖R.Binv *ᵥ u_v‖ * ‖R.Binv *ᵥ u_v‖ ≤ 2 * MQ * MBi ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hMQ_nn
          dsimp only [M_grad0, MQ] at h0 h1 ⊢; linarith only [h0, h1]
        rw [neg_mulVec, norm_neg]
        exact le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hgn (by positivity))
      have hg10_n := hg0_n u₁ hu1_u
      have hg20_n := hg0_n u₂ hu2_u
      have hg0_diff : ‖g₁_0 - g₂_0‖ ≤ L_g0 * ‖u₁ - u₂‖ := by
        dsimp only [g₁_0, g₂_0]
        have hrew : -R.Binv *ᵥ gradQuadricCubicP p ω₁ - -R.Binv *ᵥ gradQuadricCubicP p ω₂ =
            -(R.Binv *ᵥ (gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω₂)) := by
          rw [neg_mulVec, neg_mulVec, mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
        rw [hrew, norm_neg]
        have hgr := gradQuadricCubicP_lip_quad p ω₁ ω₂
        have hsum : ‖ω₁‖ + ‖ω₂‖ ≤ 2 * MBi := by linarith
        have hωd : ‖ω₁ - ω₂‖ ≤ MBi * ‖u₁ - u₂‖ := by dsimp only [ω₁, ω₂]; rw [← mulVec_sub]; exact mulVec_norm_le R.Binv _
        have h1 : ‖gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω₂‖ ≤ 2 * MQ * (2 * MBi) * (MBi * ‖u₁ - u₂‖) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * MQ)) hωd (norm_nonneg _) (by positivity)
          exact le_trans hgr this
        have h2 := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ MBi))
        have hcoef : MBi * (2 * MQ * (2 * MBi) * MBi) ≤ L_g0 := by
          have : 0 ≤ MBi * (MH * MBi) := by positivity
          dsimp only [L_g0]; linarith only [this]
        exact le_trans h2 (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg (u₁ - u₂)))
      -- Linearized error `‖(u₁ - u₂) - E (s₁ - s₂)‖ ≤ C_u_nl * ρ * ‖s₁ - s₂‖`!
      have hu_lin_err : ‖(u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)‖ ≤ C_u_nl * ρ * ‖s₁ - s₂‖ := by
        have hrew : (u₁ - u₂) - TF.E *ᵥ (s₁ - s₂) =
            (1 / D₁ - 1 / D₂) • (u_star + TF.E *ᵥ s₁) + (1 / D₂ - 1) • (TF.E *ᵥ (s₁ - s₂)) := by
          dsimp only [u₁, u₂, sphereChartGen, D₁, D₂]
          rw [mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        have h1 : ‖(1 / D₁ - 1 / D₂) • (u_star + TF.E *ᵥ s₁)‖ ≤ (d : ℝ) * ρ * (1 + ME) * ‖s₁ - s₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hbase : ‖u_star + TF.E *ᵥ s₁‖ ≤ 1 + ME := by
            have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
            have hE := le_trans (mulVec_norm_le TF.E s₁) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hs1_1 (by positivity : 0 ≤ ME))
            exact le_trans (norm_add_le _ _) (by linarith only [hu_star_n, hE])
          exact le_trans (mul_le_mul hDinv_diff hbase (norm_nonneg _) (by positivity))
            (le_of_eq (by dsimp only [d]; ring))
        have h2 : ‖(1 / D₂ - 1) • (TF.E *ᵥ (s₁ - s₂))‖ ≤ (d : ℝ) * ρ ^ 2 * ME * ‖s₁ - s₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hd2i : |1 / D₂ - 1| ≤ (d : ℝ) * ρ ^ 2 := by
            have hD2_pos : 0 < D₂ := by linarith only [hD2_ge]
            have hrew2 : 1 / D₂ - 1 = -(D₂ - 1) / D₂ := by field_simp [ne_of_gt hD2_pos]; ring
            rw [hrew2, abs_div, abs_neg, abs_of_pos hD2_pos]
            have hle1 : |D₂ - 1| / D₂ ≤ |D₂ - 1| := by
              rw [div_le_iff₀ hD2_pos]; nlinarith only [hD2_ge, abs_nonneg (D₂ - 1)]
            linarith only [hle1, hD2_sub]
          exact le_trans (mul_le_mul hd2i (mulVec_norm_le TF.E _) (norm_nonneg _) (by positivity))
            (le_of_eq (by dsimp only [ME]; ring))
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_half]
        have h3 := norm_add_le ((1 / D₁ - 1 / D₂) • (u_star + TF.E *ᵥ s₁)) ((1 / D₂ - 1) • (TF.E *ᵥ (s₁ - s₂)))
        have h2' : (d : ℝ) * ρ ^ 2 * ME * ‖s₁ - s₂‖ ≤ (d : ℝ) * ρ * ME * ‖s₁ - s₂‖ := by
          have : (d : ℝ) * ρ ^ 2 ≤ (d : ℝ) * ρ := mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg d)
          have hnn : 0 ≤ ME * ‖s₁ - s₂‖ := by positivity
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right this hnn
        have hsum : (d : ℝ) * ρ * (1 + ME) * ‖s₁ - s₂‖ + (d : ℝ) * ρ * ME * ‖s₁ - s₂‖ ≤ C_u_nl * ρ * ‖s₁ - s₂‖ := by
          have hnn : 0 ≤ ρ * ‖s₁ - s₂‖ := by positivity
          have hc : (d : ℝ) * (1 + ME) + (d : ℝ) * ME ≤ C_u_nl := by dsimp only [C_u_nl]; linarith
          nlinarith only [hnn, hc]
        linarith only [h1, h2, h2', h3, hsum]
      -- Linearized error `‖(g₁_0 - g₂_0) + R.Binv * H * R.Binv * E (s₁ - s₂)‖ ≤ C_g_nl * ρ * ‖s₁ - s₂‖`!
      have hg0_lin_err : ‖(g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))))‖ ≤
          C_g_nl * ρ * ‖s₁ - s₂‖ := by
        let v₁ := ω₁ - ω_star; let v₂ := ω₂ - ω_star
        have hω1_eq : ω₁ = ω_star + v₁ := by ext i; simp [v₁]
        have hω2_eq : ω₂ = ω_star + v₂ := by ext i; simp [v₂]
        have hgrad_sub : gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω₂ =
            hessQuadricCubicP p ω_star *ᵥ (ω₁ - ω₂) + (gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂) := by
          have ha1 := gradQuadricCubicP_add p ω_star v₁
          have ha2 := gradQuadricCubicP_add p ω_star v₂
          rw [← hω1_eq] at ha1; rw [← hω2_eq] at ha2
          rw [ha1, ha2, show ω₁ - ω₂ = v₁ - v₂ by ext i; simp [v₁, v₂], mulVec_sub (hessQuadricCubicP p ω_star) v₁ v₂]
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
        have hrew : (g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)))) =
            -(R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂))))) -
            R.Binv *ᵥ (gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂) := by
          dsimp only [g₁_0, g₂_0]
          have h1 : -R.Binv *ᵥ gradQuadricCubicP p ω₁ - -R.Binv *ᵥ gradQuadricCubicP p ω₂ =
              -(R.Binv *ᵥ (gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω₂)) := by
            rw [neg_mulVec, neg_mulVec, mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
          rw [h1, hgrad_sub, mulVec_add]
          have h2 : ω₁ - ω₂ - R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)) = R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)) := by
            dsimp only [ω₁, ω₂]; rw [← mulVec_sub, ← mulVec_sub]
          have h3 : R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (ω₁ - ω₂)) -
              R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)))) =
              R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)))) := by
            rw [← mulVec_sub, ← mulVec_sub, h2]
          rw [← h3]; ext i; simp; ring
        rw [hrew]
        have h1 : ‖-(R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)))))‖ ≤
            MBi * MH * MBi * (C_u_nl * ρ * ‖s₁ - s₂‖) := by
          rw [norm_neg]
          calc _ ≤ MBi * ‖hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)))‖ := mulVec_norm_le R.Binv _
            _ ≤ MBi * (MH * ‖R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂))‖) := mul_le_mul_of_nonneg_left (mulVec_norm_le _ _) (by positivity)
            _ ≤ MBi * (MH * (MBi * ‖(u₁ - u₂) - TF.E *ᵥ (s₁ - s₂)‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mulVec_norm_le R.Binv _) (by positivity)) (by positivity)
            _ ≤ MBi * (MH * (MBi * (C_u_nl * ρ * ‖s₁ - s₂‖))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_lin_err (by positivity)) (by positivity)) (by positivity)
            _ = _ := by ring
        have h2 : ‖R.Binv *ᵥ (gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂)‖ ≤
            MBi * (2 * MQ * (2 * MBi * L_u * ρ) * (MBi * L_u * ‖s₁ - s₂‖)) := by
          have hv_sum : ‖v₁‖ + ‖v₂‖ ≤ 2 * MBi * L_u * ρ := by linarith [hω1_star, hω2_star]
          have hv_diff : ‖v₁ - v₂‖ ≤ MBi * L_u * ‖s₁ - s₂‖ := by
            have : v₁ - v₂ = ω₁ - ω₂ := by ext i; simp [v₁, v₂]
            rw [this]; exact hω_diff
          have hgr := gradQuadricCubicP_lip_quad p v₁ v₂
          have hgr' : ‖gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂‖ ≤ 2 * MQ * (2 * MBi * L_u * ρ) * (MBi * L_u * ‖s₁ - s₂‖) :=
            le_trans hgr (mul_le_mul (mul_le_mul_of_nonneg_left hv_sum (by positivity : 0 ≤ 2 * MQ)) hv_diff (norm_nonneg _) (by positivity))
          exact le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hgr' (by positivity))
        have htri := norm_sub_le (-(R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ ((u₁ - u₂) - TF.E *ᵥ (s₁ - s₂))))))
          (R.Binv *ᵥ (gradQuadricCubicP p v₁ - gradQuadricCubicP p v₂))
        have hnn : 0 ≤ ρ * ‖s₁ - s₂‖ := by positivity
        have hcomb : MBi * MH * MBi * (C_u_nl * ρ * ‖s₁ - s₂‖) +
            MBi * (2 * MQ * (2 * MBi * L_u * ρ) * (MBi * L_u * ‖s₁ - s₂‖)) ≤ C_g_nl * ρ * ‖s₁ - s₂‖ := by
          have hc : MBi * (MH * MBi * C_u_nl + 2 * MQ * (2 * MBi * L_u) * (MBi * L_u)) ≤ C_g_nl := by
            dsimp only [C_g_nl]; linarith
          nlinarith only [hnn, hc]
        linarith only [h1, h2, htri, hcomb]
      -- Check component-by-component of `‖chartFieldGen q₁ - chartFieldGen q₂ - A (q₁ - q₂)‖`!
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hj0 : j.val = 0
      · -- Radial component `j = 0`:
        have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
        rw [hj_eq]
        have hA0 : (A *ᵥ (q₁ - q₂)) ⟨0, by omega⟩ = -3 * quadricCubicP p ω_star * (r₁ - r₂) := by
          simp only [mulVec, dotProduct]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [A, critLinMatGen, r₁, r₂]
          · intro k _ hk; have hkv : k.val ≠ 0 := fun h => hk (by ext; exact h)
            simp only [A, critLinMatGen, hkv, ↓reduceDIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hA0]
        simp only [chartFieldGen, vecCons, ↓reduceDIte]
        -- Write `r₁ (u₁·g₁) - r₂ (u₂·g₂) - (-3 P)(r₁ - r₂) = (r₁ - r₂)(u₁·g₁ + 3 P) + r₂ ((u₁·g₁) - (u₂·g₂))`!
        let f₁ := dotProduct u₁ g₁ + 3 * quadricCubicP p ω_star
        let f₂ := dotProduct u₂ g₂ + 3 * quadricCubicP p ω_star
        have hrew : r₁ * dotProduct u₁ g₁ - r₂ * dotProduct u₂ g₂ - -3 * quadricCubicP p ω_star * (r₁ - r₂) =
            (r₁ - r₂) * f₁ + r₂ * (dotProduct u₁ g₁ - dotProduct u₂ g₂) := by dsimp only [f₁]; ring
        rw [hrew]
        -- Bound `|f₁| ≤ C_f * (κ + ρ)`:
        have hdot_u_star : dotProduct u_star (-R.Binv *ᵥ gradQuadricCubicP p ω_star) = -3 * quadricCubicP p ω_star := by
          rw [neg_mulVec, dotProduct_neg, hgrad_crit_u, dotProduct_smul, hu_unit, smul_eq_mul, mul_one]; ring
        have hf1_le : |f₁| ≤ (d : ℝ) * (M_P0 * L_u * ρ + L_g0 * L_u * ρ + κ * ρ * M_Erem) := by
          have hf1_eq : f₁ = dotProduct (u₁ - u_star) (-R.Binv *ᵥ gradQuadricCubicP p ω_star) +
              dotProduct u₁ (g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star) + r₁ * dotProduct u₁ E₁ := by
            dsimp only [f₁, g₁]
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, sub_dotProduct, dotProduct_sub, hdot_u_star]; ring
          rw [hf1_eq]
          have ht1 : |dotProduct (u₁ - u_star) (-R.Binv *ᵥ gradQuadricCubicP p ω_star)| ≤ (d : ℝ) * (L_u * ρ) * M_P0 := by
            have h1 := abs_dotProduct_le (u₁ - u_star) (-R.Binv *ᵥ gradQuadricCubicP p ω_star)
            have h2 : ‖-R.Binv *ᵥ gradQuadricCubicP p ω_star‖ ≤ M_P0 := by
              rw [neg_mulVec, norm_neg, hgrad_crit_u, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have hle := mul_le_mul_of_nonneg_left hu_star_n (by positivity : 0 ≤ 3 * |quadricCubicP p ω_star|)
              dsimp only [M_P0]; linarith only [hle]
            exact le_trans h1 (mul_le_mul (mul_le_mul_of_nonneg_left hu1_star (Nat.cast_nonneg d)) h2 (norm_nonneg _) (by positivity))
          have ht2 : |dotProduct u₁ (g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star)| ≤ (d : ℝ) * (L_g0 * L_u * ρ) := by
            have h1 := abs_dotProduct_le u₁ (g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star)
            have hgd : ‖g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star‖ ≤ L_g0 * L_u * ρ := by
              have hrew2 : g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star =
                  -(R.Binv *ᵥ (gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω_star)) := by
                dsimp only [g₁_0]; rw [neg_mulVec, neg_mulVec, mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
              rw [hrew2, norm_neg]
              have hgr := gradQuadricCubicP_lip_quad p ω₁ ω_star
              have hωs_n : ‖ω_star‖ ≤ MBi := by
                have h1' : ω_star = R.Binv *ᵥ u_star := by dsimp only [u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
                rw [h1']; exact le_trans (mulVec_norm_le R.Binv u_star) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hu_star_n (by positivity : 0 ≤ MBi))
              have hsum : ‖ω₁‖ + ‖ω_star‖ ≤ 2 * MBi := by linarith only [hω1_n, hωs_n]
              have hgr' : ‖gradQuadricCubicP p ω₁ - gradQuadricCubicP p ω_star‖ ≤ 2 * MQ * (2 * MBi) * (MBi * L_u * ρ) :=
                le_trans hgr (mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * MQ)) hω1_star (norm_nonneg _) (by positivity))
              have hbi := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hgr' (by positivity : 0 ≤ MBi))
              have hcoef : MBi * (2 * MQ * (2 * MBi) * MBi) ≤ L_g0 := by
                have : 0 ≤ MBi * (MH * MBi) := by positivity
                dsimp only [L_g0]; linarith only [this]
              exact le_trans hbi (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ L_u * ρ))
            have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hu1_n (Nat.cast_nonneg d)) hgd (norm_nonneg _) (by positivity)
            linarith
          have ht3 : |r₁ * dotProduct u₁ E₁| ≤ κ * ρ * ((d : ℝ) * M_Erem) := by
            rw [abs_mul]
            have hcs := le_trans (abs_dotProduct_le u₁ E₁) (mul_le_mul (mul_le_mul_of_nonneg_left hu1_n (Nat.cast_nonneg d)) hE1_n (norm_nonneg _) (by positivity))
            have := mul_le_mul hr1_le hcs (abs_nonneg _) (by positivity)
            linarith
          have htri := le_trans (abs_add_le (dotProduct (u₁ - u_star) (-R.Binv *ᵥ gradQuadricCubicP p ω_star) +
              dotProduct u₁ (g₁_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star)) (r₁ * dotProduct u₁ E₁))
            (add_le_add (abs_add_le _ _) le_rfl)
          linarith only [htri, ht1, ht2, ht3]
        -- Bound `|r₂ * (u₁·g₁ - u₂·g₂)| ≤ ρ * C * ‖q₁ - q₂‖`:
        have hdot_diff : |dotProduct u₁ g₁ - dotProduct u₂ g₂| ≤
            (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u / κ + L_g0 * L_u / κ + M_Erem + L_Erem) * ‖q₁ - q₂‖ := by
          have hrew2 : dotProduct u₁ g₁ - dotProduct u₂ g₂ =
              dotProduct (u₁ - u₂) g₁ + dotProduct u₂ (g₁_0 - g₂_0) + (r₁ - r₂) * dotProduct u₂ E₁ + r₂ * dotProduct u₂ (E₁ - E₂) := by
            dsimp only [g₁, g₂]
            simp only [sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
          rw [hrew2]
          have hg1_n : ‖g₁‖ ≤ MBi * M_grad0 + M_Erem := by
            dsimp only [g₁]
            have h1 : ‖r₁ • E₁‖ ≤ M_Erem := by
              rw [norm_smul, Real.norm_eq_abs]
              have hκρ1 : κ * ρ ≤ 1 := by nlinarith only [hκ_pos, hκ_le1, hρ_pos, hρ_half]
              have hr1_1 : |r₁| ≤ 1 := le_trans hr1_le hκρ1
              simpa [one_mul] using mul_le_mul hr1_1 hE1_n (norm_nonneg _) zero_le_one
            exact le_trans (norm_add_le _ _) (add_le_add hg10_n h1)
          have ht1 : |dotProduct (u₁ - u₂) g₁| ≤ (d : ℝ) * (L_u * ‖q₁ - q₂‖ / κ) * (MBi * M_grad0 + M_Erem) := by
            have hu_dk : ‖u₁ - u₂‖ ≤ L_u * ‖q₁ - q₂‖ / κ := by
              have := mul_le_mul_of_nonneg_left hds_le (by positivity : 0 ≤ L_u)
              linarith [show L_u * (‖q₁ - q₂‖ / κ) = L_u * ‖q₁ - q₂‖ / κ by ring]
            exact le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hu_dk (Nat.cast_nonneg d)) hg1_n (norm_nonneg _) (by positivity))
          have ht2 : |dotProduct u₂ (g₁_0 - g₂_0)| ≤ (d : ℝ) * (L_g0 * L_u * ‖q₁ - q₂‖ / κ) := by
            have hgd : ‖g₁_0 - g₂_0‖ ≤ L_g0 * L_u * ‖q₁ - q₂‖ / κ := by
              have hu_dk : ‖u₁ - u₂‖ ≤ L_u * ‖q₁ - q₂‖ / κ := by
                have := mul_le_mul_of_nonneg_left hds_le (by positivity : 0 ≤ L_u)
                linarith [show L_u * (‖q₁ - q₂‖ / κ) = L_u * ‖q₁ - q₂‖ / κ by ring]
              have := mul_le_mul_of_nonneg_left hu_dk (by positivity : 0 ≤ L_g0)
              linarith [show L_g0 * (L_u * ‖q₁ - q₂‖ / κ) = L_g0 * L_u * ‖q₁ - q₂‖ / κ by ring]
            have h1 := le_trans (abs_dotProduct_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left hu2_n (Nat.cast_nonneg d)) hgd (norm_nonneg _) (by positivity))
            linarith
          have ht3 : |(r₁ - r₂) * dotProduct u₂ E₁| ≤ (d : ℝ) * M_Erem * ‖q₁ - q₂‖ := by
            rw [abs_mul]
            have hcs := le_trans (abs_dotProduct_le u₂ E₁) (mul_le_mul (mul_le_mul_of_nonneg_left hu2_n (Nat.cast_nonneg d)) hE1_n (norm_nonneg _) (by positivity))
            have := mul_le_mul hdr_le hcs (abs_nonneg _) (norm_nonneg _)
            linarith
          have ht4 : |r₂ * dotProduct u₂ (E₁ - E₂)| ≤ (d : ℝ) * L_Erem * ‖q₁ - q₂‖ := by
            rw [abs_mul]
            have hcs := le_trans (abs_dotProduct_le u₂ (E₁ - E₂)) (mul_le_mul (mul_le_mul_of_nonneg_left hu2_n (Nat.cast_nonneg d)) hE_diff (norm_nonneg _) (by positivity))
            have hprod := mul_le_mul hr2_le hcs (abs_nonneg _) (by positivity)
            have hsimp : κ * ρ * ((d : ℝ) * 1 * (L_Erem * ‖q₁ - q₂‖ / κ)) = ρ * ((d : ℝ) * L_Erem * ‖q₁ - q₂‖) := by
              field_simp [ne_of_gt hκ_pos]
            rw [hsimp] at hprod
            have hρ1 : ρ ≤ 1 := by linarith only [hρ_half]
            exact le_trans hprod (by simpa [one_mul] using mul_le_mul_of_nonneg_right hρ1 (by positivity : 0 ≤ (d : ℝ) * L_Erem * ‖q₁ - q₂‖))
          have htri1 := abs_add_le (dotProduct (u₁ - u₂) g₁ + dotProduct u₂ (g₁_0 - g₂_0) + (r₁ - r₂) * dotProduct u₂ E₁) (r₂ * dotProduct u₂ (E₁ - E₂))
          have htri2 := abs_add_le (dotProduct (u₁ - u₂) g₁ + dotProduct u₂ (g₁_0 - g₂_0)) ((r₁ - r₂) * dotProduct u₂ E₁)
          have htri3 := abs_add_le (dotProduct (u₁ - u₂) g₁) (dotProduct u₂ (g₁_0 - g₂_0))
          have hcombine : (d : ℝ) * (L_u * ‖q₁ - q₂‖ / κ) * (MBi * M_grad0 + M_Erem) +
              (d : ℝ) * (L_g0 * L_u * ‖q₁ - q₂‖ / κ) + (d : ℝ) * M_Erem * ‖q₁ - q₂‖ + (d : ℝ) * L_Erem * ‖q₁ - q₂‖ =
              (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u / κ + L_g0 * L_u / κ + M_Erem + L_Erem) * ‖q₁ - q₂‖ := by ring
          linarith
        have hterm1 : |(r₁ - r₂) * f₁| ≤ (d : ℝ) * (M_P0 * L_u + L_g0 * L_u + M_Erem) * ρ * ‖q₁ - q₂‖ := by
          rw [abs_mul]
          have hf1' : |f₁| ≤ (d : ℝ) * (M_P0 * L_u + L_g0 * L_u + M_Erem) * ρ := by
            have h1 : κ * ρ * M_Erem ≤ ρ * M_Erem := by
              have := mul_le_mul_of_nonneg_right hκ_le1 (by positivity : 0 ≤ ρ * M_Erem)
              linarith only [this]
            have h2 := mul_le_mul_of_nonneg_left (show M_P0 * L_u * ρ + L_g0 * L_u * ρ + κ * ρ * M_Erem ≤
              (M_P0 * L_u + L_g0 * L_u + M_Erem) * ρ by linarith only [h1]) (Nat.cast_nonneg d)
            linarith only [hf1_le, h2]
          have := mul_le_mul hdr_le hf1' (abs_nonneg _) (norm_nonneg _)
          linarith
        have hterm2 : |r₂ * (dotProduct u₁ g₁ - dotProduct u₂ g₂)| ≤
            (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + M_Erem + L_Erem) * ρ * ‖q₁ - q₂‖ := by
          rw [abs_mul]
          have hprod := mul_le_mul hr2_le hdot_diff (abs_nonneg _) (by positivity)
          have hsimp : κ * ρ * ((d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u / κ + L_g0 * L_u / κ + M_Erem + L_Erem) * ‖q₁ - q₂‖) =
              ρ * ((d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + κ * (M_Erem + L_Erem)) * ‖q₁ - q₂‖) := by
            field_simp [ne_of_gt hκ_pos]; ring
          rw [hsimp] at hprod
          have hle_k : κ * (M_Erem + L_Erem) ≤ M_Erem + L_Erem := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hκ_le1 (by positivity : 0 ≤ M_Erem + L_Erem)
          have h2 : ρ * ((d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + κ * (M_Erem + L_Erem)) * ‖q₁ - q₂‖) ≤
              (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + M_Erem + L_Erem) * ρ * ‖q₁ - q₂‖ := by
            have hnn : 0 ≤ (d : ℝ) * ‖q₁ - q₂‖ * ρ := by positivity
            nlinarith only [hle_k, hnn]
          linarith only [hprod, h2]
        have htot0 := le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
        have hC1_nn : 0 ≤ C_1 := by have := B.hM_rem; have := B.hL_rem; positivity
        have hC0_nn : 0 ≤ C_0 := by have := B.hM_rem; have := B.hL_rem; positivity
        have htot0' : |(r₁ - r₂) * f₁ + r₂ * (dotProduct u₁ g₁ - dotProduct u₂ g₂)| ≤ C_0 * ρ * ‖q₁ - q₂‖ := by
          have : (d : ℝ) * (M_P0 * L_u + L_g0 * L_u + M_Erem) * ρ * ‖q₁ - q₂‖ +
              (d : ℝ) * ((MBi * M_grad0 + M_Erem) * L_u + L_g0 * L_u + M_Erem + L_Erem) * ρ * ‖q₁ - q₂‖ =
              C_0 * ρ * ‖q₁ - q₂‖ := by dsimp only [C_0]; ring
          linarith only [htot0, this]
        have hle_all : C_0 * ρ ≤ (C_0 + C_1 + 1) * (κ + ρ) := by nlinarith only [hC0_nn, hC1_nn, hκ_pos, hρ_pos]
        exact le_trans htot0' (mul_le_mul_of_nonneg_right hle_all (norm_nonneg _))
      · -- Angular component `j = 1 + k`:
        let k : Fin (d - 1) := ⟨j.val - 1, by omega⟩
        have hjk : j = ⟨1 + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hjk]
        have hnek : 1 + k.val ≠ 0 := by omega
        have hidxk : (⟨1 + k.val - 1, by omega⟩ : Fin (d - 1)) = k := by ext; dsimp; omega
        -- Compute `(A *ᵥ (q₁ - q₂)) (1 + k) = κ * ((3 P * (s₁ - s₂) - Eᵀ * Binv * H * Binv * E * (s₁ - s₂)) k)`!
        let A_ang : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
          TF.Eᵀ * ((3 * quadricCubicP p ω_star) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            R.Binv * hessQuadricCubicP p ω_star * R.Binv) * TF.E
        have hAk : (A *ᵥ (q₁ - q₂)) ⟨1 + k.val, by omega⟩ = κ * (A_ang *ᵥ (s₁ - s₂)) k := by
          let s0 : Finset (Fin d) := {⟨0, by omega⟩}
          let s1 : Finset (Fin d) := Finset.univ.image (fun i : Fin (d - 1) => (⟨1 + i.val, by omega⟩ : Fin d))
          have hdisj : Disjoint s0 s1 := by
            rw [Finset.disjoint_left]; intro idx h0 h1
            simp only [s0, s1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
            obtain ⟨i, hi⟩ := h1; subst h0; have := congr_arg Fin.val hi; dsimp at this; omega
          have hunion : s0 ∪ s1 = Finset.univ := by
            ext idx; simp only [s0, s1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and, iff_true]
            by_cases h0 : idx.val = 0; · left; ext; exact h0
            · right; exact ⟨⟨idx.val - 1, by omega⟩, by ext; dsimp; omega⟩
          simp only [mulVec, dotProduct]
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          simp only [A, critLinMatGen, hnek, ↓reduceDIte, zero_mul, zero_add]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have hnei : 1 + i.val ≠ 0 := by omega
          have hidxi : (⟨1 + i.val - 1, by omega⟩ : Fin (d - 1)) = i := by ext; dsimp; omega
          simp only [hnei, ↓reduceDIte, hidxk, hidxi, s₁, s₂, vecTail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A_ang, R]
          field_simp [ne_of_gt hκ_pos]
        -- Also simplify `A_ang *ᵥ (s₁ - s₂) = (3 P) • (s₁ - s₂) - Eᵀ *ᵥ (Binv *ᵥ (H *ᵥ (Binv *ᵥ (E *ᵥ (s₁ - s₂)))))`!
        have hAang_eq : A_ang *ᵥ (s₁ - s₂) =
            (3 * quadricCubicP p ω_star) • (s₁ - s₂) -
            TF.Eᵀ *ᵥ (R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))))) := by
          dsimp only [A_ang]
          rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mat_mulVec, one_mulVec,
            mulVec_sub, mulVec_smul, mulVec_mulVec, TF.hEtE, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        -- Define `h_vec i = Eᵀ *ᵥ g_i - (g_i · u*) • s_i` and `h0_vec i = Eᵀ *ᵥ g_i_0 - (g_i_0 · u*) • s_i`!
        let h0₁ : Fin (d - 1) → ℝ := TF.Eᵀ *ᵥ g₁_0 - dotProduct g₁_0 u_star • s₁
        let h0₂ : Fin (d - 1) → ℝ := TF.Eᵀ *ᵥ g₂_0 - dotProduct g₂_0 u_star • s₂
        let hE₁ : Fin (d - 1) → ℝ := r₁ • (TF.Eᵀ *ᵥ E₁ - dotProduct E₁ u_star • s₁)
        let hE₂ : Fin (d - 1) → ℝ := r₂ • (TF.Eᵀ *ᵥ E₂ - dotProduct E₂ u_star • s₂)
        have hcf1 : chartFieldGen B u_star TF κ q₁ ⟨1 + k.val, by omega⟩ = κ * D₁ * (h0₁ k + hE₁ k) := by
          have hg1_eq : TF.Eᵀ *ᵥ g₁ - dotProduct g₁ u_star • s₁ = h0₁ + hE₁ := by
            dsimp only [g₁, h0₁, hE₁]
            rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          unfold chartFieldGen
          simp only [vecCons, hnek, ↓reduceDIte, hidxk, Pi.smul_apply, smul_eq_mul]
          change (κ * D₁) * (TF.Eᵀ *ᵥ g₁ - dotProduct g₁ u_star • s₁) k = κ * D₁ * (h0₁ k + hE₁ k)
          rw [hg1_eq]; simp only [Pi.add_apply]
        have hcf2 : chartFieldGen B u_star TF κ q₂ ⟨1 + k.val, by omega⟩ = κ * D₂ * (h0₂ k + hE₂ k) := by
          have hg2_eq : TF.Eᵀ *ᵥ g₂ - dotProduct g₂ u_star • s₂ = h0₂ + hE₂ := by
            dsimp only [g₂, h0₂, hE₂]
            rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          unfold chartFieldGen
          simp only [vecCons, hnek, ↓reduceDIte, hidxk, Pi.smul_apply, smul_eq_mul]
          change (κ * D₂) * (TF.Eᵀ *ᵥ g₂ - dotProduct g₂ u_star • s₂) k = κ * D₂ * (h0₂ k + hE₂ k)
          rw [hg2_eq]; simp only [Pi.add_apply]
        rw [hcf1, hcf2, hAk]
        -- Split `κ D₁ (h0₁ + hE₁) - κ D₂ (h0₂ + hE₂) - κ A_ang (s₁ - s₂)`:
        -- `= κ [ (D₁ - D₂) h0₁ + (D₂ - 1) (h0₁ - h0₂) + (h0₁ - h0₂ - A_ang (s₁ - s₂)) + (D₁ - D₂) hE₁ + D₂ (hE₁ - hE₂) ]`!
        have hsplit : κ * D₁ * (h0₁ k + hE₁ k) - κ * D₂ * (h0₂ k + hE₂ k) - κ * (A_ang *ᵥ (s₁ - s₂)) k =
            κ * ((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k) +
              ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k + (D₁ - D₂) * hE₁ k + D₂ * (hE₁ k - hE₂ k)) := by
          simp only [Pi.sub_apply]; ring
        rw [hsplit, abs_mul, abs_of_pos hκ_pos]
        -- Bound each of the 5 terms inside `[...]`:
        have hh01_n : ‖h0₁‖ ≤ MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0 := by
          have h1 : ‖TF.Eᵀ *ᵥ g₁_0‖ ≤ MEt * (MBi * M_grad0) :=
            le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hg10_n (by positivity))
          have h2 : ‖dotProduct g₁_0 u_star • s₁‖ ≤ (d : ℝ) * (MBi * M_grad0) := by
            rw [norm_smul, Real.norm_eq_abs]
            have hcs := le_trans (abs_dotProduct_le g₁_0 u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hg10_n (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
            simpa [mul_one, d] using mul_le_mul hcs hs1_1 (norm_nonneg _) (by positivity)
          exact le_trans (norm_sub_le _ _) (by linarith)
        have hh0_diff : ‖h0₁ - h0₂‖ ≤ (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) * ‖s₁ - s₂‖ := by
          have hrew2 : h0₁ - h0₂ = TF.Eᵀ *ᵥ (g₁_0 - g₂_0) - (dotProduct (g₁_0 - g₂_0) u_star) • s₁ - (dotProduct g₂_0 u_star) • (s₁ - s₂) := by
            dsimp only [h0₁, h0₂]; rw [mulVec_sub, sub_dotProduct]; ext i; simp; ring
          rw [hrew2]
          have h1 : ‖TF.Eᵀ *ᵥ (g₁_0 - g₂_0)‖ ≤ MEt * (L_g0 * L_u * ‖s₁ - s₂‖) := by
            have hgd : ‖g₁_0 - g₂_0‖ ≤ L_g0 * L_u * ‖s₁ - s₂‖ := by
              have := le_trans hg0_diff (mul_le_mul_of_nonneg_left hu_diff hLg0_nn)
              linarith only [this, show L_g0 * (L_u * ‖s₁ - s₂‖) = L_g0 * L_u * ‖s₁ - s₂‖ by ring]
            exact le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hgd (by positivity))
          have h2 : ‖(dotProduct (g₁_0 - g₂_0) u_star) • s₁‖ ≤ (d : ℝ) * (L_g0 * L_u * ‖s₁ - s₂‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            have hgd : ‖g₁_0 - g₂_0‖ ≤ L_g0 * L_u * ‖s₁ - s₂‖ := by
              have := le_trans hg0_diff (mul_le_mul_of_nonneg_left hu_diff hLg0_nn)
              linarith only [this, show L_g0 * (L_u * ‖s₁ - s₂‖) = L_g0 * L_u * ‖s₁ - s₂‖ by ring]
            have hcs := le_trans (abs_dotProduct_le (g₁_0 - g₂_0) u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hgd (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
            simpa [mul_one, d] using mul_le_mul hcs hs1_1 (norm_nonneg _) (by positivity)
          have h3 : ‖(dotProduct g₂_0 u_star) • (s₁ - s₂)‖ ≤ (d : ℝ) * (MBi * M_grad0) * ‖s₁ - s₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have hcs := le_trans (abs_dotProduct_le g₂_0 u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hg20_n (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            exact le_trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
              (le_of_eq (by dsimp only [d]; ring))
          have htri1 := norm_sub_le (TF.Eᵀ *ᵥ (g₁_0 - g₂_0) - (dotProduct (g₁_0 - g₂_0) u_star) • s₁) ((dotProduct g₂_0 u_star) • (s₁ - s₂))
          have htri2 := norm_sub_le (TF.Eᵀ *ᵥ (g₁_0 - g₂_0)) ((dotProduct (g₁_0 - g₂_0) u_star) • s₁)
          linarith only [htri1, htri2, h1, h2, h3]
        have hh0_lin : ‖(h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)‖ ≤
            (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) * ρ * ‖s₁ - s₂‖ := by
          have hrew2 : (h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂) =
              TF.Eᵀ *ᵥ ((g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))))) -
              (dotProduct (g₁_0 - g₂_0) u_star) • s₁ -
              (dotProduct (g₂_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star) u_star) • (s₁ - s₂) := by
            rw [hAang_eq]; dsimp only [h0₁, h0₂]
            have hdot0 : dotProduct (-R.Binv *ᵥ gradQuadricCubicP p ω_star) u_star = -3 * quadricCubicP p ω_star := by
              rw [neg_mulVec, neg_dotProduct, hgrad_crit_u, smul_dotProduct, hu_unit, smul_eq_mul, mul_one]; ring
            simp only [mulVec_add, mulVec_sub, sub_dotProduct, hdot0]
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hrew2]
          have h1 : ‖TF.Eᵀ *ᵥ ((g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂)))))‖ ≤
              MEt * (C_g_nl * ρ * ‖s₁ - s₂‖) :=
            le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hg0_lin_err (by positivity))
          have h2 : ‖(dotProduct (g₁_0 - g₂_0) u_star) • s₁‖ ≤ (d : ℝ) * (L_g0 * L_u * ‖s₁ - s₂‖) * ρ := by
            rw [norm_smul, Real.norm_eq_abs]
            have hgd := le_trans hg0_diff (mul_le_mul_of_nonneg_left hu_diff (by positivity))
            have hcs := le_trans (abs_dotProduct_le (g₁_0 - g₂_0) u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hgd (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            exact le_trans (mul_le_mul hcs hs1_le (norm_nonneg _) (by positivity))
              (le_of_eq (by dsimp only [d]; ring))
          have h3 : ‖(dotProduct (g₂_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star) u_star) • (s₁ - s₂)‖ ≤
              (d : ℝ) * (L_g0 * L_u * ρ) * ‖s₁ - s₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have hgd2 : ‖g₂_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star‖ ≤ L_g0 * L_u * ρ := by
              have hrew3 : g₂_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star =
                  -(R.Binv *ᵥ (gradQuadricCubicP p ω₂ - gradQuadricCubicP p ω_star)) := by
                dsimp only [g₂_0]; rw [neg_mulVec, neg_mulVec, mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
              rw [hrew3, norm_neg]
              have hgr := gradQuadricCubicP_lip_quad p ω₂ ω_star
              have hωs_n : ‖ω_star‖ ≤ MBi := by
                have h1' : ω_star = R.Binv *ᵥ u_star := by dsimp only [u_star]; rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
                rw [h1']; exact le_trans (mulVec_norm_le R.Binv u_star) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hu_star_n (by positivity : 0 ≤ MBi))
              have hgr' : ‖gradQuadricCubicP p ω₂ - gradQuadricCubicP p ω_star‖ ≤ 2 * MQ * (2 * MBi) * (MBi * L_u * ρ) :=
                le_trans hgr (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hω2_n, hωs_n]) (by positivity : 0 ≤ 2 * MQ)) hω2_star (norm_nonneg _) (by positivity))
              have hbi := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hgr' (by positivity : 0 ≤ MBi))
              have hcoef : MBi * (2 * MQ * (2 * MBi) * MBi) ≤ L_g0 := by
                have : 0 ≤ MBi * (MH * MBi) := by positivity
                dsimp only [L_g0]; linarith only [this]
              exact le_trans hbi (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ L_u * ρ))
            have hcs := le_trans (abs_dotProduct_le _ u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hgd2 (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            exact le_trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
              (le_of_eq (by dsimp only [d]; ring))
          have htri1 := norm_sub_le (TF.Eᵀ *ᵥ ((g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))))) -
              (dotProduct (g₁_0 - g₂_0) u_star) • s₁)
            ((dotProduct (g₂_0 - -R.Binv *ᵥ gradQuadricCubicP p ω_star) u_star) • (s₁ - s₂))
          have htri2 := norm_sub_le (TF.Eᵀ *ᵥ ((g₁_0 - g₂_0) + R.Binv *ᵥ (hessQuadricCubicP p ω_star *ᵥ (R.Binv *ᵥ (TF.E *ᵥ (s₁ - s₂))))))
            ((dotProduct (g₁_0 - g₂_0) u_star) • s₁)
          linarith only [htri1, htri2, h1, h2, h3]
        have hhE1_n : ‖hE₁‖ ≤ κ * ρ * (MEt * M_Erem + (d : ℝ) * M_Erem) := by
          dsimp only [hE₁]; rw [norm_smul, Real.norm_eq_abs]
          have h1 : ‖TF.Eᵀ *ᵥ E₁‖ ≤ MEt * M_Erem :=
            le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hE1_n (by positivity))
          have h2 : ‖dotProduct E₁ u_star • s₁‖ ≤ (d : ℝ) * M_Erem := by
            rw [norm_smul, Real.norm_eq_abs]
            have hcs := le_trans (abs_dotProduct_le E₁ u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hE1_n (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
            have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
            simpa [mul_one, d] using mul_le_mul hcs hs1_1 (norm_nonneg _) (by positivity)
          exact mul_le_mul hr1_le (le_trans (norm_sub_le _ _) (add_le_add h1 h2)) (norm_nonneg _) (by positivity)
        have hhE_diff : ‖hE₁ - hE₂‖ ≤ (MEt * M_Erem + (d : ℝ) * M_Erem + ρ * (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) * ‖q₁ - q₂‖ := by
          have hrew2 : hE₁ - hE₂ = (r₁ - r₂) • (TF.Eᵀ *ᵥ E₁ - dotProduct E₁ u_star • s₁) +
              r₂ • (TF.Eᵀ *ᵥ (E₁ - E₂) - dotProduct (E₁ - E₂) u_star • s₁ - dotProduct E₂ u_star • (s₁ - s₂)) := by
            dsimp only [hE₁, hE₂]; rw [mulVec_sub, sub_dotProduct]; ext i; simp; ring
          rw [hrew2]
          have h1 : ‖(r₁ - r₂) • (TF.Eᵀ *ᵥ E₁ - dotProduct E₁ u_star • s₁)‖ ≤ (MEt * M_Erem + (d : ℝ) * M_Erem) * ‖q₁ - q₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have ha := le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hE1_n (by positivity : 0 ≤ MEt))
            have hb : ‖dotProduct E₁ u_star • s₁‖ ≤ (d : ℝ) * M_Erem := by
              rw [norm_smul, Real.norm_eq_abs]
              have hcs := le_trans (abs_dotProduct_le E₁ u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hE1_n (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
              have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
              simpa [mul_one, d] using mul_le_mul hcs hs1_1 (norm_nonneg _) (by positivity)
            have := mul_le_mul hdr_le (le_trans (norm_sub_le _ _) (add_le_add ha hb)) (norm_nonneg _) (norm_nonneg _)
            linarith
          have h2 : ‖r₂ • (TF.Eᵀ *ᵥ (E₁ - E₂) - dotProduct (E₁ - E₂) u_star • s₁ - dotProduct E₂ u_star • (s₁ - s₂))‖ ≤
              ρ * (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) * ‖q₁ - q₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have ha := le_trans (mulVec_norm_le TF.Eᵀ _) (mul_le_mul_of_nonneg_left hE_diff (by positivity : 0 ≤ MEt))
            have hb : ‖dotProduct (E₁ - E₂) u_star • s₁‖ ≤ (d : ℝ) * (L_Erem * ‖q₁ - q₂‖ / κ) := by
              rw [norm_smul, Real.norm_eq_abs]
              have hcs := le_trans (abs_dotProduct_le (E₁ - E₂) u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hE_diff (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
              have hs1_1 : ‖s₁‖ ≤ 1 := by linarith only [hs1_le, hρ_half]
              simpa [mul_one, d] using mul_le_mul hcs hs1_1 (norm_nonneg _) (by positivity)
            have hc : ‖dotProduct E₂ u_star • (s₁ - s₂)‖ ≤ (d : ℝ) * M_Erem * (‖q₁ - q₂‖ / κ) := by
              rw [norm_smul, Real.norm_eq_abs]
              have hcs := le_trans (abs_dotProduct_le E₂ u_star) (mul_le_mul (mul_le_mul_of_nonneg_left hE2_n (Nat.cast_nonneg d)) hu_star_n (norm_nonneg _) (by positivity))
              have hcs' : |dotProduct E₂ u_star| ≤ (d : ℝ) * M_Erem := by simpa [mul_one, d] using hcs
              exact mul_le_mul hcs' hds_le (norm_nonneg _) (by positivity)
            have htri1 := norm_sub_le (TF.Eᵀ *ᵥ (E₁ - E₂) - dotProduct (E₁ - E₂) u_star • s₁) (dotProduct E₂ u_star • (s₁ - s₂))
            have htri2 := norm_sub_le (TF.Eᵀ *ᵥ (E₁ - E₂)) (dotProduct (E₁ - E₂) u_star • s₁)
            have hsum_in : ‖TF.Eᵀ *ᵥ (E₁ - E₂) - dotProduct (E₁ - E₂) u_star • s₁ - dotProduct E₂ u_star • (s₁ - s₂)‖ ≤
                (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) * (‖q₁ - q₂‖ / κ) := by
              linarith only [htri1, htri2, ha, hb, hc,
                show MEt * (L_Erem * ‖q₁ - q₂‖ / κ) + (d : ℝ) * (L_Erem * ‖q₁ - q₂‖ / κ) + (d : ℝ) * M_Erem * (‖q₁ - q₂‖ / κ) =
                  (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) * (‖q₁ - q₂‖ / κ) by ring]
            have hmul := mul_le_mul hr2_le hsum_in (norm_nonneg _) (by positivity)
            have hsimp : κ * ρ * ((MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) * (‖q₁ - q₂‖ / κ)) =
                ρ * (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) * ‖q₁ - q₂‖ := by field_simp [ne_of_gt hκ_pos]
            linarith
          exact le_trans (norm_add_le _ _) (by linarith)
        -- Combine the 5 terms multiplied by `κ` (note `κ * ‖s₁ - s₂‖ ≤ ‖q₁ - q₂‖`!):
        have hκds : κ * ‖s₁ - s₂‖ ≤ ‖q₁ - q₂‖ := by
          have := mul_le_mul_of_nonneg_left hds_le (le_of_lt hκ_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hκ_pos)] at this
        have h5 : |((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k) +
            ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k + (D₁ - D₂) * hE₁ k + D₂ * (hE₁ k - hE₂ k))| ≤
            |D₁ - D₂| * ‖h0₁‖ + |D₂ - 1| * ‖h0₁ - h0₂‖ + ‖(h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)‖ +
            |D₁ - D₂| * ‖hE₁‖ + D₂ * ‖hE₁ - hE₂‖ := by
          have htr1 := abs_add_le ((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k) +
              ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k + (D₁ - D₂) * hE₁ k) (D₂ * (hE₁ k - hE₂ k))
          have htr2 := abs_add_le ((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k) +
              ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k) ((D₁ - D₂) * hE₁ k)
          have htr3 := abs_add_le ((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k)) (((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k)
          have htr4 := abs_add_le ((D₁ - D₂) * h0₁ k) ((D₂ - 1) * (h0₁ k - h0₂ k))
          have ha1 : |(D₁ - D₂) * h0₁ k| ≤ |D₁ - D₂| * ‖h0₁‖ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h0₁ k) (abs_nonneg _)
          have ha2 : |(D₂ - 1) * (h0₁ k - h0₂ k)| ≤ |D₂ - 1| * ‖h0₁ - h0₂‖ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (h0₁ - h0₂) k) (abs_nonneg _)
          have ha3 : |((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k| ≤ ‖(h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)‖ := by
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k
          have ha4 : |(D₁ - D₂) * hE₁ k| ≤ |D₁ - D₂| * ‖hE₁‖ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hE₁ k) (abs_nonneg _)
          have ha5 : |D₂ * (hE₁ k - hE₂ k)| ≤ D₂ * ‖hE₁ - hE₂‖ := by
            rw [abs_mul, abs_of_pos (by linarith)]
            exact mul_le_mul_of_nonneg_left (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (hE₁ - hE₂) k) (by linarith)
          linarith
        -- Multiply by `κ` and simplify using `κ * ‖s₁ - s₂‖ ≤ ‖q₁ - q₂‖`!
        have hp1 : κ * (|D₁ - D₂| * ‖h0₁‖) ≤ ((d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0)) * ρ * ‖q₁ - q₂‖ := by
          have h1 := mul_le_mul hD_diff hh01_n (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ_pos)
          have h3 : κ * ((d : ℝ) * ρ * ‖s₁ - s₂‖ * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0)) =
              ((d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0)) * ρ * (κ * ‖s₁ - s₂‖) := by ring
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left hκds (by positivity))
        have hp2 : κ * (|D₂ - 1| * ‖h0₁ - h0₂‖) ≤ ((d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0))) * ρ * ‖q₁ - q₂‖ := by
          have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_half]
          have hd2' : |D₂ - 1| ≤ (d : ℝ) * ρ := le_trans hD2_sub (mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg d))
          have h1 := mul_le_mul hd2' hh0_diff (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ_pos)
          have h3 : κ * ((d : ℝ) * ρ * ((MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) * ‖s₁ - s₂‖)) =
              ((d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0))) * ρ * (κ * ‖s₁ - s₂‖) := by ring
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left hκds (by positivity))
        have hp3 : κ * ‖(h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)‖ ≤ (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) * ρ * ‖q₁ - q₂‖ := by
          have h2 := mul_le_mul_of_nonneg_left hh0_lin (le_of_lt hκ_pos)
          have h3 : κ * ((MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) * ρ * ‖s₁ - s₂‖) =
              (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) * ρ * (κ * ‖s₁ - s₂‖) := by ring
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left hκds (by positivity))
        have hp4 : κ * (|D₁ - D₂| * ‖hE₁‖) ≤ ((d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem)) * ρ * ‖q₁ - q₂‖ := by
          have hκρ1 : κ * ρ ≤ 1 := by nlinarith only [hκ_pos, hκ_le1, hρ_pos, hρ_half]
          have hhE1' : ‖hE₁‖ ≤ MEt * M_Erem + (d : ℝ) * M_Erem :=
            le_trans hhE1_n (by simpa [one_mul] using mul_le_mul_of_nonneg_right hκρ1 (by positivity : 0 ≤ MEt * M_Erem + (d : ℝ) * M_Erem))
          have h1 := mul_le_mul hD_diff hhE1' (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ_pos)
          have h3 : κ * ((d : ℝ) * ρ * ‖s₁ - s₂‖ * (MEt * M_Erem + (d : ℝ) * M_Erem)) =
              ((d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem)) * ρ * (κ * ‖s₁ - s₂‖) := by ring
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left hκds (by positivity))
        have hp5 : κ * (D₂ * ‖hE₁ - hE₂‖) ≤ ((d : ℝ) + 1) * (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) * κ * ‖q₁ - q₂‖ := by
          have hρ1 : ρ ≤ 1 := by linarith
          have hhE' : ‖hE₁ - hE₂‖ ≤ (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) * ‖q₁ - q₂‖ := by
            have h1 : ρ * (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem)) ≤ MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem) := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right hρ1 (by positivity : 0 ≤ MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))
            exact le_trans hhE_diff (mul_le_mul_of_nonneg_right (by linarith only [h1]) (norm_nonneg _))
          have h1 := mul_le_mul hD2_le hhE' (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ_pos)
          linarith
        have htot_k : κ * |((D₁ - D₂) * h0₁ k + (D₂ - 1) * (h0₁ k - h0₂ k) +
            ((h0₁ - h0₂) - A_ang *ᵥ (s₁ - s₂)) k + (D₁ - D₂) * hE₁ k + D₂ * (hE₁ k - hE₂ k))| ≤
            ((d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0) +
             (d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) +
             (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) +
             (d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem)) * ρ * ‖q₁ - q₂‖ +
            ((d : ℝ) + 1) * (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) * κ * ‖q₁ - q₂‖ := by
          have hm := mul_le_mul_of_nonneg_left h5 (le_of_lt hκ_pos)
          linarith
        have hC0_nn : 0 ≤ C_0 := by have := B.hM_rem; have := B.hL_rem; positivity
        have hpart1_nn : 0 ≤ (d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0) +
            (d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) +
            (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) +
            (d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem) := by have := B.hM_rem; have := B.hL_rem; positivity
        have hpart2_nn : 0 ≤ ((d : ℝ) + 1) * (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) := by
          have := B.hM_rem; have := B.hL_rem; positivity
        have hle_ρ : ((d : ℝ) * (MEt * MBi * M_grad0 + (d : ℝ) * MBi * M_grad0) +
            (d : ℝ) * (MEt * L_g0 * L_u + (d : ℝ) * (L_g0 * L_u + MBi * M_grad0)) +
            (MEt * C_g_nl + (d : ℝ) * (L_g0 * L_u + L_g0 * L_u)) +
            (d : ℝ) * (MEt * M_Erem + (d : ℝ) * M_Erem)) ≤ C_0 + C_1 + 1 := by dsimp only [C_1]; linarith only [hC0_nn, hpart2_nn]
        have hle_κ : ((d : ℝ) + 1) * (MEt * M_Erem + (d : ℝ) * M_Erem + (MEt * L_Erem + (d : ℝ) * (L_Erem + M_Erem))) ≤ C_0 + C_1 + 1 := by
          dsimp only [C_1]; linarith only [hC0_nn, hpart1_nn]
        have hmul_ρ := mul_le_mul_of_nonneg_right hle_ρ (le_of_lt hρ_pos)
        have hmul_κ := mul_le_mul_of_nonneg_right hle_κ (le_of_lt hκ_pos)
        have hmul_tot := mul_le_mul_of_nonneg_right (add_le_add hmul_ρ hmul_κ) (norm_nonneg (q₁ - q₂))
        have hrew_tot : ((C_0 + C_1 + 1) * ρ + (C_0 + C_1 + 1) * κ) * ‖q₁ - q₂‖ =
            (C_0 + C_1 + 1) * (κ + ρ) * ‖q₁ - q₂‖ := by ring
        linarith only [htot_k, hmul_tot, hrew_tot]
    obtain ⟨C_all, hCall_pos, hCall⟩ := hdiff_bound
    let ε := min (min (1 / 2) (B.r₀ / 2)) (δ_lip / (2 * C_all))
    have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (half_pos B.hr₀)) (div_pos hδ_lip_pos (by positivity))
    have hε_half : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε_r0 : ε ≤ B.r₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε_lip : ε ≤ δ_lip / (2 * C_all) := min_le_right _ _
    have hε_sq : ε * ε < B.r₀ := by nlinarith only [hε_pos, hε_half, hε_r0, B.hr₀]
    refine ⟨ε, ε, hε_pos, by linarith only [hε_half], hε_pos, hε_half, hε_sq, fun q₁ hq₁ q₂ hq₂ => ?_⟩
    have h1 := hCall hε_pos (by linarith only [hε_half]) hε_pos hε_half hε_sq q₁ hq₁ q₂ hq₂
    have h2 : C_all * (ε + ε) ≤ δ_lip := by
      have := mul_le_mul_of_nonneg_left hε_lip (le_of_lt hCall_pos)
      have hsimp : C_all * (δ_lip / (2 * C_all)) = δ_lip / 2 := by field_simp [ne_of_gt hCall_pos]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  obtain ⟨κ, ρ, hκ_pos, hκ_le1, hρ_pos, hρ_half, hκρ_lt, hrem⟩ := hrem_ex
  let Trapped : Set (Fin d → ℝ) := { q₀ ∈ ball (0 : Fin d → ℝ) (κ * ρ) |
    ∃ q : ℝ → Fin d → ℝ, q 0 = q₀ ∧
      (∀ τ ≥ 0, q τ ∈ ball (0 : Fin d → ℝ) (κ * ρ)) ∧
      (∀ τ ≥ 0, HasDerivAt q (chartFieldGen B u_star TF κ (q τ)) τ) }
  have hT_null : volume Trapped = 0 :=
    hlocal_null 0 (κ * ρ) (mul_pos hκ_pos hρ_pos) (chartFieldGen B u_star TF κ) hrem Trapped
      (fun _ h => h.1) (fun _ h => h.2)
  -- `blowDownGen` is Lipschitz on `ball 0 (κ * ρ)`, so `volume (blowDownGen '' Trapped) = 0`!
  have hbd_lip : ∃ L_bd : ℝ≥0, LipschitzOnWith L_bd (blowDownGen R.Binv u_star TF κ) (ball 0 (κ * ρ)) := by
    let L_r : ℝ := MBi * (1 + ρ * L_u) + 1
    refine ⟨Real.toNNReal L_r, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have hq1_n : ‖q₁‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq₁
    have hr1_le : |q₁ ⟨0, by omega⟩| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q₁ _) (le_of_lt hq1_n)
    have hdr : |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| ≤ ‖q₁ - q₂‖ := by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
    let u₁ := sphereChartGen u_star TF ((1 / κ) • vecTail q₁)
    let u₂ := sphereChartGen u_star TF ((1 / κ) • vecTail q₂)
    have hrew : blowDownGen R.Binv u_star TF κ q₁ - blowDownGen R.Binv u_star TF κ q₂ =
        (q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) • (R.Binv *ᵥ u₂) +
        q₁ ⟨0, by omega⟩ • (R.Binv *ᵥ (u₁ - u₂)) := by
      unfold blowDownGen; rw [mulVec_sub]; ext i; simp [u₁, u₂]; ring
    rw [hrew]
    have h1 : ‖(q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) • (R.Binv *ᵥ u₂)‖ ≤ MBi * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hu2 : ‖R.Binv *ᵥ u₂‖ ≤ MBi := by
        have h2' : ‖u₂‖ ≤ 1 := unit_norm_le_one_gen (sphereChartGen_unit hu_unit TF ((1 / κ) • vecTail q₂))
        exact le_trans (mulVec_norm_le R.Binv u₂) (by simpa [mul_one] using mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ MBi))
      exact le_trans (mul_le_mul hdr hu2 (norm_nonneg _) (norm_nonneg _)) (by ring_nf; exact le_rfl)
    have h2 : ‖q₁ ⟨0, by omega⟩ • (R.Binv *ᵥ (u₁ - u₂))‖ ≤ MBi * ρ * L_u * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hds : ‖(1 / κ) • vecTail q₁ - (1 / κ) • vecTail q₂‖ ≤ ‖q₁ - q₂‖ / κ := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hκ_pos))]; intro i
        simp only [vecTail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hκ_pos)]
        have hi : |q₁ ⟨1 + i.val, by omega⟩ - q₂ ⟨1 + i.val, by omega⟩| ≤ ‖q₁ - q₂‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hi (le_of_lt hκ_pos)
      have hud : ‖u₁ - u₂‖ ≤ L_u * (‖q₁ - q₂‖ / κ) := le_trans (sphereChartGen_lipschitz hu_unit TF _ _) (mul_le_mul_of_nonneg_left hds (by positivity))
      have hbid : ‖R.Binv *ᵥ (u₁ - u₂)‖ ≤ MBi * (L_u * (‖q₁ - q₂‖ / κ)) := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hud (by positivity))
      have hmul := mul_le_mul hr1_le hbid (norm_nonneg _) (by positivity)
      have hsimp : κ * ρ * (MBi * (L_u * (‖q₁ - q₂‖ / κ))) = MBi * ρ * L_u * ‖q₁ - q₂‖ := by field_simp [ne_of_gt hκ_pos]
      linarith
    have htri := norm_add_le ((q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩) • (R.Binv *ᵥ u₂)) (q₁ ⟨0, by omega⟩ • (R.Binv *ᵥ (u₁ - u₂)))
    dsimp only [L_r]; nlinarith [norm_nonneg (q₁ - q₂)]
  obtain ⟨L_bd, hL_bd⟩ := hbd_lip
  -- Extend `blowDownGen` on `ball 0 (κ * ρ)` via `lipschitzWith_volume_image_zero` or direct `addHaar_image_zero_of_lipschitzOn`!
  -- Wait: `KuramotoODE.lipschitzOnWith_volume_image_zero`? Let's use `MeasureTheory.addHaar_image_eq_zero_of_lipschitzOn` or a 10-line wrapper:
  -- Actually `blowDownGen` is Lipschitz on `ball 0 (κ * ρ)` and we can clamp `q ↦ if ‖q‖ ≤ κ * ρ then ...` or use `MeasureTheory.Measure.addHaar_image_le_of_lipschitzOnWith`!
  -- Even simpler: `blowDownGen` with `r` clamped to `[-κ * ρ, κ * ρ]` IS GLOBALLY LIPSCHITZ on all of `Fin d → ℝ`!
  let clampR : ℝ → ℝ := fun t => max (-(κ * ρ)) (min (κ * ρ) t)
  let bdGlobal : (Fin d → ℝ) → (Fin d → ℝ) := fun q =>
    clampR (q ⟨0, by omega⟩) • (R.Binv *ᵥ sphereChartGen u_star TF ((1 / κ) • vecTail q))
  have hbd_eq_on : ∀ q ∈ ball (0 : Fin d → ℝ) (κ * ρ), bdGlobal q = blowDownGen R.Binv u_star TF κ q := fun q hq => by
    have hqn : ‖q‖ < κ * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hr : |q ⟨0, by omega⟩| ≤ κ * ρ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm q _) (le_of_lt hqn)
    have hc : clampR (q ⟨0, by omega⟩) = q ⟨0, by omega⟩ := by
      dsimp only [clampR]; rw [min_eq_right (abs_le.mp hr).2, max_eq_right (abs_le.mp hr).1]
    unfold bdGlobal blowDownGen; rw [hc]
  have hbd_glob_lip : LipschitzWith (Real.toNNReal (MBi * (1 + ρ * L_u) + 1)) bdGlobal := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have hcl_le : |clampR (q₁ ⟨0, by omega⟩)| ≤ κ * ρ := by
      dsimp only [clampR]; rw [abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by linarith [mul_pos hκ_pos hρ_pos]) (min_le_left _ _)
    have hcl_lip : |clampR (q₁ ⟨0, by omega⟩) - clampR (q₂ ⟨0, by omega⟩)| ≤ ‖q₁ - q₂‖ := by
      have hdr : |q₁ ⟨0, by omega⟩ - q₂ ⟨0, by omega⟩| ≤ ‖q₁ - q₂‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
      have h1 : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
        rcases le_total c a with h1 | h1 <;> rcases le_total c b with h2 | h2
        · simp [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right h1, min_eq_right h2]
      have h2 : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
        rcases le_total c a with h1 | h1 <;> rcases le_total c b with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · simp [max_eq_left h1, max_eq_left h2]
      exact le_trans (h2 _ _ _) (le_trans (h1 _ _ _) hdr)
    let u₁ := sphereChartGen u_star TF ((1 / κ) • vecTail q₁)
    let u₂ := sphereChartGen u_star TF ((1 / κ) • vecTail q₂)
    have hrew : bdGlobal q₁ - bdGlobal q₂ =
        (clampR (q₁ ⟨0, by omega⟩) - clampR (q₂ ⟨0, by omega⟩)) • (R.Binv *ᵥ u₂) +
        clampR (q₁ ⟨0, by omega⟩) • (R.Binv *ᵥ (u₁ - u₂)) := by
      dsimp only [bdGlobal]; rw [mulVec_sub]; ext i; simp [u₁, u₂]; ring
    rw [hrew]
    have h1 : ‖(clampR (q₁ ⟨0, by omega⟩) - clampR (q₂ ⟨0, by omega⟩)) • (R.Binv *ᵥ u₂)‖ ≤ MBi * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hu2 : ‖R.Binv *ᵥ u₂‖ ≤ MBi := by
        have h2' : ‖u₂‖ ≤ 1 := unit_norm_le_one_gen (sphereChartGen_unit hu_unit TF ((1 / κ) • vecTail q₂))
        exact le_trans (mulVec_norm_le R.Binv u₂) (by simpa [mul_one] using mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ MBi))
      exact le_trans (mul_le_mul hcl_lip hu2 (norm_nonneg _) (norm_nonneg _)) (by ring_nf; exact le_rfl)
    have h2 : ‖clampR (q₁ ⟨0, by omega⟩) • (R.Binv *ᵥ (u₁ - u₂))‖ ≤ MBi * ρ * L_u * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hds : ‖(1 / κ) • vecTail q₁ - (1 / κ) • vecTail q₂‖ ≤ ‖q₁ - q₂‖ / κ := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hκ_pos))]; intro i
        simp only [vecTail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hκ_pos)]
        have hi : |q₁ ⟨1 + i.val, by omega⟩ - q₂ ⟨1 + i.val, by omega⟩| ≤ ‖q₁ - q₂‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) _
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hi (le_of_lt hκ_pos)
      have hud : ‖u₁ - u₂‖ ≤ L_u * (‖q₁ - q₂‖ / κ) := le_trans (sphereChartGen_lipschitz hu_unit TF _ _) (mul_le_mul_of_nonneg_left hds (by positivity))
      have hbid : ‖R.Binv *ᵥ (u₁ - u₂)‖ ≤ MBi * (L_u * (‖q₁ - q₂‖ / κ)) := le_trans (mulVec_norm_le R.Binv _) (mul_le_mul_of_nonneg_left hud (by positivity))
      have hmul := mul_le_mul hcl_le hbid (norm_nonneg _) (by positivity)
      have hsimp : κ * ρ * (MBi * (L_u * (‖q₁ - q₂‖ / κ))) = MBi * ρ * L_u * ‖q₁ - q₂‖ := by field_simp [ne_of_gt hκ_pos]
      linarith
    have htri := norm_add_le ((clampR (q₁ ⟨0, by omega⟩) - clampR (q₂ ⟨0, by omega⟩)) • (R.Binv *ᵥ u₂))
      (clampR (q₁ ⟨0, by omega⟩) • (R.Binv *ᵥ (u₁ - u₂)))
    nlinarith [norm_nonneg (q₁ - q₂)]
  have himg_eq : blowDownGen R.Binv u_star TF κ '' Trapped = bdGlobal '' Trapped :=
    Set.image_congr fun q hq => (hbd_eq_on q hq.1).symm
  refine ⟨TF, κ, ρ, hκ_pos, hρ_pos, hκρ_lt, ?_⟩
  rw [himg_eq]
  exact KuramotoODE.lipschitzWith_volume_image_zero hbd_glob_lip hT_null

/-- Slow-clock chart reparametrization for any trajectory converging directionally to `u*`. -/
lemma slow_clock_chart_trajectory_gen {k₀ k₂ : ℕ} {p : QuadricParams k₀ k₂}
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    {F_vf : (Fin (1 + k₀ + k₂) → ℝ) → (Fin (1 + k₀ + k₂) → ℝ)}
    (B : QuadricCubicBlowUp p M F_vf) {x : ℝ → Fin (1 + k₀ + k₂) → ℝ}
    (hx_d : ∀ t ≥ 0, HasDerivAt x (F_vf (x t)) t)
    (hx_in : ∀ t ≥ 0, dotProduct (x t) (M *ᵥ x t) < B.r₀ ^ 2)
    (hx0 : x 0 ≠ 0)
    {u_star : Fin (1 + k₀ + k₂) → ℝ} (hu : dotProduct u_star u_star = 1)
    (TF : TangentFrame u_star) {κ ρ : ℝ} (hκ_pos : 0 < κ) (hρ_pos : 0 < ρ)
    (hu_lim : Tendsto (fun t => (Real.sqrt (dotProduct ((mkSPDRoot B.hM.1).B *ᵥ x t) ((mkSPDRoot B.hM.1).B *ᵥ x t)))⁻¹ •
      ((mkSPDRoot B.hM.1).B *ᵥ x t)) atTop (nhds u_star))
    (hr_lim : Tendsto (fun t => Real.sqrt (dotProduct ((mkSPDRoot B.hM.1).B *ᵥ x t) ((mkSPDRoot B.hM.1).B *ᵥ x t))) atTop (nhds 0)) :
    let R := mkSPDRoot B.hM.1
    ∃ m : ℕ, 1 ≤ m ∧ x (m : ℝ) ∈ blowDownGen R.Binv u_star TF κ ''
      { q₀ ∈ ball (0 : Fin (1 + k₀ + k₂) → ℝ) (κ * ρ) |
        ∃ q : ℝ → Fin (1 + k₀ + k₂) → ℝ, q 0 = q₀ ∧
          (∀ τ ≥ 0, q τ ∈ ball (0 : Fin (1 + k₀ + k₂) → ℝ) (κ * ρ)) ∧
          (∀ τ ≥ 0, HasDerivAt q (chartFieldGen B u_star TF κ (q τ)) τ) } := by
  intro R
  let d : ℕ := 1 + k₀ + k₂
  obtain ⟨C_r, _, _, hCr_pos, _, _, hpol⟩ := blowUp_polar_derivs B
  have hpol_x := hpol x hx_d hx_in hx0
  let y : ℝ → Fin d → ℝ := fun t => R.B *ᵥ x t
  let r : ℝ → ℝ := fun t => Real.sqrt (dotProduct (y t) (y t))
  let u : ℝ → Fin d → ℝ := fun t => (r t)⁻¹ • y t
  let ω : ℝ → Fin d → ℝ := fun t => R.Binv *ᵥ u t
  have hr_pos : ∀ t ≥ 0, 0 < r t := fun t ht => (hpol_x t ht).1
  have hu_unit : ∀ t ≥ 0, dotProduct (u t) (u t) = 1 := fun t ht => (hpol_x t ht).2.2.1
  have hx_eq : ∀ t ≥ 0, x t = r t • ω t := fun t ht => (hpol_x t ht).2.2.2.1
  have hr_d_raw : ∀ t ≥ 0, ∃ dr : ℝ, HasDerivAt r dr t ∧ |dr| ≤ C_r * (r t) ^ 2 :=
    fun t ht => ⟨_, (hpol_x t ht).2.2.2.2.1, (hpol_x t ht).2.2.2.2.2.1⟩
  -- Eventually `r t < κ * ρ`, `1/2 < u t · u*`, and `‖(1 / (u t · u*)) • (Eᵀ u t)‖ < ρ`!
  have hdot_u_lim : Tendsto (fun t => dotProduct (u t) u_star) atTop (nhds 1) := by
    have hcont : Continuous (fun z : Fin d → ℝ => dotProduct z u_star) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
    rw [← hu]; exact ((hcont.tendsto u_star).comp hu_lim)
  have hs_lim : Tendsto (fun t => (1 / dotProduct (u t) u_star) • (TF.Eᵀ *ᵥ u t)) atTop (nhds 0) := by
    have hEt_cont : Continuous (fun z : Fin d → ℝ => TF.Eᵀ *ᵥ z) := continuous_mulVec TF.Eᵀ
    have hEt_lim : Tendsto (fun t => TF.Eᵀ *ᵥ u t) atTop (nhds 0) := by
      rw [← TF.hEtu]; exact (hEt_cont.tendsto u_star).comp hu_lim
    have hdiv_lim : Tendsto (fun t => 1 / dotProduct (u t) u_star) atTop (nhds 1) := by
      simpa only [one_div, inv_one] using hdot_u_lim.inv₀ one_ne_zero
    simpa using hdiv_lim.smul hEt_lim
  have hev_r : ∀ᶠ t in atTop, r t < κ * ρ := hr_lim.eventually (Iio_mem_nhds (mul_pos hκ_pos hρ_pos))
  have hev_a : ∀ᶠ t in atTop, 1 / 2 < dotProduct (u t) u_star := hdot_u_lim.eventually (Ioi_mem_nhds (by norm_num))
  have hev_s : ∀ᶠ t in atTop, ‖(1 / dotProduct (u t) u_star) • (TF.Eᵀ *ᵥ u t)‖ < ρ := by
    obtain ⟨T_s, hTs⟩ := Metric.tendsto_atTop.mp hs_lim ρ hρ_pos
    exact Filter.eventually_atTop.mpr ⟨T_s, fun t ht => by simpa [dist_zero_right] using hTs t ht⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hev_r.and (hev_a.and hev_s))
  let m : ℕ := max 1 (Nat.ceil (max T 0))
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hmT : T ≤ (m : ℝ) := le_trans (le_max_left T 0) (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _)))
  -- Shifted slow clock `τ_m(t) = τ₀(t) - τ₀(m)` and its smooth inverse `t_of(τ)`!
  let τ₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r (max s 0)
  obtain ⟨hτ₀_d, hτ₀_mono, hτ₀_top⟩ := slow_clock_properties hCr_pos hr_pos hr_d_raw
  let τ_m : ℝ → ℝ := fun t => τ₀ t - τ₀ (m : ℝ)
  have hτm_d : ∀ t ≥ 0, HasDerivAt τ_m (r t) t := fun t ht => (hτ₀_d t ht).sub_const (τ₀ (m : ℝ))
  have hτm_mono : StrictMonoOn τ_m (Ici 0) := fun a ha b hb hab => sub_lt_sub_right (hτ₀_mono ha hb hab) _
  have hτm_m : τ_m (m : ℝ) = 0 := sub_self _
  have hτm_0_neg : τ_m 0 < 0 := calc τ_m 0 < τ_m (m : ℝ) := hτm_mono Set.self_mem_Ici (le_of_lt hm_pos) hm_pos
    _ = 0 := hτm_m
  have hτm_top : Tendsto τ_m atTop atTop := tendsto_atTop_add_const_right _ _ hτ₀_top
  have hex_inv : ∀ s > τ_m 0, ∃ t > 0, τ_m t = s := fun s hs => by
    obtain ⟨t_hi, ht_hi⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτm_top s)
    let b := max 0 t_hi
    have hcont : ContinuousOn τ_m (Icc 0 b) := fun t ht => (hτm_d t ht.1).continuousAt.continuousWithinAt
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_max_left 0 t_hi) hcont ⟨le_of_lt hs, ht_hi b (le_max_right 0 t_hi)⟩
    exact ⟨t, lt_of_le_of_ne ht_mem.1 fun h0 => by rw [h0, ht_eq] at hs; exact lt_irrefl _ hs, ht_eq⟩
  let t_of : ℝ → ℝ := fun s => if h : τ_m 0 < s then (hex_inv s h).choose else 0
  have ht_of_spec : ∀ s > τ_m 0, 0 < t_of s ∧ τ_m (t_of s) = s := fun s hs => by
    have hrew : t_of s = (hex_inv s hs).choose := by dsimp only [t_of]; simp [hs]
    rw [hrew]; exact (hex_inv s hs).choose_spec
  have ht_of_inj : ∀ s > τ_m 0, ∀ t ≥ 0, τ_m t = s → t_of s = t := fun s hs t ht heq => by
    obtain ⟨ht'_pos, ht'_eq⟩ := ht_of_spec s hs
    rcases lt_trichotomy (t_of s) t with hlt | heq' | hgt
    · exact absurd (ht'_eq.trans heq.symm) (ne_of_lt (hτm_mono (le_of_lt ht'_pos) ht hlt))
    · exact heq'
    · exact absurd (heq.trans ht'_eq.symm) (ne_of_lt (hτm_mono ht (le_of_lt ht'_pos) hgt))
  have ht_of_0 : t_of 0 = (m : ℝ) := ht_of_inj 0 hτm_0_neg (m : ℝ) (le_of_lt hm_pos) hτm_m
  have ht_of_ge_m : ∀ s ≥ 0, (m : ℝ) ≤ t_of s := fun s hs => by
    obtain ⟨ht_pos, ht_eq⟩ := ht_of_spec s (lt_of_lt_of_le hτm_0_neg hs)
    by_contra hlt; push Not at hlt
    have h1 := hτm_mono (le_of_lt ht_pos) (le_of_lt hm_pos) hlt
    rw [ht_eq, hτm_m] at h1; linarith
  have ht_of_deriv : ∀ s ≥ 0, HasDerivAt t_of (r (t_of s))⁻¹ s := fun s hs => by
    have hs_gt : τ_m 0 < s := lt_of_lt_of_le hτm_0_neg hs
    obtain ⟨ht_pos, ht_eq⟩ := ht_of_spec s hs_gt
    have hf_d : HasDerivAt τ_m (r (t_of s)) (t_of s) := hτm_d (t_of s) (le_of_lt ht_pos)
    have hf_ne : r (t_of s) ≠ 0 := ne_of_gt (hr_pos (t_of s) (le_of_lt ht_pos))
    have hcont_at : ContinuousAt t_of s := by
      rw [Metric.continuousAt_iff]; intro ε hε_pos
      let ε' := min ε (t_of s / 2)
      have hε'_pos : 0 < ε' := lt_min hε_pos (half_pos ht_pos)
      have hlo_nn : 0 ≤ t_of s - ε' := by linarith [min_le_right ε (t_of s / 2)]
      have hlo_lt : τ_m (t_of s - ε') < s := by
        calc τ_m (t_of s - ε') < τ_m (t_of s) := hτm_mono hlo_nn (le_of_lt ht_pos) (by linarith)
          _ = s := ht_eq
      have hhi_nn : 0 ≤ t_of s + ε' := by linarith
      have hhi_gt : s < τ_m (t_of s + ε') := by
        calc s = τ_m (t_of s) := ht_eq.symm
          _ < τ_m (t_of s + ε') := hτm_mono (le_of_lt ht_pos) hhi_nn (by linarith)
      let δ := min (s - τ_m (t_of s - ε')) (min (τ_m (t_of s + ε') - s) (s - τ_m 0))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      refine ⟨δ, hδ_pos, fun s' hs' => ?_⟩
      rw [Real.dist_eq] at hs' ⊢
      have hδ1 : δ ≤ s - τ_m (t_of s - ε') := min_le_left _ _
      have hδ2 : δ ≤ τ_m (t_of s + ε') - s := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ s - τ_m 0 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hs'_gt0 : τ_m 0 < s' := by linarith only [(abs_lt.mp hs').1, hδ3]
      obtain ⟨ht'_pos, ht'_eq⟩ := ht_of_spec s' hs'_gt0
      have h1 : τ_m (t_of s - ε') < τ_m (t_of s') := by rw [ht'_eq]; linarith only [(abs_lt.mp hs').1, hδ1]
      have h2 : τ_m (t_of s') < τ_m (t_of s + ε') := by rw [ht'_eq]; linarith only [(abs_lt.mp hs').2, hδ2]
      have hlt1 : t_of s - ε' < t_of s' := by
        by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at h1; exact lt_irrefl _ h1
        · exact absurd (hτm_mono (le_of_lt ht'_pos) hlo_nn hlt) (not_lt_of_gt h1)
      have hlt2 : t_of s' < t_of s + ε' := by
        by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at h2; exact lt_irrefl _ h2
        · exact absurd (hτm_mono hhi_nn (le_of_lt ht'_pos) hlt) (not_lt_of_gt h2)
      rw [abs_lt]; constructor <;> linarith [min_le_left ε (t_of s / 2)]
    have hlocal : ∀ᶠ s' in nhds s, τ_m (t_of s') = s' :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_gt) fun s' hs' => (ht_of_spec s' hs').2
    exact HasDerivAt.of_local_left_inverse hcont_at hf_d hf_ne hlocal
  -- Build chart trajectory `q(τ) = vecCons (r (t_of τ)) (κ • s_fn (t_of τ))`!
  let s_fn : ℝ → Fin (d - 1) → ℝ := fun t => (1 / dotProduct (u t) u_star) • (TF.Eᵀ *ᵥ u t)
  let q : ℝ → Fin d → ℝ := fun τ => vecCons (r (t_of τ)) (κ • s_fn (t_of τ))
  have hq_in : ∀ τ ≥ 0, q τ ∈ ball (0 : Fin d → ℝ) (κ * ρ) := fun τ hτ => by
    have htm := ht_of_ge_m τ hτ
    have htm_nn : 0 ≤ t_of τ := le_trans (le_of_lt hm_pos) htm
    obtain ⟨hr_lt, _, hs_lt⟩ := hT (t_of τ) (le_trans hmT htm)
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (mul_pos hκ_pos hρ_pos)]
    intro j; unfold q vecCons
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, Real.norm_eq_abs, abs_of_pos (hr_pos (t_of τ) htm_nn)]; exact hr_lt
    · simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
      have hsi : |s_fn (t_of τ) ⟨j.val - 1, by omega⟩| < ρ := by
        change ‖s_fn (t_of τ)‖ < ρ at hs_lt
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (s_fn (t_of τ)) _) hs_lt
      exact mul_lt_mul_of_pos_left hsi hκ_pos
  have hbd_0 : blowDownGen R.Binv u_star TF κ (q 0) = x (m : ℝ) := by
    have hm_nn : 0 ≤ (m : ℝ) := le_of_lt hm_pos
    obtain ⟨_, hu_pos, _⟩ := hT (m : ℝ) hmT
    unfold blowDownGen
    have hq0 : q 0 ⟨0, by omega⟩ = r (m : ℝ) := by simp [q, vecCons, ht_of_0]
    have htail : (1 / κ) • vecTail (q 0) = s_fn (m : ℝ) := by
      ext i; simp only [vecTail, q, vecCons, ht_of_0, show 1 + i.val ≠ 0 by omega, ↓reduceDIte,
        show (⟨1 + i.val - 1, by omega⟩ : Fin (d - 1)) = i from by ext; dsimp; omega,
        Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hκ_pos]
    rw [hq0, htail, sphereChartGen_inv hu TF (hu_unit (m : ℝ) hm_nn) (by linarith)]
    exact (hx_eq (m : ℝ) hm_nn).symm
  have hq_d : ∀ τ ≥ 0, HasDerivAt q (chartFieldGen B u_star TF κ (q τ)) τ := fun τ hτ => by
    let t := t_of τ
    have htm : (m : ℝ) ≤ t := ht_of_ge_m τ hτ
    have ht_nn : 0 ≤ t := le_trans (le_of_lt hm_pos) htm
    have hrt_pos : 0 < r t := hr_pos t ht_nn
    have hrt_ne : r t ≠ 0 := ne_of_gt hrt_pos
    obtain ⟨_, hu_half, _⟩ := hT t (le_trans hmT htm)
    have ha_pos : 0 < dotProduct (u t) u_star := by linarith
    have ha_ne : dotProduct (u t) u_star ≠ 0 := ne_of_gt ha_pos
    have hsc_eq : sphereChartGen u_star TF (s_fn t) = u t :=
      sphereChartGen_inv hu TF (hu_unit t ht_nn) ha_pos
    have hD_eq : Real.sqrt (1 + dotProduct (s_fn t) (s_fn t)) = 1 / dotProduct (u t) u_star := by
      have hdot_sc : dotProduct (sphereChartGen u_star TF (s_fn t)) u_star =
          1 / Real.sqrt (1 + dotProduct (s_fn t) (s_fn t)) := by
        unfold sphereChartGen
        rw [smul_dotProduct, add_dotProduct, hu, dotProduct_comm (TF.E *ᵥ s_fn t) u_star,
          dotProduct_mulVec, ← mulVec_transpose, TF.hEtu, zero_dotProduct, add_zero, smul_eq_mul, mul_one]
      rw [hsc_eq] at hdot_sc
      have hD_pos : 0 < Real.sqrt (1 + dotProduct (s_fn t) (s_fn t)) :=
        Real.sqrt_pos.mpr (by
          have hnn : 0 ≤ dotProduct (s_fn t) (s_fn t) := by
            simpa [dotProduct, sq] using Finset.sum_nonneg fun _ : Fin (d - 1) => fun _ => sq_nonneg _
          linarith)
      field_simp [ha_ne, ne_of_gt hD_pos] at hdot_sc ⊢; linarith
    let g_t := -R.Binv *ᵥ gradQuadricCubicP p (ω t) + r t • (R.B *ᵥ B.rem (r t) (ω t))
    have hr_t_d : HasDerivAt r ((r t) ^ 2 * dotProduct (u t) g_t) t := (hpol_x t ht_nn).2.2.2.2.1
    have hu_t_d : HasDerivAt u (r t • (g_t - dotProduct (u t) g_t • u t)) t := (hpol_x t ht_nn).2.2.2.2.2.2.2.1
    have hdot_u_d : ∀ v : Fin d → ℝ,
        HasDerivAt (fun s => dotProduct (u s) v)
          (r t * (dotProduct g_t v - dotProduct (u t) g_t * dotProduct (u t) v)) t := fun v => by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin d => fun _ =>
        (hasDerivAt_pi.mp hu_t_d i).mul_const (v i)
      refine h1.congr_deriv ?_
      change ∑ i : Fin d, (r t • (g_t - dotProduct (u t) g_t • u t)) i * v i =
        r t * ((∑ i : Fin d, g_t i * v i) - dotProduct (u t) g_t * (∑ i : Fin d, u t i * v i))
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hs_k_d : ∀ k : Fin (d - 1),
        HasDerivAt (fun s => s_fn s k)
          (r t * Real.sqrt (1 + dotProduct (s_fn t) (s_fn t)) *
            ((TF.Eᵀ *ᵥ g_t) k - s_fn t k * dotProduct g_t u_star)) t := fun k => by
      have hEk : ∀ s, s_fn s k = dotProduct (u s) (fun i => TF.E i k) / dotProduct (u s) u_star := fun s => by
        simp only [s_fn, Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div, mulVec, dotProduct, Matrix.transpose_apply]
        congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp_rw [hEk]
      have hdiv := (hdot_u_d (fun i => TF.E i k)).div (hdot_u_d u_star) ha_ne
      convert hdiv using 1
      have h1 : dotProduct g_t (fun i => TF.E i k) = (TF.Eᵀ *ᵥ g_t) k := by
        simp only [mulVec, dotProduct, Matrix.transpose_apply]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h2 : dotProduct (u t) (fun i => TF.E i k) / dotProduct (u t) u_star = s_fn t k := (hEk t).symm
      rw [hD_eq, h1]; field_simp [ha_ne]; ring
    have htof_d : HasDerivAt t_of (r t)⁻¹ τ := ht_of_deriv τ hτ
    have hq_tail : (1 / κ) • vecTail (q τ) = s_fn t := by
      ext i; simp only [vecTail, q, vecCons, show 1 + i.val ≠ 0 by omega, ↓reduceDIte,
        show (⟨1 + i.val - 1, by omega⟩ : Fin (d - 1)) = i from by ext; dsimp; omega,
        Pi.smul_apply, smul_eq_mul, t]
      field_simp [ne_of_gt hκ_pos]
    have hq0_eq : q τ ⟨0, by omega⟩ = r t := by simp [q, vecCons, t]
    have hcf_eq : chartFieldGen B u_star TF κ (q τ) =
        vecCons (r t * dotProduct (u t) g_t)
          ((κ * Real.sqrt (1 + dotProduct (s_fn t) (s_fn t))) •
            (TF.Eᵀ *ᵥ g_t - dotProduct g_t u_star • s_fn t)) := by
      unfold chartFieldGen; dsimp only
      rw [hq0_eq, hq_tail, hsc_eq, max_eq_left (le_of_lt hrt_pos)]
    rw [hcf_eq, hasDerivAt_pi]; intro j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := by ext; exact hj
      rw [hj0]
      have hcomp := hr_t_d.comp τ htof_d
      have hfn : (fun s => q s ⟨0, by omega⟩) = r ∘ t_of := by ext s; simp [q, vecCons]
      rw [hfn]; simp only [vecCons, ↓reduceDIte]
      convert hcomp using 1; field_simp [hrt_ne]
    · let k : Fin (d - 1) := ⟨j.val - 1, by omega⟩
      have hjk : j = ⟨1 + k.val, by omega⟩ := by ext; dsimp [k]; omega
      rw [hjk]
      have hnek : 1 + k.val ≠ 0 := by omega
      have hidxk : (⟨1 + k.val - 1, by omega⟩ : Fin (d - 1)) = k := by ext; dsimp; omega
      have hfn : (fun s => q s ⟨1 + k.val, by omega⟩) = (fun y => κ * s_fn y k) ∘ t_of := by
        ext s; simp [q, vecCons, hnek, hidxk]
      rw [hfn]; simp only [vecCons, hnek, ↓reduceDIte, hidxk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hcomp := ((hs_k_d k).const_mul κ).comp τ htof_d
      convert hcomp using 1; field_simp [hrt_ne]
  exact ⟨m, hm1, q 0, ⟨hq_in 0 le_rfl, q, rfl, hq_in, hq_d⟩, hbd_0⟩

end KuramotoSync.QuadricCubicFlow
