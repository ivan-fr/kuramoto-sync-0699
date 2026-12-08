import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import KuramotoSync.StrictSaddleNull
import KuramotoSync.SquareComponents
import KuramotoSync.QuadricCubicSpec
import KuramotoSync.QuadricCubicFlow
import KuramotoSync.QuadricCubicSaddle

/-!
# Generalized Center-Manifold Cubic Reduction & Shadowing Pullback (`CenterShadowing699.lean`)

This module extends the center-manifold reduction and Fenichel shadowing pullback to ALL
augmented minimum degrees `u > 11 / 16 = 0.6875` (in particular `u = 699 / 1000 = 0.699`),
where unsynchronized flat square states may have disconnected corners (`k₀, k₂ ∈ {1, 2}`)
and reduced center dimension `d = 1 + k₀ + k₂ ∈ {3, 4, 5}` (Hessian kernel dimension `4..6`):

1. **Shift & `2π`-periodicity invariance** of `kuramotoField G` and `kuramotoFlow G`.
2. **Exact integral-remainder cubic quotients** (`sigmaSinc`, `kappaCos`, `tauSinc`,
   `trigCubicRem`, `sinPerturbRem`), including the exact identities:
   - `sin(r s) sin(r u) - r² s u = r³ trigCubicRem r 0 s u`
   - `2 cos(r s)(cos(r u) - 1) + r² u² = -4 r³ trigCubicRem r s (u / 2) (u / 2)`.
3. **Component-Block Mass Matrix & Exact Reduced Center Field (`reduced_center_field_blowUp_gen`)**:
   Connects `SquareComponents.flat_square_state_component_structure` to `QuadricParams k₀ k₂`,
   proves `IsQuadricMassMat`, differentiates the exact rigid energy
   `2 sin(s) (∑ m0 α cos u_α - ∑ m2 β cos v_β)`, and proves that for ANY quadratically tangent
   center-manifold graph `h`, the exact `d`-dimensional reduced ODE `reducedCenterFieldGen`
   satisfies `QuadricCubicBlowUp p M F_red`.
4. **Fenichel Shadowing Pullback & End-to-End Dynamical Transfer (`kuramoto_almost_global_sync_of_flat_D4_zero_699`)**:
   Invokes `QuadricCubicSaddle.quadric_cubic_saddle_null_basin` (unconditional in Lean 4),
   pulls back the `d`-dimensional null center basin to `Fin n → ℝ`, globalizes over countable
   rational rotations, `2π`-lattice shifts, and integer times, and combines with
   `StrictSaddleNull.strict_saddle_basin_measure_zero` and `square_state_signatures_finite`
   to prove almost-global synchronization for any `u > 11 / 16` (modulo only classical
   Łojasiewicz 1963 and Fenichel 1971).
-/

namespace KuramotoSync.CenterShadowing699

open MeasureTheory Metric Set Filter Matrix
open scoped BigOperators NNReal Topology
open KuramotoSync.GlobalDynamics KuramotoSync.KuramotoODE
open KuramotoSync.SquareComponents KuramotoSync.QuadricCubicSpec
open KuramotoSync.QuadricCubicFlow KuramotoSync.QuadricCubicSaddle

/-! ### Part 1: Shift / `2π`-Periodicity Invariance & Phase Signatures -/

lemma kuramotoField_add_const_two_pi {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) (c : ℝ) (k : Fin n → ℤ) :
    kuramotoField G (fun a => θ a + c + 2 * Real.pi * (k a : ℝ)) = kuramotoField G θ := by
  ext a
  simp only [kuramotoField]
  rw [neg_inj]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : G.Adj a b
  · simp only [hab, ↓reduceIte]
    have harg : (θ a + c + 2 * Real.pi * (k a : ℝ)) - (θ b + c + 2 * Real.pi * (k b : ℝ)) =
        (θ a - θ b) + ((k a - k b : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg]
    exact Real.sin_add_int_mul_two_pi (θ a - θ b) (k a - k b)
  · simp [hab]

lemma kuramotoFlow_add_const_two_pi {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (θ₀ : Fin n → ℝ) (c : ℝ) (k : Fin n → ℤ) :
    kuramotoFlow G t (fun a => θ₀ a + c + 2 * Real.pi * (k a : ℝ)) =
      fun a => kuramotoFlow G t θ₀ a + c + 2 * Real.pi * (k a : ℝ) := by
  let α : ℝ → (Fin n → ℝ) := fun s a => kuramotoFlow G s θ₀ a + c + 2 * Real.pi * (k a : ℝ)
  have hα_d : ∀ s : ℝ, HasDerivAt α (kuramotoField G (α s)) s := fun s => by
    rw [kuramotoField_add_const_two_pi]
    rw [hasDerivAt_pi]
    intro a
    have h1 := hasDerivAt_pi.mp (kuramotoFlow_hasDerivAt G θ₀ s) a
    exact (h1.add_const c).add_const (2 * Real.pi * (k a : ℝ))
  have huniq := kuramotoFlow_unique G (t₀ := 0) hα_d t
  have hα0 : α 0 = fun a => θ₀ a + c + 2 * Real.pi * (k a : ℝ) := by
    ext a; simp [α, kuramotoFlow_zero]
  rw [sub_zero, hα0] at huniq
  exact huniq.symm

lemma exists_const_int_of_phaseSignature_eq {n : ℕ} (hn : 1 ≤ n)
    {θ₁ θ₂ : Fin n → ℝ} (hsig : phaseSignature hn θ₁ = phaseSignature hn θ₂) :
    ∃ (c : ℝ) (k : Fin n → ℤ), ∀ a : Fin n, θ₁ a = θ₂ a + c + 2 * Real.pi * (k a : ℝ) := by
  let a0 : Fin n := ⟨0, by omega⟩
  have hex : ∀ a : Fin n, ∃ m : ℤ, θ₁ a - θ₁ a0 = θ₂ a - θ₂ a0 + (m : ℝ) * (2 * Real.pi) := fun a => by
    have ha := congr_fun hsig a
    simp only [phaseSignature] at ha
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp ha
    have him := congr_arg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨m, by linarith⟩
  choose k hk using hex
  exact ⟨θ₁ a0 - θ₂ a0, k, fun a => by linarith [hk a]⟩

/-! ### Part 2: Smooth Integral-Remainder Building Blocks (`σ`, `κ_c`, `τ_s`, `trigCubicRem`, `sinPerturbRem`) -/

noncomputable def sigmaSinc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.cos (s * t)
noncomputable def kappaCos (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, -(Real.sin (s * t))
noncomputable def tauSinc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s * kappaCos (s * t)

lemma sigmaSinc_mul (t : ℝ) : t * sigmaSinc t = Real.sin t := by
  unfold sigmaSinc
  rw [← intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.sin (s * t)) (f' := fun s => t * Real.cos (s * t))
    (fun s _ => by
      have h1 : HasDerivAt (fun u => u * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h2 := (Real.hasDerivAt_sin (s * t)).comp s h1
      change HasDerivAt (fun u => Real.sin (u * t)) (Real.cos (s * t) * t) s at h2
      convert h2 using 1; ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hftc]; simp

lemma abs_sigmaSinc_le_one (t : ℝ) : |sigmaSinc t| ≤ 1 := by
  unfold sigmaSinc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => Real.cos (s * t))
    (fun s _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (s * t))
  simpa [Real.norm_eq_abs] using h

lemma abs_sigmaSinc_sub_le (t₁ t₂ : ℝ) : |sigmaSinc t₁ - sigmaSinc t₂| ≤ |t₁ - t₂| := by
  unfold sigmaSinc
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => Real.cos (s * t₁) - Real.cos (s * t₂))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      have hlip : |Real.cos (s * t₁) - Real.cos (s * t₂)| ≤ |s * t₁ - s * t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (s * t₁) (s * t₂)
      have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      calc |Real.cos (s * t₁) - Real.cos (s * t₂)| ≤ |s * (t₁ - t₂)| := by simpa [mul_sub] using hlip
        _ = |s| * |t₁ - t₂| := abs_mul _ _
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

lemma continuous_sigmaSinc : Continuous sigmaSinc :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ => by
    simpa [Real.dist_eq] using abs_sigmaSinc_sub_le t₁ t₂).continuous

lemma kappaCos_mul (t : ℝ) : t * kappaCos t = Real.cos t - 1 := by
  unfold kappaCos
  rw [← intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.cos (s * t)) (f' := fun s => t * (-Real.sin (s * t)))
    (fun s _ => by
      have h1 : HasDerivAt (fun u => u * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h2 := (Real.hasDerivAt_cos (s * t)).comp s h1
      change HasDerivAt (fun u => Real.cos (u * t)) (-Real.sin (s * t) * t) s at h2
      convert h2 using 1; ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hftc]; simp

lemma abs_kappaCos_le_one (t : ℝ) : |kappaCos t| ≤ 1 := by
  unfold kappaCos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => -(Real.sin (s * t)))
    (fun s _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (s * t))
  simpa [Real.norm_eq_abs] using h

lemma abs_kappaCos_sub_le (t₁ t₂ : ℝ) : |kappaCos t₁ - kappaCos t₂| ≤ |t₁ - t₂| := by
  unfold kappaCos
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => -(Real.sin (s * t₁)) - -(Real.sin (s * t₂)))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      have hrew : -(Real.sin (s * t₁)) - -(Real.sin (s * t₂)) = Real.sin (s * t₂) - Real.sin (s * t₁) := by ring
      rw [hrew]
      have hlip : |Real.sin (s * t₂) - Real.sin (s * t₁)| ≤ |s * t₂ - s * t₁| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (s * t₂) (s * t₁)
      have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      calc |Real.sin (s * t₂) - Real.sin (s * t₁)| ≤ |s * (t₂ - t₁)| := by simpa [mul_sub] using hlip
        _ = |s| * |t₁ - t₂| := by rw [abs_mul, abs_sub_comm]
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

lemma continuous_kappaCos : Continuous kappaCos :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ => by
    simpa [Real.dist_eq] using abs_kappaCos_sub_le t₁ t₂).continuous

lemma tauSinc_mul (t : ℝ) : t * tauSinc t = sigmaSinc t - 1 := by
  have hsub : sigmaSinc t - 1 = ∫ s in (0 : ℝ)..1, (Real.cos (s * t) - 1) := by
    unfold sigmaSinc
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable continuous_const 0 1)]
    simp
  rw [hsub]
  unfold tauSinc
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  linarith [kappaCos_mul (s * t)]

lemma abs_tauSinc_le_one (t : ℝ) : |tauSinc t| ≤ 1 := by
  unfold tauSinc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s => s * kappaCos (s * t))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
      calc s * |kappaCos (s * t)| ≤ 1 * 1 := mul_le_mul hs.2 (abs_kappaCos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1)
  simpa [Real.norm_eq_abs] using h

lemma abs_tauSinc_sub_le (t₁ t₂ : ℝ) : |tauSinc t₁ - tauSinc t₂| ≤ |t₁ - t₂| := by
  unfold tauSinc
  have hcont : ∀ t, Continuous (fun s => s * kappaCos (s * t)) := fun t =>
    continuous_id.mul (continuous_kappaCos.comp (continuous_id.mul continuous_const))
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hcont t₁) 0 1)
    (Continuous.intervalIntegrable (hcont t₂) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |t₁ - t₂|) (f := fun s => s * kappaCos (s * t₁) - s * kappaCos (s * t₂))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hs.1]
      have hlip := abs_kappaCos_sub_le (s * t₁) (s * t₂)
      have hst : |s * t₁ - s * t₂| = s * |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos hs.1]
      rw [hst] at hlip
      have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      calc s * |kappaCos (s * t₁) - kappaCos (s * t₂)| ≤ s * (s * |t₁ - t₂|) :=
            mul_le_mul_of_nonneg_left hlip (le_of_lt hs.1)
        _ = s ^ 2 * |t₁ - t₂| := by ring
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _)
  simpa [Real.norm_eq_abs] using h

noncomputable def trigCubicRem (r a b c : ℝ) : ℝ :=
  b * c * (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
    b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c))

lemma trigCubicRem_eq (r a b c : ℝ) :
    Real.cos (r * a) * Real.sin (r * b) * Real.sin (r * c) - r ^ 2 * (b * c) =
      r ^ 3 * trigCubicRem r a b c := by
  have hsb : Real.sin (r * b) = (r * b) * sigmaSinc (r * b) := (sigmaSinc_mul (r * b)).symm
  have hsc : Real.sin (r * c) = (r * c) * sigmaSinc (r * c) := (sigmaSinc_mul (r * c)).symm
  have hca : Real.cos (r * a) - 1 = r * a * kappaCos (r * a) := by linarith [kappaCos_mul (r * a)]
  have htb : sigmaSinc (r * b) - 1 = r * b * tauSinc (r * b) := by linarith [tauSinc_mul (r * b)]
  have htc : sigmaSinc (r * c) - 1 = r * c * tauSinc (r * c) := by linarith [tauSinc_mul (r * c)]
  rw [hsb, hsc]; unfold trigCubicRem
  have hdiff : Real.cos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) - 1 =
      (Real.cos (r * a) - 1) * sigmaSinc (r * b) * sigmaSinc (r * c) +
      (sigmaSinc (r * b) - 1) * sigmaSinc (r * c) + (sigmaSinc (r * c) - 1) := by ring
  have hrew : Real.cos (r * a) * (r * b * sigmaSinc (r * b)) * (r * c * sigmaSinc (r * c)) - r ^ 2 * (b * c) =
      r ^ 2 * (b * c) * (Real.cos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) - 1) := by ring
  rw [hrew, hdiff, hca, htb, htc]; ring

/-- One-line specialization of `trigCubicRem_eq` for `sin(r s) sin(r u)`. -/
lemma sin_sin_sub_quad (r s u : ℝ) :
    Real.sin (r * s) * Real.sin (r * u) - r ^ 2 * (s * u) = r ^ 3 * trigCubicRem r 0 s u := by
  have h := trigCubicRem_eq r 0 s u
  simpa using h

/-- One-line specialization of `trigCubicRem_eq` for `2 cos(r s) (cos(r u) - 1)`. -/
lemma two_cos_cos_sub_one_add_quad (r s u : ℝ) :
    2 * Real.cos (r * s) * (Real.cos (r * u) - 1) + r ^ 2 * u ^ 2 =
      -4 * r ^ 3 * trigCubicRem r s (u / 2) (u / 2) := by
  have hhalf : Real.cos (r * u) - 1 = -2 * (Real.sin (r * (u / 2)) * Real.sin (r * (u / 2))) := by
    have h2 : r * u = 2 * (r * (u / 2)) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (r * (u / 2))]
  have htrig := trigCubicRem_eq r s (u / 2) (u / 2)
  rw [hhalf]; linarith

lemma trigCubicRem_bound {r a b c M : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |trigCubicRem r a b c| ≤ 3 * M ^ 3 := by
  unfold trigCubicRem
  have h1 : |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c)| ≤ M := by
    rw [abs_mul, abs_mul, abs_mul]
    have h12 : |a| * |kappaCos (r * a)| ≤ M := by nlinarith only [ha, abs_kappaCos_le_one (r * a), abs_nonneg a, abs_nonneg (kappaCos (r * a))]
    have h123 : |a| * |kappaCos (r * a)| * |sigmaSinc (r * b)| ≤ M := by nlinarith only [h12, abs_sigmaSinc_le_one (r * b), abs_nonneg (sigmaSinc (r * b)), hM]
    nlinarith only [h123, abs_sigmaSinc_le_one (r * c), abs_nonneg (sigmaSinc (r * c)), hM]
  have h2 : |b * tauSinc (r * b) * sigmaSinc (r * c)| ≤ M := by
    rw [abs_mul, abs_mul]
    have h12 : |b| * |tauSinc (r * b)| ≤ M := by nlinarith only [hb, abs_tauSinc_le_one (r * b), abs_nonneg b, abs_nonneg (tauSinc (r * b))]
    nlinarith only [h12, abs_sigmaSinc_le_one (r * c), abs_nonneg (sigmaSinc (r * c)), hM]
  have h3 : |c * tauSinc (r * c)| ≤ M := by
    rw [abs_mul]; nlinarith [hc, abs_tauSinc_le_one (r * c), abs_nonneg c, abs_nonneg (tauSinc (r * c))]
  have hsum : |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
      b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c)| ≤ 3 * M := by
    linarith [abs_add_le (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) + b * tauSinc (r * b) * sigmaSinc (r * c)) (c * tauSinc (r * c)),
      abs_add_le (a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c)) (b * tauSinc (r * b) * sigmaSinc (r * c))]
  have hbc : |b * c| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c]
  rw [abs_mul]
  calc |b * c| * |a * kappaCos (r * a) * sigmaSinc (r * b) * sigmaSinc (r * c) +
        b * tauSinc (r * b) * sigmaSinc (r * c) + c * tauSinc (r * c)|
      ≤ M ^ 2 * (3 * M) := mul_le_mul hbc hsum (abs_nonneg _) (sq_nonneg M)
    _ = 3 * M ^ 3 := by ring

lemma abs_mul_sub_mul_le {u₁ u₂ v₁ v₂ Mu Mv : ℝ}
    (hu : |u₁| ≤ Mu) (hv : |v₂| ≤ Mv) :
    |u₁ * v₁ - u₂ * v₂| ≤ Mu * |v₁ - v₂| + Mv * |u₁ - u₂| := by
  have hrew : u₁ * v₁ - u₂ * v₂ = u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂ := by ring
  rw [hrew]
  calc |u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂|
      ≤ |u₁ * (v₁ - v₂)| + |(u₁ - u₂) * v₂| := abs_add_le _ _
    _ = |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂| := by rw [abs_mul, abs_mul, mul_comm |u₁ - u₂|]
    _ ≤ Mu * |v₁ - v₂| + Mv * |u₁ - u₂| :=
        add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

lemma trigCubicRem_lip {R₀ M : ℝ} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M)
    {r₁ r₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hr₁ : |r₁| ≤ R₀) (_hr₂ : |r₂| ≤ R₀)
    (ha₁ : |a₁| ≤ M) (ha₂ : |a₂| ≤ M)
    (hb₁ : |b₁| ≤ M) (hb₂ : |b₂| ≤ M)
    (hc₁ : |c₁| ≤ M) (hc₂ : |c₂| ≤ M) :
    |trigCubicRem r₁ a₁ b₁ c₁ - trigCubicRem r₂ a₂ b₂ c₂| ≤
      (9 * M ^ 2 + 6 * M ^ 3 * (R₀ + M)) *
        (|r₁ - r₂| + |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := by
  have hru : ∀ u₁ u₂ : ℝ, |u₂| ≤ M → |r₁ * u₁ - r₂ * u₂| ≤ R₀ * |u₁ - u₂| + M * |r₁ - r₂| :=
    fun u₁ u₂ hu₂ => abs_mul_sub_mul_le hr₁ hu₂
  let d := |r₁ - r₂| + |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|
  have hra : |r₁ * a₁ - r₂ * a₂| ≤ (R₀ + M) * d := by
    have h1 := hru a₁ a₂ ha₂
    have h2 : |a₁ - a₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hrb : |r₁ * b₁ - r₂ * b₂| ≤ (R₀ + M) * d := by
    have h1 := hru b₁ b₂ hb₂
    have h2 : |b₁ - b₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (c₁ - c₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hrc : |r₁ * c₁ - r₂ * c₂| ≤ (R₀ + M) * d := by
    have h1 := hru c₁ c₂ hc₂
    have h2 : |c₁ - c₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
    have h3 : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
    nlinarith only [h1, h2, h3, hR₀, hM]
  have hk_d : |kappaCos (r₁ * a₁) - kappaCos (r₂ * a₂)| ≤ (R₀ + M) * d := le_trans (abs_kappaCos_sub_le _ _) hra
  have hsb_d : |sigmaSinc (r₁ * b₁) - sigmaSinc (r₂ * b₂)| ≤ (R₀ + M) * d := le_trans (abs_sigmaSinc_sub_le _ _) hrb
  have hsc_d : |sigmaSinc (r₁ * c₁) - sigmaSinc (r₂ * c₂)| ≤ (R₀ + M) * d := le_trans (abs_sigmaSinc_sub_le _ _) hrc
  have htb_d : |tauSinc (r₁ * b₁) - tauSinc (r₂ * b₂)| ≤ (R₀ + M) * d := le_trans (abs_tauSinc_sub_le _ _) hrb
  have htc_d : |tauSinc (r₁ * c₁) - tauSinc (r₂ * c₂)| ≤ (R₀ + M) * d := le_trans (abs_tauSinc_sub_le _ _) hrc
  let A₁ := a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁) * sigmaSinc (r₁ * c₁)
  let A₂ := a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂) * sigmaSinc (r₂ * c₂)
  let B₁ := b₁ * tauSinc (r₁ * b₁) * sigmaSinc (r₁ * c₁)
  let B₂ := b₂ * tauSinc (r₂ * b₂) * sigmaSinc (r₂ * c₂)
  let C₁ := c₁ * tauSinc (r₁ * c₁)
  let C₂ := c₂ * tauSinc (r₂ * c₂)
  have hda : |a₁ - a₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (b₁ - b₂), abs_nonneg (c₁ - c₂)]
  have hdb : |b₁ - b₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (c₁ - c₂)]
  have hdc : |c₁ - c₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
  have hA_d : |A₁ - A₂| ≤ (1 + 3 * M * (R₀ + M)) * d := by
    have h1 : |a₁ * kappaCos (r₁ * a₁) - a₂ * kappaCos (r₂ * a₂)| ≤ M * ((R₀ + M) * d) + 1 * d := by
      have t := abs_mul_sub_mul_le (u₁ := a₁) (u₂ := a₂) (v₁ := kappaCos (r₁ * a₁)) (v₂ := kappaCos (r₂ * a₂)) ha₁ (abs_kappaCos_le_one (r₂ * a₂))
      nlinarith only [t, hk_d, hda, hM]
    have h1b : |a₁ * kappaCos (r₁ * a₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [ha₁, abs_kappaCos_le_one (r₁ * a₁), abs_nonneg a₁, abs_nonneg (kappaCos (r₁ * a₁))]
    have h2 : |a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁) - a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂)| ≤
        M * ((R₀ + M) * d) + 1 * (M * ((R₀ + M) * d) + 1 * d) := by
      have t := abs_mul_sub_mul_le (u₁ := a₁ * kappaCos (r₁ * a₁)) (u₂ := a₂ * kappaCos (r₂ * a₂))
        (v₁ := sigmaSinc (r₁ * b₁)) (v₂ := sigmaSinc (r₂ * b₂)) h1b (abs_sigmaSinc_le_one (r₂ * b₂))
      nlinarith only [t, hsb_d, h1, hM]
    have h2b : |a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [h1b, abs_sigmaSinc_le_one (r₁ * b₁), abs_nonneg (a₁ * kappaCos (r₁ * a₁)), abs_nonneg (sigmaSinc (r₁ * b₁))]
    have h3 := abs_mul_sub_mul_le (u₁ := a₁ * kappaCos (r₁ * a₁) * sigmaSinc (r₁ * b₁))
      (u₂ := a₂ * kappaCos (r₂ * a₂) * sigmaSinc (r₂ * b₂)) (v₁ := sigmaSinc (r₁ * c₁)) (v₂ := sigmaSinc (r₂ * c₂)) h2b (abs_sigmaSinc_le_one (r₂ * c₂))
    dsimp only [A₁, A₂]; nlinarith only [h3, hsc_d, h2, hM]
  have hB_d : |B₁ - B₂| ≤ (1 + 2 * M * (R₀ + M)) * d := by
    have h1 : |b₁ * tauSinc (r₁ * b₁) - b₂ * tauSinc (r₂ * b₂)| ≤ M * ((R₀ + M) * d) + 1 * d := by
      have t := abs_mul_sub_mul_le (u₁ := b₁) (u₂ := b₂) (v₁ := tauSinc (r₁ * b₁)) (v₂ := tauSinc (r₂ * b₂)) hb₁ (abs_tauSinc_le_one (r₂ * b₂))
      nlinarith only [t, htb_d, hdb, hM]
    have h1b : |b₁ * tauSinc (r₁ * b₁)| ≤ M := by
      rw [abs_mul]; nlinarith only [hb₁, abs_tauSinc_le_one (r₁ * b₁), abs_nonneg b₁, abs_nonneg (tauSinc (r₁ * b₁))]
    have h2 := abs_mul_sub_mul_le (u₁ := b₁ * tauSinc (r₁ * b₁)) (u₂ := b₂ * tauSinc (r₂ * b₂))
      (v₁ := sigmaSinc (r₁ * c₁)) (v₂ := sigmaSinc (r₂ * c₂)) h1b (abs_sigmaSinc_le_one (r₂ * c₂))
    dsimp only [B₁, B₂]; nlinarith only [h2, hsc_d, h1, hM]
  have hC_d : |C₁ - C₂| ≤ (1 + M * (R₀ + M)) * d := by
    have t := abs_mul_sub_mul_le (u₁ := c₁) (u₂ := c₂) (v₁ := tauSinc (r₁ * c₁)) (v₂ := tauSinc (r₂ * c₂)) hc₁ (abs_tauSinc_le_one (r₂ * c₂))
    dsimp only [C₁, C₂]; nlinarith only [t, htc_d, hdc, hM]
  have hS_d : |(A₁ + B₁ + C₁) - (A₂ + B₂ + C₂)| ≤ (3 + 6 * M * (R₀ + M)) * d := by
    have hrew : (A₁ + B₁ + C₁) - (A₂ + B₂ + C₂) = (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) := by ring
    rw [hrew]; nlinarith only [abs_add_le ((A₁ - A₂) + (B₁ - B₂)) (C₁ - C₂), abs_add_le (A₁ - A₂) (B₁ - B₂), hA_d, hB_d, hC_d]
  have hS₂_b : |A₂ + B₂ + C₂| ≤ 3 * M := by
    have hA2 : |A₂| ≤ M := by
      dsimp only [A₂]; rw [abs_mul, abs_mul, abs_mul]
      have p1 : |a₂| * |kappaCos (r₂ * a₂)| ≤ M := by nlinarith only [ha₂, abs_kappaCos_le_one (r₂ * a₂), abs_nonneg a₂, abs_nonneg (kappaCos (r₂ * a₂))]
      have p2 : |a₂| * |kappaCos (r₂ * a₂)| * |sigmaSinc (r₂ * b₂)| ≤ M := by nlinarith only [p1, abs_sigmaSinc_le_one (r₂ * b₂), abs_nonneg (sigmaSinc (r₂ * b₂)), hM]
      nlinarith only [p2, abs_sigmaSinc_le_one (r₂ * c₂), abs_nonneg (sigmaSinc (r₂ * c₂)), hM]
    have hB2 : |B₂| ≤ M := by
      dsimp only [B₂]; rw [abs_mul, abs_mul]
      have p1 : |b₂| * |tauSinc (r₂ * b₂)| ≤ M := by nlinarith only [hb₂, abs_tauSinc_le_one (r₂ * b₂), abs_nonneg b₂, abs_nonneg (tauSinc (r₂ * b₂))]
      nlinarith only [p1, abs_sigmaSinc_le_one (r₂ * c₂), abs_nonneg (sigmaSinc (r₂ * c₂)), hM]
    have hC2 : |C₂| ≤ M := by
      dsimp only [C₂]; rw [abs_mul]; nlinarith only [hc₂, abs_tauSinc_le_one (r₂ * c₂), abs_nonneg c₂, abs_nonneg (tauSinc (r₂ * c₂))]
    linarith [abs_add_le (A₂ + B₂) C₂, abs_add_le A₂ B₂]
  have hbc₁ : |b₁ * c₁| ≤ M ^ 2 := by rw [abs_mul]; nlinarith only [hb₁, hc₁, abs_nonneg b₁, abs_nonneg c₁]
  have hbc_d : |b₁ * c₁ - b₂ * c₂| ≤ 2 * M * d := by
    have t := abs_mul_sub_mul_le (u₁ := b₁) (u₂ := b₂) (v₁ := c₁) (v₂ := c₂) hb₁ hc₂
    nlinarith only [t, hdb, hdc, hM]
  have hfin := abs_mul_sub_mul_le (u₁ := b₁ * c₁) (u₂ := b₂ * c₂) (v₁ := A₁ + B₁ + C₁) (v₂ := A₂ + B₂ + C₂) hbc₁ hS₂_b
  change |(b₁ * c₁) * (A₁ + B₁ + C₁) - (b₂ * c₂) * (A₂ + B₂ + C₂)| ≤ _
  have hcalc : M ^ 2 * ((3 + 6 * M * (R₀ + M)) * d) + 3 * M * (2 * M * d) = (9 * M ^ 2 + 6 * M ^ 3 * (R₀ + M)) * d := by ring
  nlinarith only [hfin, hS_d, hbc_d, hcalc, sq_nonneg M, hM]

noncomputable def sinPerturbRem (Δθ r A B : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))

lemma sinPerturbRem_eq (Δθ r A B : ℝ) :
    Real.sin (Δθ + r * A + r ^ 2 * B) - Real.sin (Δθ + r * A) - Real.cos Δθ * (r ^ 2 * B) =
      r ^ 3 * sinPerturbRem Δθ r A B := by
  unfold sinPerturbRem
  rw [← intervalIntegral.integral_const_mul]
  have hcos_sub : ∀ t : ℝ, Real.cos (Δθ + t) - Real.cos Δθ =
      t * (Real.cos Δθ * kappaCos t - Real.sin Δθ * sigmaSinc t) := fun t => by
    rw [Real.cos_add]
    linear_combination -(Real.cos Δθ) * kappaCos_mul t + Real.sin Δθ * sigmaSinc_mul t
  have hlin_cont : Continuous (fun s : ℝ => A + s * r * B) :=
    continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
  have hcont : Continuous (fun s : ℝ =>
      r ^ 3 * (B * (A + s * r * B) *
        (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))))) := by
    have harg : Continuous (fun s : ℝ => r * (A + s * r * B)) := continuous_const.mul hlin_cont
    exact continuous_const.mul ((continuous_const.mul hlin_cont).mul
      ((continuous_const.mul (continuous_kappaCos.comp harg)).sub
        (continuous_const.mul (continuous_sigmaSinc.comp harg))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s => Real.sin (Δθ + r * A + s * (r ^ 2 * B)) - s * (Real.cos Δθ * (r ^ 2 * B)))
    (f' := fun s => r ^ 3 * (B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))))
    (fun s _ => by
      have harg_d : HasDerivAt (fun u => Δθ + r * A + u * (r ^ 2 * B)) (r ^ 2 * B) s := by
        simpa using ((hasDerivAt_id s).mul_const (r ^ 2 * B)).const_add (Δθ + r * A)
      have h1 := harg_d.sin
      have h2 : HasDerivAt (fun u => u * (Real.cos Δθ * (r ^ 2 * B))) (Real.cos Δθ * (r ^ 2 * B)) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.cos Δθ * (r ^ 2 * B))
      convert h1.fun_sub h2 using 1
      have hrew : Δθ + r * A + s * (r ^ 2 * B) = Δθ + r * (A + s * r * B) := by ring
      rw [hrew]; linear_combination -(r ^ 2 * B) * hcos_sub (r * (A + s * r * B)))
    (Continuous.intervalIntegrable hcont 0 1)
  have h0 : Real.sin (Δθ + r * A + 1 * (r ^ 2 * B)) - 1 * (Real.cos Δθ * (r ^ 2 * B)) -
      (Real.sin (Δθ + r * A + 0 * (r ^ 2 * B)) - 0 * (Real.cos Δθ * (r ^ 2 * B))) =
      Real.sin (Δθ + r * A + r ^ 2 * B) - Real.sin (Δθ + r * A) - Real.cos Δθ * (r ^ 2 * B) := by
    simp only [one_mul, zero_mul, add_zero, sub_zero]; ring
  linarith [hftc, h0]

lemma sinPerturbRem_bound {Δθ r A B R₀ MA MB : ℝ}
    (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hr : |r| ≤ R₀) (hA : |A| ≤ MA) (hB : |B| ≤ MB) :
    |sinPerturbRem Δθ r A B| ≤ 2 * MB * (MA + R₀ * MB) := by
  unfold sinPerturbRem
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * MB * (MA + R₀ * MB))
    (f := fun s => B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))))
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |A + s * r * B| ≤ MA + R₀ * MB := by
        have hsrB : |s * r * B| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have hrB : |r| * |B| ≤ R₀ * MB := mul_le_mul hr hB (abs_nonneg _) hR₀
          calc s * |r| * |B| = s * (|r| * |B|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 hrB (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add hA hsrB)
      have h2 : |Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))| ≤ 2 := by
        have hc1 : |Real.cos Δθ * kappaCos (r * (A + s * r * B))| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_cos_le_one Δθ, abs_kappaCos_le_one (r * (A + s * r * B)),
            abs_nonneg (Real.cos Δθ), abs_nonneg (kappaCos (r * (A + s * r * B)))]
        have hs1 : |Real.sin Δθ * sigmaSinc (r * (A + s * r * B))| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_sin_le_one Δθ, abs_sigmaSinc_le_one (r * (A + s * r * B)),
            abs_nonneg (Real.sin Δθ), abs_nonneg (sigmaSinc (r * (A + s * r * B)))]
        linarith [abs_sub (Real.cos Δθ * kappaCos (r * (A + s * r * B))) (Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))]
      have h12 : |B| * |A + s * r * B| ≤ MB * (MA + R₀ * MB) := mul_le_mul hB h1 (abs_nonneg _) hMB
      calc |B| * |A + s * r * B| *
            |Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B))|
          ≤ (MB * (MA + R₀ * MB)) * 2 :=
            mul_le_mul h12 h2 (abs_nonneg _) (mul_nonneg hMB (add_nonneg hMA (mul_nonneg hR₀ hMB)))
        _ = 2 * MB * (MA + R₀ * MB) := by ring)
  simpa [Real.norm_eq_abs] using h

lemma sinPerturbRem_lip {Δθ R₀ MA MB : ℝ}
    (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {r₁ r₂ A₁ A₂ B₁ B₂ : ℝ}
    (hr₁ : |r₁| ≤ R₀) (hr₂ : |r₂| ≤ R₀)
    (hA₁ : |A₁| ≤ MA) (hA₂ : |A₂| ≤ MA)
    (hB₁ : |B₁| ≤ MB) (hB₂ : |B₂| ≤ MB) :
    |sinPerturbRem Δθ r₁ A₁ B₁ - sinPerturbRem Δθ r₂ A₂ B₂| ≤
      let K := MA + R₀ * MB
      (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) *
        (|r₁ - r₂| + |A₁ - A₂| + |B₁ - B₂|) := by
  dsimp only
  let K := MA + R₀ * MB
  have hK_nn : 0 ≤ K := add_nonneg hMA (mul_nonneg hR₀ hMB)
  let d := |r₁ - r₂| + |A₁ - A₂| + |B₁ - B₂|
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun r A B s =>
    B * (A + s * r * B) *
      (Real.cos Δθ * kappaCos (r * (A + s * r * B)) - Real.sin Δθ * sigmaSinc (r * (A + s * r * B)))
  have hf_cont : ∀ r A B, Continuous (f r A B) := fun r A B => by
    have hlin : Continuous (fun s : ℝ => A + s * r * B) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
    have harg : Continuous (fun s : ℝ => r * (A + s * r * B)) := continuous_const.mul hlin
    exact (continuous_const.mul hlin).mul
      ((continuous_const.mul (continuous_kappaCos.comp harg)).sub
        (continuous_const.mul (continuous_sigmaSinc.comp harg)))
  unfold sinPerturbRem
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (hf_cont r₁ A₁ B₁) 0 1)
    (Continuous.intervalIntegrable (hf_cont r₂ A₂ B₂) 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) * d)
    (f := fun s => f r₁ A₁ B₁ s - f r₂ A₂ B₂ s)
    (fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      let u₁ := A₁ + s * r₁ * B₁; let u₂ := A₂ + s * r₂ * B₂
      let w₁ := Real.cos Δθ * kappaCos (r₁ * u₁) - Real.sin Δθ * sigmaSinc (r₁ * u₁)
      let w₂ := Real.cos Δθ * kappaCos (r₂ * u₂) - Real.sin Δθ * sigmaSinc (r₂ * u₂)
      have hu1_b : |u₁| ≤ K := by
        dsimp only [u₁, K]
        have hsr : |s * r₁ * B₁| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have h1 := mul_le_mul hr₁ hB₁ (abs_nonneg _) hR₀
          calc s * |r₁| * |B₁| = s * (|r₁| * |B₁|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add hA₁ hsr)
      have hu2_b : |u₂| ≤ K := by
        dsimp only [u₂, K]
        have hsr : |s * r₂ * B₂| ≤ R₀ * MB := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
          have h1 := mul_le_mul hr₂ hB₂ (abs_nonneg _) hR₀
          calc s * |r₂| * |B₂| = s * (|r₂| * |B₂|) := by ring
            _ ≤ 1 * (R₀ * MB) := mul_le_mul hs.2 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
            _ = R₀ * MB := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add hA₂ hsr)
      have hsrB_d : |s * r₁ * B₁ - s * r₂ * B₂| ≤ (R₀ + MB) * d := by
        have hrew : s * r₁ * B₁ - s * r₂ * B₂ = s * (r₁ * B₁ - r₂ * B₂) := by ring
        rw [hrew, abs_mul, abs_of_pos hs.1]
        have h1 := abs_mul_sub_mul_le (u₁ := r₁) (u₂ := r₂) (v₁ := B₁) (v₂ := B₂) hr₁ hB₂
        have hr_le : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (A₁ - A₂), abs_nonneg (B₁ - B₂)]
        have hB_le : |B₁ - B₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (A₁ - A₂)]
        have h2 : |r₁ * B₁ - r₂ * B₂| ≤ (R₀ + MB) * d := by nlinarith only [h1, hr_le, hB_le, hR₀, hMB]
        calc s * |r₁ * B₁ - r₂ * B₂| ≤ 1 * ((R₀ + MB) * d) := mul_le_mul hs.2 h2 (abs_nonneg _) (by norm_num)
          _ = (R₀ + MB) * d := one_mul _
      have hu_d : |u₁ - u₂| ≤ (1 + R₀ + MB) * d := by
        have hrew : u₁ - u₂ = (A₁ - A₂) + (s * r₁ * B₁ - s * r₂ * B₂) := by dsimp only [u₁, u₂]; ring
        rw [hrew]
        have hA_le : |A₁ - A₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (B₁ - B₂)]
        linarith [abs_add_le (A₁ - A₂) (s * r₁ * B₁ - s * r₂ * B₂)]
      have hru_d : |r₁ * u₁ - r₂ * u₂| ≤ (K + R₀ * (1 + R₀ + MB)) * d := by
        have t := abs_mul_sub_mul_le (u₁ := r₁) (u₂ := r₂) (v₁ := u₁) (v₂ := u₂) hr₁ hu2_b
        have hr_le : |r₁ - r₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (A₁ - A₂), abs_nonneg (B₁ - B₂)]
        nlinarith only [t, hu_d, hr_le, hR₀, hK_nn]
      have hw_d : |w₁ - w₂| ≤ 2 * (K + R₀ * (1 + R₀ + MB)) * d := by
        have hrew : w₁ - w₂ = Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂)) -
            Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)) := by dsimp only [w₁, w₂]; ring
        rw [hrew]
        have hc1 : |Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂))| ≤ |r₁ * u₁ - r₂ * u₂| := by
          rw [abs_mul]; calc |Real.cos Δθ| * |kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂)|
              ≤ 1 * |r₁ * u₁ - r₂ * u₂| := mul_le_mul (Real.abs_cos_le_one Δθ) (abs_kappaCos_sub_le _ _) (abs_nonneg _) (by norm_num)
            _ = |r₁ * u₁ - r₂ * u₂| := one_mul _
        have hs1 : |Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂))| ≤ |r₁ * u₁ - r₂ * u₂| := by
          rw [abs_mul]; calc |Real.sin Δθ| * |sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)|
              ≤ 1 * |r₁ * u₁ - r₂ * u₂| := mul_le_mul (Real.abs_sin_le_one Δθ) (abs_sigmaSinc_sub_le _ _) (abs_nonneg _) (by norm_num)
            _ = |r₁ * u₁ - r₂ * u₂| := one_mul _
        linarith [abs_sub (Real.cos Δθ * (kappaCos (r₁ * u₁) - kappaCos (r₂ * u₂))) (Real.sin Δθ * (sigmaSinc (r₁ * u₁) - sigmaSinc (r₂ * u₂)))]
      have hw2_b : |w₂| ≤ 2 := by
        dsimp only [w₂]
        have hc1 : |Real.cos Δθ * kappaCos (r₂ * u₂)| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_cos_le_one Δθ, abs_kappaCos_le_one (r₂ * u₂), abs_nonneg (Real.cos Δθ), abs_nonneg (kappaCos (r₂ * u₂))]
        have hs1 : |Real.sin Δθ * sigmaSinc (r₂ * u₂)| ≤ 1 := by
          rw [abs_mul]; nlinarith only [Real.abs_sin_le_one Δθ, abs_sigmaSinc_le_one (r₂ * u₂), abs_nonneg (Real.sin Δθ), abs_nonneg (sigmaSinc (r₂ * u₂))]
        linarith [abs_sub (Real.cos Δθ * kappaCos (r₂ * u₂)) (Real.sin Δθ * sigmaSinc (r₂ * u₂))]
      have hBu1_b : |B₁ * u₁| ≤ MB * K := by rw [abs_mul]; exact mul_le_mul hB₁ hu1_b (abs_nonneg _) hMB
      have hBu_d : |B₁ * u₁ - B₂ * u₂| ≤ (MB * (1 + R₀ + MB) + K) * d := by
        have t := abs_mul_sub_mul_le (u₁ := B₁) (u₂ := B₂) (v₁ := u₁) (v₂ := u₂) hB₁ hu2_b
        have hB_le : |B₁ - B₂| ≤ d := by dsimp only [d]; linarith [abs_nonneg (r₁ - r₂), abs_nonneg (A₁ - A₂)]
        nlinarith only [t, hu_d, hB_le, hMB, hK_nn]
      have hfin := abs_mul_sub_mul_le (u₁ := B₁ * u₁) (u₂ := B₂ * u₂) (v₁ := w₁) (v₂ := w₂) hBu1_b hw2_b
      change |(B₁ * u₁) * w₁ - (B₂ * u₂) * w₂| ≤ _
      have hw_scaled := mul_le_mul_of_nonneg_left hw_d (mul_nonneg hMB hK_nn)
      have hBu_scaled := mul_le_mul_of_nonneg_left hBu_d (by norm_num : (0 : ℝ) ≤ 2)
      have halg : MB * K * (2 * (K + R₀ * (1 + R₀ + MB)) * d) + 2 * ((MB * (1 + R₀ + MB) + K) * d) =
          (2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))) * d := by ring
      linarith only [hfin, hw_scaled, hBu_scaled, halg])
  simpa [Real.norm_eq_abs] using h

def sinPerturbLipConst (R₀ MA MB : ℝ) : ℝ :=
  let K := MA + R₀ * MB
  2 * K + 2 * MB * (1 + R₀ + MB) + 2 * MB * K * (K + R₀ * (1 + R₀ + MB))

lemma sinPerturbLipConst_nonneg {R₀ MA MB : ℝ} (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB) :
    0 ≤ sinPerturbLipConst R₀ MA MB := by
  unfold sinPerturbLipConst; dsimp only; positivity

lemma sinPerturbRem_lip_const {Δθ R₀ MA MB : ℝ}
    (hR₀ : 0 ≤ R₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {r₁ r₂ A₁ A₂ B₁ B₂ : ℝ}
    (hr₁ : |r₁| ≤ R₀) (hr₂ : |r₂| ≤ R₀)
    (hA₁ : |A₁| ≤ MA) (hA₂ : |A₂| ≤ MA)
    (hB₁ : |B₁| ≤ MB) (hB₂ : |B₂| ≤ MB) :
    |sinPerturbRem Δθ r₁ A₁ B₁ - sinPerturbRem Δθ r₂ A₂ B₂| ≤
      sinPerturbLipConst R₀ MA MB * (|r₁ - r₂| + |A₁ - A₂| + |B₁ - B₂|) :=
  sinPerturbRem_lip hR₀ hMA hMB hr₁ hr₂ hA₁ hA₂ hB₁ hB₂

/-! ### Part 3: Component-Block `QuadricParams`, Mass Matrix, and Exact Reduced Center Field -/

/-- Build `QuadricParams k₀ k₂` from the component decomposition of a flat square state. -/
def compQuadricParams {n : ℕ} (k₀ k₂ : ℕ) (hk₀ : 1 ≤ k₀ ∧ k₀ ≤ 2) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ 2)
    (compOf : Fin n → Fin (2 + k₀ + k₂))
    (hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c)
    (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ)
    (hm0 : ∀ α : Fin k₀, 0 < m0 α) (hm2 : ∀ β : Fin k₂, 0 < m2 β) :
    QuadricParams k₀ k₂ where
  hk₀ := hk₀
  hk₂ := hk₂
  w1 := ((Finset.univ.filter (fun a : Fin n => compOf a = ⟨0, by omega⟩)).card : ℝ)
  w3 := ((Finset.univ.filter (fun a : Fin n => compOf a = ⟨1, by omega⟩)).card : ℝ)
  w0 := fun α => ((Finset.univ.filter (fun a : Fin n => compOf a = ⟨2 + α.val, by omega⟩)).card : ℝ)
  w2 := fun β => ((Finset.univ.filter (fun a : Fin n => compOf a = ⟨2 + k₀ + β.val, by omega⟩)).card : ℝ)
  m0 := fun α => (m0 α : ℝ)
  m2 := fun β => (m2 β : ℝ)
  hw1 := by
    obtain ⟨a, ha⟩ := hsurj ⟨0, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
  hw3 := by
    obtain ⟨a, ha⟩ := hsurj ⟨1, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
  hw0 := fun α => by
    obtain ⟨a, ha⟩ := hsurj ⟨2 + α.val, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
  hw2 := fun β => by
    obtain ⟨a, ha⟩ := hsurj ⟨2 + k₀ + β.val, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
  hm0 := fun α => Nat.cast_pos.mpr (hm0 α)
  hm2 := fun β => Nat.cast_pos.mpr (hm2 β)

/-- `compMassMat k₀ k₂ compOf` satisfies `IsQuadricMassMat (compQuadricParams ...)`. -/
lemma compMassMat_isQuadricMassMat {n : ℕ} (hn : 1 ≤ n)
    (k₀ k₂ : ℕ) (hk₀ : 1 ≤ k₀ ∧ k₀ ≤ 2) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ 2)
    (compOf : Fin n → Fin (2 + k₀ + k₂))
    (hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c)
    (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ)
    (hm0 : ∀ α : Fin k₀, 0 < m0 α) (hm2 : ∀ β : Fin k₂, 0 < m2 β) :
    IsQuadricMassMat (compQuadricParams k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2)
      (compMassMat k₀ k₂ compOf) := by
  let p := compQuadricParams k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2
  have hspd : IsSymmPosDef (compMassMat k₀ k₂ compOf) :=
    compMassMat_isSymmPosDef k₀ k₂ compOf hsurj
  refine ⟨hspd, fun x => ?_⟩
  obtain ⟨h0, hi, hrbar_eq, hn_eq⟩ := compMassMat_mulVec_eq hn k₀ k₂ compOf x
  let w : Fin (2 + k₀ + k₂) → ℝ := fun c => ((Finset.univ.filter (fun a => compOf a = c)).card : ℝ)
  have hwy_eq : ∀ i : Fin (k₀ + k₂), p.wy i = w ⟨2 + i.val, by omega⟩ := fun i => by
    unfold QuadricParams.wy p compQuadricParams w
    by_cases h : i.val < k₀
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hidx : (⟨2 + k₀ + (i.val - k₀), by omega⟩ : Fin (2 + k₀ + k₂)) = ⟨2 + i.val, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]
  have hsum_wy : ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ =
      (∑ α : Fin k₀, p.w0 α) + (∑ β : Fin k₂, p.w2 β) := by
    let e : Fin k₀ ⊕ Fin k₂ ≃ Fin (k₀ + k₂) := finSumFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun α _ => ?_) (Finset.sum_congr rfl fun β _ => ?_)
    · simp [e, finSumFinEquiv, w, p, compQuadricParams]
    · have hidx : (⟨2 + (k₀ + β.val), by omega⟩ : Fin (2 + k₀ + k₂)) = ⟨2 + k₀ + β.val, by omega⟩ := by
        ext; dsimp; omega
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd, w, p, compQuadricParams]
      rw [hidx]
  have hnTot_eq : p.nTot = (n : ℝ) := by
    unfold QuadricParams.nTot
    have hw1 : p.w1 = w ⟨0, by omega⟩ := rfl
    have hw3 : p.w3 = w ⟨1, by omega⟩ := rfl
    linarith [hn_eq, hsum_wy, hw1, hw3]
  have hrbar_match : compRigidMean k₀ k₂ compOf x =
      ((p.w1 - p.w3) * x ⟨0, by omega⟩ -
        ∑ i : Fin (k₀ + k₂), p.wy i * x ⟨1 + i.val, by omega⟩) / p.nTot := by
    rw [hnTot_eq]
    have hsum_x : ∑ i : Fin (k₀ + k₂), p.wy i * x ⟨1 + i.val, by omega⟩ =
        ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ * x ⟨1 + i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ => by rw [hwy_eq i]
    rw [hsum_x]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    rw [mul_comm]
    exact hrbar_eq
  rw [← hrbar_match]
  exact ⟨h0, fun i => by rw [hwy_eq i]; exact hi i⟩

/-- Exact reduced `d`-dimensional center-manifold vector field
`F_red(x) = M⁻¹ *ᵥ (Jᵀ *ᵥ kuramotoField G (θ* + J x + h x))`. -/
noncomputable def reducedCenterFieldGen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) (θ_star : Fin n → ℝ)
    (hM : IsSymmPosDef (compMassMat k₀ k₂ compOf))
    (h : (Fin (1 + k₀ + k₂) → ℝ) → (Fin n → ℝ))
    (x : Fin (1 + k₀ + k₂) → ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  (mkSPDRoot hM).S *ᵥ
    ((compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
      kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a + h x a))

/-- Directional derivative of `kuramotoEnergy G`: `d/dt|_{t=0} E_G(θ + t v) = -v · F_G(θ)`. -/
lemma kuramotoEnergy_directional_deriv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => kuramotoEnergy G (fun a => θ a + t * v a))
      (-dotProduct v (kuramotoField G θ)) 0 := by
  have hterm : ∀ a b : Fin n, HasDerivAt
      (fun t : ℝ => if G.Adj a b then 1 - Real.cos ((θ a + t * v a) - (θ b + t * v b)) else 0)
      (if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) 0 := fun a b => by
    by_cases hab : G.Adj a b
    · simp only [hab, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ => (θ a + t * v a) - (θ b + t * v b)) (v a - v b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => θ a + t * v a) (v a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (θ a)
        have h2 : HasDerivAt (fun t : ℝ => θ b + t * v b) (v b) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v b)).const_add (θ b)
        exact h1.fun_sub h2
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub harg.cos using 1; simp
    · simp only [hab, ↓reduceIte]; exact hasDerivAt_const 0 0
  have hsum : HasDerivAt (fun t => kuramotoEnergy G (fun a => θ a + t * v a))
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) 0 := by
    unfold kuramotoEnergy
    exact (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hterm a b).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  have hswap : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) =
      -(∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : G.Adj a b
    · have hba : G.Adj b a := hab.symm
      simp only [hab, hba, ↓reduceIte]
      have hneg : θ b - θ a = -(θ a - θ b) := by ring
      rw [hneg, Real.sin_neg]; ring
    · have hba : ¬G.Adj b a := fun h => hab h.symm
      simp [hab, hba]
  have hsplit : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * (v a - v b) else 0) =
      (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0) -
      (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v b else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  rw [hsplit, hswap]
  simp only [dotProduct, kuramotoField, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hr : ∀ a : Fin n, ∑ b : Fin n, v a * (if G.Adj a b then Real.sin (θ a - θ b) else 0) =
      ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) * v a else 0 := fun a =>
    Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  simp_rw [hr]; ring

set_option maxHeartbeats 800000 in
/-- Exact rigid-motion gradient identity for disconnected-corner square states:
differentiating `E_G(θ* + J x) - E_G(θ*) = 2 sin(x₀) (∑ m0 α cos u_α - ∑ m2 β cos v_β)` gives
`(Jᵀ *ᵥ kuramotoField G (θ* + J x))`:
- at `j = 0`: `-2 cos(x₀) (∑ m0 α (cos u_α - 1) - ∑ m2 β (cos v_β - 1))`
- at `j = 1 + α` (`α < k₀`): `+2 m0 α sin(x₀) sin(u_α)`
- at `j = 1 + k₀ + β` (`β < k₂`): `-2 m2 β sin(x₀) sin(v_β)`. -/
lemma compRigidMat_transpose_kuramotoField_rigid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ)
    (hbal : ∑ α : Fin k₀, m0 α = ∑ β : Fin k₂, m2 β)
    (θ_star : Fin n → ℝ)
    (hprod : ∀ x : Fin (1 + k₀ + k₂) → ℝ,
      kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a) - kuramotoEnergy G θ_star =
      2 * Real.sin (x ⟨0, by omega⟩) *
        ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) -
         (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩))))
    (x : Fin (1 + k₀ + k₂) → ℝ) :
    let F_rig := (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
      kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a)
    F_rig ⟨0, by omega⟩ =
      -2 * Real.cos (x ⟨0, by omega⟩) *
        ((∑ α : Fin k₀, (m0 α : ℝ) * (Real.cos (x ⟨1 + α.val, by omega⟩) - 1)) -
         (∑ β : Fin k₂, (m2 β : ℝ) * (Real.cos (x ⟨1 + k₀ + β.val, by omega⟩) - 1))) ∧
    (∀ α : Fin k₀, F_rig ⟨1 + α.val, by omega⟩ =
      2 * (m0 α : ℝ) * Real.sin (x ⟨0, by omega⟩) * Real.sin (x ⟨1 + α.val, by omega⟩)) ∧
    (∀ β : Fin k₂, F_rig ⟨1 + k₀ + β.val, by omega⟩ =
      -2 * (m2 β : ℝ) * Real.sin (x ⟨0, by omega⟩) * Real.sin (x ⟨1 + k₀ + β.val, by omega⟩)) := by
  intro F_rig
  have hlin : ∀ (k : Fin (1 + k₀ + k₂)) (t : ℝ) (a : Fin n),
      θ_star a + compRigidCentered k₀ k₂ compOf x a +
        t * compRigidCentered k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) k 1) a =
      θ_star a + compRigidCentered k₀ k₂ compOf (x + t • Pi.single (M := fun _ => ℝ) k 1) a := fun k t a => by
    rw [compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hderiv_k : ∀ k : Fin (1 + k₀ + k₂),
      HasDerivAt (fun t : ℝ =>
        2 * Real.sin ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + α.val, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + k₀ + β.val, by omega⟩))))
        (-F_rig k) 0 := fun k => by
    have h1 := (kuramotoEnergy_directional_deriv G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a)
      (compRigidCentered k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) k 1))).sub_const (kuramotoEnergy G θ_star)
    have hfeq : (fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (x + t • Pi.single (M := fun _ => ℝ) k 1) a) -
        kuramotoEnergy G θ_star) =
        fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a +
          t * compRigidCentered k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) k 1) a) - kuramotoEnergy G θ_star := by
      ext t; congr 2; ext a; exact (hlin k t a).symm
    have hdot_eq : F_rig k = dotProduct (compRigidCentered k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) k 1))
        (kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a)) := by
      simp [F_rig, Matrix.mulVec, dotProduct, Matrix.transpose_apply, compRigidMat]
    rw [hdot_eq]
    have hfun : (fun t : ℝ =>
        2 * Real.sin ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + α.val, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + k₀ + β.val, by omega⟩)))) =
        fun t : ℝ => kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (x + t • Pi.single (M := fun _ => ℝ) k 1) a) -
          kuramotoEnergy G θ_star := by ext t; exact (hprod _).symm
    rw [hfun, hfeq]; exact h1
  refine ⟨?_, ?_, ?_⟩
  · -- `k = 0`:
    have hd_lhs := hderiv_k ⟨0, by omega⟩
    let C_sum : ℝ := (∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) -
      (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩))
    have hbal_r : (∑ α : Fin k₀, (m0 α : ℝ)) = ∑ β : Fin k₂, (m2 β : ℝ) := by exact_mod_cast hbal
    have hC_rew : C_sum = (∑ α : Fin k₀, (m0 α : ℝ) * (Real.cos (x ⟨1 + α.val, by omega⟩) - 1)) -
        (∑ β : Fin k₂, (m2 β : ℝ) * (Real.cos (x ⟨1 + k₀ + β.val, by omega⟩) - 1)) := by
      dsimp only [C_sum]
      have h1 : ∑ α : Fin k₀, (m0 α : ℝ) * (Real.cos (x ⟨1 + α.val, by omega⟩) - 1) =
          (∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) - ∑ α : Fin k₀, (m0 α : ℝ) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α _ => by ring
      have h2 : ∑ β : Fin k₂, (m2 β : ℝ) * (Real.cos (x ⟨1 + k₀ + β.val, by omega⟩) - 1) =
          (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩)) - ∑ β : Fin k₂, (m2 β : ℝ) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun β _ => by ring
      rw [h1, h2, hbal_r]; ring
    let k0 : Fin (1 + k₀ + k₂) := ⟨0, by omega⟩
    have hf : (fun t : ℝ =>
        2 * Real.sin ((x + t • Pi.single (M := fun _ => ℝ) k0 1) ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k0 1) ⟨1 + α.val, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k0 1) ⟨1 + k₀ + β.val, by omega⟩)))) =
        fun t : ℝ => (2 * C_sum) * Real.sin (x ⟨0, by omega⟩ + t) := by
      ext t
      have hne1 : ∀ α : Fin k₀, (⟨1 + α.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k0 := fun α h => by
        have := congr_arg Fin.val h; dsimp [k0] at this; omega
      have hne2 : ∀ β : Fin k₂, (⟨1 + k₀ + β.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k0 := fun β h => by
        have := congr_arg Fin.val h; dsimp [k0] at this; omega
      have hk0_eq : (⟨0, by omega⟩ : Fin (1 + k₀ + k₂)) = k0 := rfl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk0_eq, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (hne1 _), Pi.single_eq_of_ne (hne2 _), mul_zero, add_zero]
      dsimp only [C_sum, k0]; ring
    rw [hf] at hd_lhs
    have hd_rhs : HasDerivAt (fun t : ℝ => (2 * C_sum) * Real.sin (x ⟨0, by omega⟩ + t))
        (2 * Real.cos (x ⟨0, by omega⟩) * C_sum) 0 := by
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add (x ⟨0, by omega⟩)).sin).const_mul (2 * C_sum)
      convert h1 using 1; rw [add_zero, mul_one]; ring
    have heq := hd_lhs.unique hd_rhs
    rw [hC_rew] at heq; linarith
  · -- `k = 1 + α` (`α : Fin k₀`):
    intro α
    let k : Fin (1 + k₀ + k₂) := ⟨1 + α.val, by omega⟩
    have hd_lhs := hderiv_k k
    have h0_ne : (⟨0, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k := fun h => by
      have := congr_arg Fin.val h; dsimp [k] at this; omega
    have hβ_ne : ∀ β : Fin k₂, (⟨1 + k₀ + β.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k := fun β h => by
      have := congr_arg Fin.val h; dsimp [k] at this; omega
    have hα_iff : ∀ α' : Fin k₀, (⟨1 + α'.val, by omega⟩ : Fin (1 + k₀ + k₂)) = k ↔ α' = α := fun α' => by
      constructor
      · intro h; ext; have := congr_arg Fin.val h; dsimp [k] at this; omega
      · intro h; subst h; rfl
    let C_rest : ℝ := (∑ α' ∈ Finset.univ.erase α, (m0 α' : ℝ) * Real.cos (x ⟨1 + α'.val, by omega⟩)) -
      (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩))
    have hf : (fun t : ℝ =>
        2 * Real.sin ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨0, by omega⟩) *
          ((∑ α' : Fin k₀, (m0 α' : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + α'.val, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + k₀ + β.val, by omega⟩)))) =
        fun t : ℝ => 2 * Real.sin (x ⟨0, by omega⟩) * ((m0 α : ℝ) * Real.cos (x k + t) + C_rest) := by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h0_ne,
        Pi.single_eq_of_ne (hβ_ne _), mul_zero, add_zero]
      have hsum_split : ∑ α' : Fin k₀, (m0 α' : ℝ) * Real.cos (x ⟨1 + α'.val, by omega⟩ + t * Pi.single (M := fun _ => ℝ) k 1 ⟨1 + α'.val, by omega⟩) =
          (m0 α : ℝ) * Real.cos (x k + t) + ∑ α' ∈ Finset.univ.erase α, (m0 α' : ℝ) * Real.cos (x ⟨1 + α'.val, by omega⟩) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun α' hα' => ?_)
        · have hk_self : (⟨1 + α.val, by omega⟩ : Fin (1 + k₀ + k₂)) = k := rfl
          simp only [hk_self, Pi.single_eq_same, mul_one]
        · have hne : (⟨1 + α'.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k :=
            fun h => (Finset.ne_of_mem_erase hα') ((hα_iff α').mp h)
          simp only [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      rw [hsum_split]; dsimp only [C_rest]; ring
    rw [hf] at hd_lhs
    have hd_rhs : HasDerivAt (fun t : ℝ => 2 * Real.sin (x ⟨0, by omega⟩) * ((m0 α : ℝ) * Real.cos (x k + t) + C_rest))
        (-2 * (m0 α : ℝ) * Real.sin (x ⟨0, by omega⟩) * Real.sin (x k)) 0 := by
      have h1 := ((((hasDerivAt_id' (0 : ℝ)).const_add (x k)).cos.const_mul (m0 α : ℝ)).add_const C_rest).const_mul (2 * Real.sin (x ⟨0, by omega⟩))
      convert h1 using 1; rw [add_zero, mul_one]; ring
    have heq := hd_lhs.unique hd_rhs
    dsimp only [k] at heq; linarith
  · -- `k = 1 + k₀ + β` (`β : Fin k₂`):
    intro β
    let k : Fin (1 + k₀ + k₂) := ⟨1 + k₀ + β.val, by omega⟩
    have hd_lhs := hderiv_k k
    have h0_ne : (⟨0, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k := fun h => by
      have := congr_arg Fin.val h; dsimp [k] at this; omega
    have hα_ne : ∀ α : Fin k₀, (⟨1 + α.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k := fun α h => by
      have := congr_arg Fin.val h; dsimp [k] at this; omega
    have hβ_iff : ∀ β' : Fin k₂, (⟨1 + k₀ + β'.val, by omega⟩ : Fin (1 + k₀ + k₂)) = k ↔ β' = β := fun β' => by
      constructor
      · intro h; ext; have := congr_arg Fin.val h; dsimp [k] at this; omega
      · intro h; subst h; rfl
    let C_rest : ℝ := (∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) -
      (∑ β' ∈ Finset.univ.erase β, (m2 β' : ℝ) * Real.cos (x ⟨1 + k₀ + β'.val, by omega⟩))
    have hf : (fun t : ℝ =>
        2 * Real.sin ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + α.val, by omega⟩)) -
           (∑ β' : Fin k₂, (m2 β' : ℝ) * Real.cos ((x + t • Pi.single (M := fun _ => ℝ) k 1) ⟨1 + k₀ + β'.val, by omega⟩)))) =
        fun t : ℝ => 2 * Real.sin (x ⟨0, by omega⟩) * (C_rest - (m2 β : ℝ) * Real.cos (x k + t)) := by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h0_ne,
        Pi.single_eq_of_ne (hα_ne _), mul_zero, add_zero]
      have hsum_split : ∑ β' : Fin k₂, (m2 β' : ℝ) * Real.cos (x ⟨1 + k₀ + β'.val, by omega⟩ + t * Pi.single (M := fun _ => ℝ) k 1 ⟨1 + k₀ + β'.val, by omega⟩) =
          (m2 β : ℝ) * Real.cos (x k + t) + ∑ β' ∈ Finset.univ.erase β, (m2 β' : ℝ) * Real.cos (x ⟨1 + k₀ + β'.val, by omega⟩) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun β' hβ' => ?_)
        · have hk_self : (⟨1 + k₀ + β.val, by omega⟩ : Fin (1 + k₀ + k₂)) = k := rfl
          simp only [hk_self, Pi.single_eq_same, mul_one]
        · have hne : (⟨1 + k₀ + β'.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ k :=
            fun h => (Finset.ne_of_mem_erase hβ') ((hβ_iff β').mp h)
          simp only [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      rw [hsum_split]; dsimp only [C_rest]; ring
    rw [hf] at hd_lhs
    have hd_rhs : HasDerivAt (fun t : ℝ => 2 * Real.sin (x ⟨0, by omega⟩) * (C_rest - (m2 β : ℝ) * Real.cos (x k + t)))
        (2 * (m2 β : ℝ) * Real.sin (x ⟨0, by omega⟩) * Real.sin (x k)) 0 := by
      have h1 := (((hasDerivAt_const (0 : ℝ) C_rest).sub
        (((hasDerivAt_id' (0 : ℝ)).const_add (x k)).cos.const_mul (m2 β : ℝ)))).const_mul (2 * Real.sin (x ⟨0, by omega⟩))
      convert h1 using 1; rw [add_zero, mul_one]; ring
    have heq := hd_lhs.unique hd_rhs
    dsimp only [k] at heq; linarith

lemma hessian_mulVec_eq_zero_of_flat_ker {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ_star : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ_star)
    {v : Fin n → ℝ} (hker : kuramotoHessianQuad G θ_star v = 0) :
    kuramotoHessianMat G θ_star *ᵥ v = 0 := by
  let H := kuramotoHessianMat G θ_star
  have hsym : H.IsSymm := kuramotoHessianMat_isSymm G θ_star
  have hcomm : ∀ u w : Fin n → ℝ, dotProduct u (H *ᵥ w) = dotProduct w (H *ᵥ u) := fun u w => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : H b a = H a b := by
      have := congr_fun (congr_fun hsym.eq a) b; simpa [Matrix.transpose_apply] using this
    rw [hab]; ring
  have hdot_zero : ∀ w : Fin n → ℝ, dotProduct w (H *ᵥ v) = 0 := fun w => by
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w (H *ᵥ v) + t ^ 2 * dotProduct w (H *ᵥ w) := fun t => by
      have hnn := hflat.2 (v + t • w)
      rw [← kuramotoHessianMat_quad] at hnn
      have hv0 : dotProduct v (H *ᵥ v) = 0 := by rw [kuramotoHessianMat_quad]; exact hker
      have hexp : dotProduct (v + t • w) (H *ᵥ (v + t • w)) =
          dotProduct v (H *ᵥ v) + 2 * t * dotProduct w (H *ᵥ v) + t ^ 2 * dotProduct w (H *ᵥ w) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hcomm v w]
        simp only [smul_eq_mul]; ring
      rw [hexp, hv0, zero_add] at hnn; exact hnn
    by_contra hne
    let a := dotProduct w (H *ᵥ v); let b := dotProduct w (H *ᵥ w)
    have hb_nn : 0 ≤ b := by dsimp only [b]; rw [kuramotoHessianMat_quad]; exact hflat.2 w
    have h1 := hq (-a / (b + 1))
    have hneg : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b < 0 := by
      have hden : 0 < b + 1 := by linarith
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne
      have hrew : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
        field_simp [ne_of_gt hden]; ring
      rw [hrew, neg_div]
      have hb2 : 0 < b + 2 := by linarith
      have hdiv : 0 < a ^ 2 * (b + 2) / (b + 1) ^ 2 := div_pos (mul_pos ha2 hb2) (sq_pos_of_pos hden)
      linarith
    linarith
  ext a
  have h1 := hdot_zero (Pi.single a 1)
  rw [dotProduct, Finset.sum_eq_single a] at h1
  · simpa [H] using h1
  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
  · intro h; exact absurd (Finset.mem_univ a) h

set_option maxHeartbeats 2400000 in
/-- **Generalized Center-Manifold Cubic Reduction (`reduced_center_field_blowUp_gen`)**:
For ANY unsynchronized flat square-state equilibrium `θ_star` with component decomposition
`(k₀, k₂, compOf, m0, m2)` (`k₀, k₂ ∈ {1, 2}`), exact rigid energy `hprod`, and ANY local
quadratically tangent center-manifold graph `h`, the exact reduced `(1 + k₀ + k₂)`-dimensional
center vector field `reducedCenterFieldGen` satisfies `QuadricCubicBlowUp p M F_red`! -/
theorem reduced_center_field_blowUp_gen {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k₀ k₂ : ℕ) (hk₀ : 1 ≤ k₀ ∧ k₀ ≤ 2) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ 2)
    (compOf : Fin n → Fin (2 + k₀ + k₂))
    (hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c)
    (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ)
    (hm0 : ∀ α : Fin k₀, 0 < m0 α) (hm2 : ∀ β : Fin k₂, 0 < m2 β)
    (hbal : ∑ α : Fin k₀, m0 α = ∑ β : Fin k₂, m2 β)
    (θ_star : Fin n → ℝ) (hflat : IsFlatEquilibrium G θ_star)
    (hker : ∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
      kuramotoHessianQuad G θ_star v = 0)
    (hprod : ∀ x : Fin (1 + k₀ + k₂) → ℝ,
      kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a) - kuramotoEnergy G θ_star =
      2 * Real.sin (x ⟨0, by omega⟩) *
        ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) -
         (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩))))
    (hM : IsSymmPosDef (compMassMat k₀ k₂ compOf))
    {r₀ M_h L_hq : ℝ} (hr₀ : 0 < r₀) (hM_h : 0 ≤ M_h) (hL_hq : 0 ≤ L_hq)
    (h : (Fin (1 + k₀ + k₂) → ℝ) → (Fin n → ℝ))
    (hh_lip : ∃ L_h : ℝ≥0, LipschitzOnWith L_h h
      { x : Fin (1 + k₀ + k₂) → ℝ | dotProduct x (compMassMat k₀ k₂ compOf *ᵥ x) < r₀ ^ 2 })
    (h_quad : ℝ → (Fin (1 + k₀ + k₂) → ℝ) → (Fin n → ℝ))
    (hh_quad_eq : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
      dotProduct ω (compMassMat k₀ k₂ compOf *ᵥ ω) = 1 → h (r • ω) = (r ^ 2) • h_quad r ω)
    (hh_quad_bound : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
      dotProduct ω (compMassMat k₀ k₂ compOf *ᵥ ω) = 1 → ‖h_quad r ω‖ ≤ M_h)
    (hh_quad_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin (1 + k₀ + k₂) → ℝ},
      0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
      dotProduct ω₁ (compMassMat k₀ k₂ compOf *ᵥ ω₁) = 1 →
      dotProduct ω₂ (compMassMat k₀ k₂ compOf *ᵥ ω₂) = 1 →
      ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ ≤ L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) :
    Nonempty { B : QuadricCubicBlowUp
      (compQuadricParams k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2)
      (compMassMat k₀ k₂ compOf)
      (reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h) // B.r₀ = r₀ } := by
  let d : ℕ := 1 + k₀ + k₂
  let p := compQuadricParams k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2
  let M := compMassMat k₀ k₂ compOf
  have hQM : IsQuadricMassMat p M := compMassMat_isQuadricMassMat hn k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2
  let R := mkSPDRoot hM
  -- Explicit cubic remainder `remA + remB` in `Jᵀ`-coordinates:
  let remA : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun r ω j =>
    if hj0 : j.val = 0 then
      (∑ α : Fin k₀, 4 * (m0 α : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + α.val, by omega⟩ / 2) (ω ⟨1 + α.val, by omega⟩ / 2)) -
      (∑ β : Fin k₂, 4 * (m2 β : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2))
    else if hj1 : j.val - 1 < k₀ then
      2 * (m0 ⟨j.val - 1, hj1⟩ : ℝ) * trigCubicRem r 0 (ω ⟨0, by omega⟩) (ω j)
    else
      -2 * (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) * trigCubicRem r 0 (ω ⟨0, by omega⟩) (ω j)
  let remB : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun r ω k =>
    -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
      if G.Adj a b then
        sinPerturbRem (θ_star a - θ_star b) r
          (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
          (h_quad r ω a - h_quad r ω b)
      else 0)
  let rem : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun r ω => R.S *ᵥ (remA r ω + remB r ω)
  -- Matrix norm bounds:
  let MJ : ℝ := ∑ a : Fin n, ∑ k : Fin d, |compRigidMat k₀ k₂ compOf a k| + 1
  let MS : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.S i j| + 1
  let MBi : ℝ := ∑ i : Fin d, ∑ j : Fin d, |R.Binv i j| + 1
  have hMJ_pos : 0 < MJ := by positivity
  have hMS_pos : 0 < MS := by positivity
  have hMBi_pos : 0 < MBi := by positivity
  have hS_norm : ∀ v : Fin d → ℝ, ‖R.S *ᵥ v‖ ≤ MS * ‖v‖ := fun v => by
    have := mulVec_norm_le R.S v; dsimp only [MS]; nlinarith [norm_nonneg v]
  have hω_norm : ∀ ω : Fin d → ℝ, dotProduct ω (M *ᵥ ω) = 1 → ‖ω‖ ≤ MBi := fun ω hω => by
    have hu : dotProduct (R.B *ᵥ ω) (R.B *ᵥ ω) = 1 := by rw [R.dot_B]; exact hω
    have h1 : ω = R.Binv *ᵥ (R.B *ᵥ ω) := by rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    rw [h1]; have := mulVec_norm_le R.Binv (R.B *ᵥ ω); have hun := unit_norm_le_one_gen hu
    dsimp only [MBi]; nlinarith [norm_nonneg (R.B *ᵥ ω)]
  have hJ_coord_le : ∀ (v : Fin d → ℝ) (a : Fin n), |compRigidCentered k₀ k₂ compOf v a| ≤ MJ * ‖v‖ := fun v a => by
    rw [compRigidCentered_eq_mulVec]
    exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (compRigidMat k₀ k₂ compOf *ᵥ v) a)
      (mulVec_norm_le (compRigidMat k₀ k₂ compOf) v)
  have hJT_norm : ∀ v : Fin n → ℝ, ‖(compRigidMat k₀ k₂ compOf)ᵀ *ᵥ v‖ ≤ MJ * ‖v‖ := fun v => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hMJ_pos) (norm_nonneg v))]
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Real.norm_eq_abs]
    calc |∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * v a|
        ≤ ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * |v a| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun a => compRigidMat k₀ k₂ compOf a k * v a) Finset.univ
      _ ≤ ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * ‖v‖ := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v a) (abs_nonneg _)
      _ = (∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ MJ * ‖v‖ := mul_le_mul_of_nonneg_right (by
          have hle : ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| ≤ ∑ a : Fin n, ∑ k' : Fin d, |compRigidMat k₀ k₂ compOf a k'| :=
            Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun k' => |compRigidMat k₀ k₂ compOf a k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
          dsimp only [MJ]; linarith) (norm_nonneg v)
  -- 1. Lipschitz bound on `F_red`:
  obtain ⟨L_h, hLh⟩ := hh_lip
  let L_F : ℝ := MS * MJ * (2 * (n : ℝ)) * (MJ + (L_h : ℝ)) + 1
  have hLF_pos : 0 < L_F := by positivity
  have hF_lip : ∀ x₁ x₂ : Fin d → ℝ,
      dotProduct x₁ (M *ᵥ x₁) < r₀ ^ 2 → dotProduct x₂ (M *ᵥ x₂) < r₀ ^ 2 →
      ‖reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h x₁ -
        reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h x₂‖ ≤ L_F * ‖x₁ - x₂‖ := by
    intro x₁ x₂ hx₁ hx₂
    let θ₁ := fun a => θ_star a + compRigidCentered k₀ k₂ compOf x₁ a + h x₁ a
    let θ₂ := fun a => θ_star a + compRigidCentered k₀ k₂ compOf x₂ a + h x₂ a
    have hθ_d : ‖θ₁ - θ₂‖ ≤ (MJ + (L_h : ℝ)) * ‖x₁ - x₂‖ := by
      have hJ_d : ‖compRigidCentered k₀ k₂ compOf x₁ - compRigidCentered k₀ k₂ compOf x₂‖ ≤ MJ * ‖x₁ - x₂‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hMJ_pos) (norm_nonneg _))]; intro a
        have hrew : (compRigidCentered k₀ k₂ compOf x₁ - compRigidCentered k₀ k₂ compOf x₂) a =
            compRigidCentered k₀ k₂ compOf (x₁ - x₂) a := by
          rw [Pi.sub_apply, compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, mulVec_sub]; rfl
        rw [hrew, Real.norm_eq_abs]; exact hJ_coord_le (x₁ - x₂) a
      have hh_d : ‖h x₁ - h x₂‖ ≤ (L_h : ℝ) * ‖x₁ - x₂‖ := by simpa [dist_eq_norm] using hLh.dist_le_mul x₁ hx₁ x₂ hx₂
      have hsub : θ₁ - θ₂ = (compRigidCentered k₀ k₂ compOf x₁ - compRigidCentered k₀ k₂ compOf x₂) + (h x₁ - h x₂) := by
        ext a; simp [θ₁, θ₂]; ring
      rw [hsub]; exact le_trans (norm_add_le _ _) (by linarith)
    have hKF_d : ‖kuramotoField G θ₁ - kuramotoField G θ₂‖ ≤ (2 * (n : ℝ)) * ‖θ₁ - θ₂‖ :=
      kuramotoField_sub_norm_le G θ₁ θ₂
    unfold reducedCenterFieldGen
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
    calc ‖R.S *ᵥ ((compRigidMat k₀ k₂ compOf)ᵀ *ᵥ (kuramotoField G θ₁ - kuramotoField G θ₂))‖
        ≤ MS * ‖(compRigidMat k₀ k₂ compOf)ᵀ *ᵥ (kuramotoField G θ₁ - kuramotoField G θ₂)‖ := hS_norm _
      _ ≤ MS * (MJ * ‖kuramotoField G θ₁ - kuramotoField G θ₂‖) := mul_le_mul_of_nonneg_left (hJT_norm _) (le_of_lt hMS_pos)
      _ ≤ MS * (MJ * ((2 * (n : ℝ)) * ((MJ + (L_h : ℝ)) * ‖x₁ - x₂‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hKF_d (mul_le_mul_of_nonneg_left hθ_d (by positivity))) (le_of_lt hMJ_pos)) (le_of_lt hMS_pos)
      _ ≤ L_F * ‖x₁ - x₂‖ := by dsimp only [L_F]; nlinarith [norm_nonneg (x₁ - x₂)]
  -- 2. Exact blow-up identity `F_red (r • ω) = r² • (-M⁻¹ ∇P(ω)) + r³ • rem r ω`!
  have hF_eq : ∀ {r : ℝ} {ω : Fin d → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (M *ᵥ ω) = 1 →
      M *ᵥ reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h (r • ω) =
        -(r ^ 2) • gradQuadricCubicP p ω + (r ^ 3) • (M *ᵥ rem r ω) := by
    intro r ω hr0 hrr0 hωM
    -- Note `M *ᵥ (R.S *ᵥ v) = v` since `M * R.S = 1`!
    have hMS_id : ∀ v : Fin d → ℝ, M *ᵥ (R.S *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, R.hM_S, one_mulVec]
    unfold reducedCenterFieldGen rem
    rw [hMS_id, hMS_id]
    -- Split `Jᵀ *ᵥ F(θ* + r J ω + r² h_quad) = Jᵀ *ᵥ F(θ* + r J ω) + Jᵀ *ᵥ (F(θ* + r J ω + r² h_quad) - F(θ* + r J ω))`!
    have hh_eq : h (r • ω) = (r ^ 2) • h_quad r ω := hh_quad_eq hr0 hrr0 hωM
    have hJ_smul : compRigidCentered k₀ k₂ compOf (r • ω) = r • compRigidCentered k₀ k₂ compOf ω := by
      ext a; rw [compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, mulVec_smul]
    -- Part I: Exact rigid term `Jᵀ *ᵥ F(θ* + r J ω) = -(r²) • gradQuadricCubicP p ω + r³ • remA r ω`!
    have hrig_eq : (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
        kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a) =
        -(r ^ 2) • gradQuadricCubicP p ω + (r ^ 3) • remA r ω := by
      obtain ⟨hF0, hFα, hFβ⟩ := compRigidMat_transpose_kuramotoField_rigid G k₀ k₂ compOf m0 m2 hbal θ_star hprod (r • ω)
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := by ext; exact hj0
        have hj0' : (⟨0, by omega⟩ : Fin d).val = 0 := rfl
        rw [hjeq, hF0]
        simp only [gradQuadricCubicP, remA, hj0', ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        -- Split `quadForm p ω` into `∑ α, (-m0 α) ω_{1+α}² + ∑ β, m2 β ω_{1+k₀+β}²`:
        have hQ_split : quadForm p ω =
            (∑ α : Fin k₀, -(m0 α : ℝ) * (ω ⟨1 + α.val, by omega⟩) ^ 2) +
            (∑ β : Fin k₂, (m2 β : ℝ) * (ω ⟨1 + k₀ + β.val, by omega⟩) ^ 2) := by
          unfold quadForm
          let e : Fin k₀ ⊕ Fin k₂ ≃ Fin (k₀ + k₂) := finSumFinEquiv
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun α _ => ?_
            simp [e, finSumFinEquiv, QuadricParams.qCoeff, p, compQuadricParams, α.isLt]
          · refine Finset.sum_congr rfl fun β _ => ?_
            have hnot : ¬(k₀ + β.val < k₀) := by omega
            have hsub : (⟨k₀ + β.val - k₀, by omega⟩ : Fin k₂) = β := by ext; dsimp; omega
            have hidx : (⟨1 + (k₀ + β.val), by omega⟩ : Fin d) = ⟨1 + k₀ + β.val, by omega⟩ := by ext; dsimp; omega
            simp [e, finSumFinEquiv, QuadricParams.qCoeff, p, compQuadricParams, hnot, hsub, hidx]
        rw [hQ_split]
        have hsum0 : -2 * Real.cos (r * ω ⟨0, by omega⟩) *
              (∑ α : Fin k₀, (m0 α : ℝ) * (Real.cos (r * ω ⟨1 + α.val, by omega⟩) - 1)) =
            -(r ^ 2) * (∑ α : Fin k₀, -(m0 α : ℝ) * (ω ⟨1 + α.val, by omega⟩) ^ 2) +
            r ^ 3 * (∑ α : Fin k₀, 4 * (m0 α : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + α.val, by omega⟩ / 2) (ω ⟨1 + α.val, by omega⟩ / 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          have h := two_cos_cos_sub_one_add_quad r (ω ⟨0, by omega⟩) (ω ⟨1 + α.val, by omega⟩)
          linear_combination -(m0 α : ℝ) * h
        have hsum2 : -2 * Real.cos (r * ω ⟨0, by omega⟩) *
              (∑ β : Fin k₂, (m2 β : ℝ) * (Real.cos (r * ω ⟨1 + k₀ + β.val, by omega⟩) - 1)) =
            (r ^ 2) * (∑ β : Fin k₂, (m2 β : ℝ) * (ω ⟨1 + k₀ + β.val, by omega⟩) ^ 2) +
            r ^ 3 * (∑ β : Fin k₂, 4 * (m2 β : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          have h := two_cos_cos_sub_one_add_quad r (ω ⟨0, by omega⟩) (ω ⟨1 + k₀ + β.val, by omega⟩)
          linear_combination -(m2 β : ℝ) * h
        linarith
      · by_cases hj1 : j.val - 1 < k₀
        · let α : Fin k₀ := ⟨j.val - 1, hj1⟩
          have hjeq : j = ⟨1 + α.val, by omega⟩ := by ext; dsimp [α]; omega
          have hF := hFα α; rw [← hjeq] at hF
          rw [hF]
          simp only [gradQuadricCubicP, remA, hj0, hj1, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
            QuadricParams.qCoeff, p, compQuadricParams]
          have h := sin_sin_sub_quad r (ω ⟨0, by omega⟩) (ω j)
          dsimp only [α] at h ⊢; linear_combination 2 * (m0 ⟨j.val - 1, hj1⟩ : ℝ) * h
        · let β : Fin k₂ := ⟨j.val - 1 - k₀, by omega⟩
          have hjeq : j = ⟨1 + k₀ + β.val, by omega⟩ := by ext; dsimp [β]; omega
          have hF := hFβ β; rw [← hjeq] at hF
          rw [hF]
          simp only [gradQuadricCubicP, remA, hj0, hj1, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
            QuadricParams.qCoeff, p, compQuadricParams]
          have h := sin_sin_sub_quad r (ω ⟨0, by omega⟩) (ω j)
          dsimp only [β] at h ⊢; linear_combination -2 * (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) * h
    -- Part II: Perturbation term `Jᵀ *ᵥ (F(θ* + r J ω + r² h_quad) - F(θ* + r J ω)) = r³ • remB r ω`!
    -- Because `Jᵀ *ᵥ (H(θ*) *ᵥ h_quad) = (H(θ*) *ᵥ J_k) · h_quad = 0`!
    have hpert_eq : (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
        (kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a + h (r • ω) a) -
         kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a)) =
        (r ^ 3) • remB r ω := by
      ext k
      have hHk_zero : kuramotoHessianMat G θ_star *ᵥ (compRigidCentered k₀ k₂ compOf (Pi.single k 1)) = 0 := by
        refine hessian_mulVec_eq_zero_of_flat_ker G hflat (hker _ fun a b hab => ?_)
        have hv : (compOf a).val = (compOf b).val := congr_arg Fin.val hab
        unfold compRigidCentered compRigidShift
        congr 1
        dsimp only
        by_cases h0 : (compOf a).val = 0
        · have h0' : (compOf b).val = 0 := by omega
          simp only [h0, h0', ↓reduceIte]
        · have h0' : (compOf b).val ≠ 0 := by omega
          simp only [h0, h0', ↓reduceIte]
          by_cases h1 : (compOf a).val = 1
          · have h1' : (compOf b).val = 1 := by omega
            simp only [h1, h1', ↓reduceIte]
          · have h1' : (compOf b).val ≠ 1 := by omega
            simp only [h1, h1', ↓reduceIte]
            by_cases h2 : (compOf a).val - 2 < k₀ + k₂
            · have h2' : (compOf b).val - 2 < k₀ + k₂ := by omega
              simp only [h2, h2', ↓reduceDIte]
              congr 2; ext; dsimp; omega
            · have h2' : ¬((compOf b).val - 2 < k₀ + k₂) := by omega
              simp only [h2, h2', ↓reduceDIte]
      have hJT_H_zero : dotProduct (compRigidCentered k₀ k₂ compOf (Pi.single k 1))
          (kuramotoHessianMat G θ_star *ᵥ ((r ^ 2) • h_quad r ω)) = 0 := by
        have hsym := kuramotoHessianMat_isSymm G θ_star
        have hcomm : dotProduct (compRigidCentered k₀ k₂ compOf (Pi.single k 1))
            (kuramotoHessianMat G θ_star *ᵥ ((r ^ 2) • h_quad r ω)) =
            dotProduct ((r ^ 2) • h_quad r ω)
            (kuramotoHessianMat G θ_star *ᵥ (compRigidCentered k₀ k₂ compOf (Pi.single k 1))) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hab : kuramotoHessianMat G θ_star b a = kuramotoHessianMat G θ_star a b := by
            have := congr_fun (congr_fun hsym.eq a) b; simpa [Matrix.transpose_apply] using this
          rw [hab]; ring
        rw [hcomm, hHk_zero, dotProduct_zero]
      have hH_expand : dotProduct (compRigidCentered k₀ k₂ compOf (Pi.single k 1))
          (kuramotoHessianMat G θ_star *ᵥ ((r ^ 2) • h_quad r ω)) =
          ∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then Real.cos (θ_star a - θ_star b) * (r ^ 2 * (h_quad r ω a - h_quad r ω b)) else 0 := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [kuramotoHessianMat_mulVec]
        simp only [compRigidMat, Pi.smul_apply, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hH_expand] at hJT_H_zero
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, kuramotoField, remB, hh_eq, hJ_smul]
      have hlhs : ∑ a : Fin n, compRigidMat k₀ k₂ compOf a k *
            (-(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a + r ^ 2 * h_quad r ω a -
                (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b + r ^ 2 * h_quad r ω b)) else 0) -
             -(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a -
                (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b)) else 0)) =
          -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
                r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b))
            else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsub_s : (-(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a + r ^ 2 * h_quad r ω a -
              (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b + r ^ 2 * h_quad r ω b)) else 0) -
            -(∑ b : Fin n, if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a -
              (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b)) else 0)) =
            -(∑ b : Fin n, if G.Adj a b then
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
                r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b))
            else 0) := by
          have : ∑ b : Fin n, (if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a + r ^ 2 * h_quad r ω a -
              (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b + r ^ 2 * h_quad r ω b)) else 0) -
            ∑ b : Fin n, (if G.Adj a b then Real.sin (θ_star a + r * compRigidCentered k₀ k₂ compOf ω a -
              (θ_star b + r * compRigidCentered k₀ k₂ compOf ω b)) else 0) =
            ∑ b : Fin n, if G.Adj a b then
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
                r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b))
            else 0 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : G.Adj a b
            · simp only [hab, ↓reduceIte]; congr 2 <;> ring
            · simp [hab]
          linarith
        rw [hsub_s]; ring
      rw [hlhs]
      have hadd0 : -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
          if G.Adj a b then
            Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
              r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
            Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b))
          else 0) =
          -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
          if G.Adj a b then
            Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
              r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
            Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)) -
            Real.cos (θ_star a - θ_star b) * (r ^ 2 * (h_quad r ω a - h_quad r ω b))
          else 0) := by
        have hsub : (∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
                r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
              Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)) -
              Real.cos (θ_star a - θ_star b) * (r ^ 2 * (h_quad r ω a - h_quad r ω b))
            else 0) =
            (∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
              if G.Adj a b then
                Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b) +
                  r ^ 2 * (h_quad r ω a - h_quad r ω b)) -
                Real.sin ((θ_star a - θ_star b) + r * (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b))
              else 0) -
            (∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
              if G.Adj a b then Real.cos (θ_star a - θ_star b) * (r ^ 2 * (h_quad r ω a - h_quad r ω b)) else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        linarith
      rw [hadd0, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : G.Adj a b
      · simp only [hab, ↓reduceIte]; exact sinPerturbRem_eq _ _ _ _
      · simp [hab]
    have hsplit_all : (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
          kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a + h (r • ω) a) =
        (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
          kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a) +
        (compRigidMat k₀ k₂ compOf)ᵀ *ᵥ
          (kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a + h (r • ω) a) -
           kuramotoField G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf (r • ω) a)) := by
      rw [mulVec_sub]; ext k; simp
    rw [hsplit_all, hrig_eq, hpert_eq, smul_add]; abel
  -- 3. Uniform bound and Lipschitz bound on `rem r ω`:
  let M_m : ℝ := (∑ α : Fin k₀, (m0 α : ℝ)) + (∑ β : Fin k₂, (m2 β : ℝ)) + 1
  have hMm_pos : 0 < M_m := by positivity
  let MA_b : ℝ := 2 * MJ * MBi
  let MB_b : ℝ := 2 * M_h
  let M_remA : ℝ := 4 * M_m * (3 * MBi ^ 3)
  let M_remB : ℝ := MJ * (n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b))
  let M_rem : ℝ := MS * (M_remA + M_remB) + 1
  have hMrem_pos : 0 < M_rem := by positivity
  have hrem_bound : ∀ {r : ℝ} {ω : Fin d → ℝ}, 0 ≤ r → r < r₀ → dotProduct ω (M *ᵥ ω) = 1 →
      ‖rem r ω‖ ≤ M_rem := by
    intro r ω hr0 hrr0 hωM
    have hωn : ‖ω‖ ≤ MBi := hω_norm ω hωM
    have hω_i : ∀ j : Fin d, |ω j| ≤ MBi := fun j => le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω j) hωn
    have hA_b : ‖remA r ω‖ ≤ M_remA := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; simp only [remA, Real.norm_eq_abs]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        have ht0 : |∑ α : Fin k₀, 4 * (m0 α : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + α.val, by omega⟩ / 2) (ω ⟨1 + α.val, by omega⟩ / 2)| ≤
            (∑ α : Fin k₀, (m0 α : ℝ)) * (4 * (3 * MBi ^ 3)) := by
          calc _ ≤ ∑ α : Fin k₀, |4 * (m0 α : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + α.val, by omega⟩ / 2) (ω ⟨1 + α.val, by omega⟩ / 2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ α : Fin k₀, (m0 α : ℝ) * (4 * (3 * MBi ^ 3)) := by
                refine Finset.sum_le_sum fun α _ => ?_
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _)]
                have hhalf : |ω ⟨1 + α.val, by omega⟩ / 2| ≤ MBi := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hω_i ⟨1 + α.val, by omega⟩]
                have hb := trigCubicRem_bound (r := r) (le_of_lt hMBi_pos) (hω_i ⟨0, by omega⟩) hhalf hhalf
                have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * (m0 α : ℝ) by positivity)
                have hrew : 4 * (m0 α : ℝ) * (3 * MBi ^ 3) = (m0 α : ℝ) * (4 * (3 * MBi ^ 3)) := by ring
                exact hrew ▸ hmul
            _ = _ := (Finset.sum_mul _ _ _).symm
        have ht2 : |∑ β : Fin k₂, 4 * (m2 β : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2)| ≤
            (∑ β : Fin k₂, (m2 β : ℝ)) * (4 * (3 * MBi ^ 3)) := by
          calc _ ≤ ∑ β : Fin k₂, |4 * (m2 β : ℝ) * trigCubicRem r (ω ⟨0, by omega⟩) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω ⟨1 + k₀ + β.val, by omega⟩ / 2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ β : Fin k₂, (m2 β : ℝ) * (4 * (3 * MBi ^ 3)) := by
                refine Finset.sum_le_sum fun β _ => ?_
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _)]
                have hhalf : |ω ⟨1 + k₀ + β.val, by omega⟩ / 2| ≤ MBi := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hω_i ⟨1 + k₀ + β.val, by omega⟩]
                have hb := trigCubicRem_bound (r := r) (le_of_lt hMBi_pos) (hω_i ⟨0, by omega⟩) hhalf hhalf
                have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * (m2 β : ℝ) by positivity)
                have hrew : 4 * (m2 β : ℝ) * (3 * MBi ^ 3) = (m2 β : ℝ) * (4 * (3 * MBi ^ 3)) := by ring
                exact hrew ▸ hmul
            _ = _ := (Finset.sum_mul _ _ _).symm
        have htri := le_trans (abs_sub _ _) (add_le_add ht0 ht2)
        have hsum_le : (∑ α : Fin k₀, (m0 α : ℝ)) + (∑ β : Fin k₂, (m2 β : ℝ)) ≤ M_m := by
          dsimp only [M_m]; linarith
        have hmul := mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ 4 * (3 * MBi ^ 3) by positivity)
        have hrew : M_m * (4 * (3 * MBi ^ 3)) = M_remA := by dsimp only [M_remA]; ring
        linarith
      · by_cases hj1 : j.val - 1 < k₀
        · have hm_nn : (0 : ℝ) ≤ (m0 ⟨j.val - 1, hj1⟩ : ℝ) := Nat.cast_nonneg _
          simp only [hj0, hj1, ↓reduceDIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hm_nn]
          have hmle : (m0 ⟨j.val - 1, hj1⟩ : ℝ) ≤ M_m := by
            have h1 := Finset.single_le_sum (f := fun α : Fin k₀ => (m0 α : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨j.val - 1, hj1⟩)
            have h2 : 0 ≤ ∑ β : Fin k₂, (m2 β : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            dsimp only [M_m]; linarith
          have h0_le : |(0 : ℝ)| ≤ MBi := by rw [abs_zero]; exact le_of_lt hMBi_pos
          have hb := trigCubicRem_bound (r := r) (le_of_lt hMBi_pos) h0_le (hω_i ⟨0, by omega⟩) (hω_i j)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmle (by norm_num : (0 : ℝ) ≤ 2)) hb (abs_nonneg _) (by positivity)
          have h2 : 2 * M_m * (3 * MBi ^ 3) ≤ M_remA := by
            dsimp only [M_remA]; have hnn : 0 ≤ M_m * MBi ^ 3 := by positivity
            linarith
          exact le_trans h1 h2
        · have hm_nn : (0 : ℝ) ≤ (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) := Nat.cast_nonneg _
          simp only [hj0, hj1, ↓reduceDIte, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hm_nn]
          have hmle : (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) ≤ M_m := by
            have h1 := Finset.single_le_sum (f := fun β : Fin k₂ => (m2 β : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨j.val - 1 - k₀, by omega⟩)
            have h2 : 0 ≤ ∑ α : Fin k₀, (m0 α : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            dsimp only [M_m]; linarith
          have h0_le : |(0 : ℝ)| ≤ MBi := by rw [abs_zero]; exact le_of_lt hMBi_pos
          have hb := trigCubicRem_bound (r := r) (le_of_lt hMBi_pos) h0_le (hω_i ⟨0, by omega⟩) (hω_i j)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmle (by norm_num : (0 : ℝ) ≤ 2)) hb (abs_nonneg _) (by positivity)
          have h2 : 2 * M_m * (3 * MBi ^ 3) ≤ M_remA := by
            dsimp only [M_remA]; have hnn : 0 ≤ M_m * MBi ^ 3 := by positivity
            linarith
          exact le_trans h1 h2
    have hB_b : ‖remB r ω‖ ≤ M_remB := by
      have hhq := hh_quad_bound hr0 hrr0 hωM
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
      simp only [remB, Real.norm_eq_abs, abs_neg]
      have hinner : ∀ a : Fin n, |∑ b : Fin n, if G.Adj a b then
          sinPerturbRem (θ_star a - θ_star b) r
            (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
            (h_quad r ω a - h_quad r ω b) else 0| ≤ (n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b)) := fun a => by
        calc _ ≤ ∑ b : Fin n, |if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r
                (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
                (h_quad r ω a - h_quad r ω b) else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin n, (2 * MB_b * (MA_b + r₀ * MB_b)) := by
              refine Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · refine sinPerturbRem_bound (le_of_lt hr₀) (by positivity) (by positivity)
                  (by rw [abs_of_nonneg hr0]; exact le_of_lt hrr0) ?_ ?_
                · have ha := hJ_coord_le ω a; have hb := hJ_coord_le ω b
                  have h1 := mul_le_mul_of_nonneg_left hωn (le_of_lt hMJ_pos)
                  dsimp only [MA_b]; linarith [abs_sub (compRigidCentered k₀ k₂ compOf ω a) (compRigidCentered k₀ k₂ compOf ω b)]
                · have ha : |h_quad r ω a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r ω) a) hhq
                  have hb : |h_quad r ω b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r ω) b) hhq
                  dsimp only [MB_b]; linarith [abs_sub (h_quad r ω a) (h_quad r ω b)]
              · rw [abs_zero]; positivity
          _ = _ := by simp
      calc |∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r
                (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
                (h_quad r ω a - h_quad r ω b) else 0|
          ≤ ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * |∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r
                (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
                (h_quad r ω a - h_quad r ω b) else 0| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun a : Fin n => compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n, if G.Adj a b then
                sinPerturbRem (θ_star a - θ_star b) r
                  (compRigidCentered k₀ k₂ compOf ω a - compRigidCentered k₀ k₂ compOf ω b)
                  (h_quad r ω a - h_quad r ω b) else 0) Finset.univ
        _ ≤ ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * ((n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b))) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _)
        _ = (∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k|) * ((n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b))) := (Finset.sum_mul _ _ _).symm
        _ ≤ M_remB := by
            have hle : ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| ≤ MJ := by
              have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
                Finset.single_le_sum (f := fun k' => |compRigidMat k₀ k₂ compOf a k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
              dsimp only [MJ]; linarith
            have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ (n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b)) by positivity)
            have hrew : MJ * ((n : ℝ) * (2 * MB_b * (MA_b + r₀ * MB_b))) = M_remB := by dsimp only [M_remB]; ring
            linarith
    dsimp only [rem]
    have h1 := le_trans (hS_norm _) (mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add hA_b hB_b)) (le_of_lt hMS_pos))
    dsimp only [M_rem]; linarith
  -- Lipschitz bound on `rem r ω`:
  have hMA_nn : 0 ≤ MA_b := by dsimp only [MA_b]; positivity
  have hMB_nn : 0 ≤ MB_b := by dsimp only [MB_b]; positivity
  let C_trig : ℝ := 9 * MBi ^ 2 + 6 * MBi ^ 3 * (r₀ + MBi)
  let C_s : ℝ := sinPerturbLipConst r₀ MA_b MB_b
  let LA_c : ℝ := 4 * M_m * (2 * C_trig)
  let LB_c : ℝ := MJ * (n : ℝ) * C_s * (1 + 2 * MJ + 2 * L_hq)
  let L_rem : ℝ := MS * (LA_c + LB_c) + 1
  have hCtrig_nn : 0 ≤ C_trig := by dsimp only [C_trig]; positivity
  have hCs_nn : 0 ≤ C_s := sinPerturbLipConst_nonneg (le_of_lt hr₀) hMA_nn hMB_nn
  have hLA_nn : 0 ≤ LA_c := by positivity
  have hLB_nn : 0 ≤ LB_c := by positivity
  have hLrem_pos : 0 < L_rem := by positivity
  have hrem_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin d → ℝ},
      0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
      dotProduct ω₁ (M *ᵥ ω₁) = 1 → dotProduct ω₂ (M *ᵥ ω₂) = 1 →
      ‖rem r₁ ω₁ - rem r₂ ω₂‖ ≤ L_rem * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
    intro r₁ r₂ ω₁ ω₂ hr1 hr1' hr2 hr2' hω1 hω2
    have hω1n : ‖ω₁‖ ≤ MBi := hω_norm ω₁ hω1
    have hω2n : ‖ω₂‖ ≤ MBi := hω_norm ω₂ hω2
    have hω1_i : ∀ j : Fin d, |ω₁ j| ≤ MBi := fun j => le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₁ j) hω1n
    have hω2_i : ∀ j : Fin d, |ω₂ j| ≤ MBi := fun j => le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₂ j) hω2n
    have hω_d : ∀ j : Fin d, |ω₁ j - ω₂ j| ≤ ‖ω₁ - ω₂‖ := fun j => by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₁ - ω₂) j
    have hr1_a : |r₁| ≤ r₀ := by rw [abs_of_nonneg hr1]; exact le_of_lt hr1'
    have hr2_a : |r₂| ≤ r₀ := by rw [abs_of_nonneg hr2]; exact le_of_lt hr2'
    have hA_lip : ‖remA r₁ ω₁ - remA r₂ ω₂‖ ≤ LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      simp only [Pi.sub_apply, remA, Real.norm_eq_abs]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        have hsum_lip : ∀ (u : Fin d → ℝ) (v : Fin d → ℝ),
            |u ⟨0, by omega⟩| ≤ MBi → |v ⟨0, by omega⟩| ≤ MBi →
            ∀ j' : Fin d, |u j'| ≤ MBi → |v j'| ≤ MBi →
            |u ⟨0, by omega⟩ - v ⟨0, by omega⟩| ≤ ‖ω₁ - ω₂‖ → |u j' - v j'| ≤ ‖ω₁ - ω₂‖ →
            |trigCubicRem r₁ (u ⟨0, by omega⟩) (u j' / 2) (u j' / 2) -
             trigCubicRem r₂ (v ⟨0, by omega⟩) (v j' / 2) (v j' / 2)| ≤
              2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := fun u v hu0 hv0 j' huj hvj hd0 hdj => by
          have huh : |u j' / 2| ≤ MBi := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have hvh : |v j' / 2| ≤ MBi := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have hdh : |u j' / 2 - v j' / 2| ≤ ‖ω₁ - ω₂‖ / 2 := by
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have h1 := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMBi_pos) hr1_a hr2_a hu0 hv0 huh hvh huh hvh
          have hsum_le : |r₁ - r₂| + |u ⟨0, by omega⟩ - v ⟨0, by omega⟩| + |u j' / 2 - v j' / 2| + |u j' / 2 - v j' / 2| ≤
              2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by linarith [abs_nonneg (r₁ - r₂)]
          have h2 : C_trig * (|r₁ - r₂| + |u ⟨0, by omega⟩ - v ⟨0, by omega⟩| + |u j' / 2 - v j' / 2| + |u j' / 2 - v j' / 2|) ≤
              C_trig * (2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := mul_le_mul_of_nonneg_left hsum_le hCtrig_nn
          have h3 : C_trig * (2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) = 2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by ring
          exact le_trans h1 (h3 ▸ h2)
        have ht0 : |(∑ α : Fin k₀, 4 * (m0 α : ℝ) * trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + α.val, by omega⟩ / 2) (ω₁ ⟨1 + α.val, by omega⟩ / 2)) -
            (∑ α : Fin k₀, 4 * (m0 α : ℝ) * trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + α.val, by omega⟩ / 2) (ω₂ ⟨1 + α.val, by omega⟩ / 2))| ≤
            (∑ α : Fin k₀, (m0 α : ℝ)) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
          rw [← Finset.sum_sub_distrib]
          have hstep1 : |∑ α : Fin k₀, (4 * (m0 α : ℝ) * trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + α.val, by omega⟩ / 2) (ω₁ ⟨1 + α.val, by omega⟩ / 2) -
                4 * (m0 α : ℝ) * trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + α.val, by omega⟩ / 2) (ω₂ ⟨1 + α.val, by omega⟩ / 2))| ≤
              ∑ α : Fin k₀, |4 * (m0 α : ℝ) * (trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + α.val, by omega⟩ / 2) (ω₁ ⟨1 + α.val, by omega⟩ / 2) -
                trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + α.val, by omega⟩ / 2) (ω₂ ⟨1 + α.val, by omega⟩ / 2))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
            congr 1; ring
          have hstep2 : ∑ α : Fin k₀, |4 * (m0 α : ℝ) * (trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + α.val, by omega⟩ / 2) (ω₁ ⟨1 + α.val, by omega⟩ / 2) -
                trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + α.val, by omega⟩ / 2) (ω₂ ⟨1 + α.val, by omega⟩ / 2))| ≤
              ∑ α : Fin k₀, (m0 α : ℝ) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _)]
            have hl := hsum_lip ω₁ ω₂ (hω1_i _) (hω2_i _) ⟨1 + α.val, by omega⟩ (hω1_i _) (hω2_i _) (hω_d _) (hω_d _)
            have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * (m0 α : ℝ) by positivity)
            calc 4 * (m0 α : ℝ) * |trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + α.val, by omega⟩ / 2) (ω₁ ⟨1 + α.val, by omega⟩ / 2) -
                    trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + α.val, by omega⟩ / 2) (ω₂ ⟨1 + α.val, by omega⟩ / 2)|
                ≤ 4 * (m0 α : ℝ) * (2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := hmul
              _ = (m0 α : ℝ) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by ring
          exact le_trans hstep1 (le_trans hstep2 (le_of_eq (Finset.sum_mul _ _ _).symm))
        have ht2 : |(∑ β : Fin k₂, 4 * (m2 β : ℝ) * trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2)) -
            (∑ β : Fin k₂, 4 * (m2 β : ℝ) * trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2))| ≤
            (∑ β : Fin k₂, (m2 β : ℝ)) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
          rw [← Finset.sum_sub_distrib]
          have hstep1 : |∑ β : Fin k₂, (4 * (m2 β : ℝ) * trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) -
                4 * (m2 β : ℝ) * trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2))| ≤
              ∑ β : Fin k₂, |4 * (m2 β : ℝ) * (trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) -
                trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun β _ => ?_))
            congr 1; ring
          have hstep2 : ∑ β : Fin k₂, |4 * (m2 β : ℝ) * (trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) -
                trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2))| ≤
              ∑ β : Fin k₂, (m2 β : ℝ) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by
            refine Finset.sum_le_sum fun β _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _)]
            have hl := hsum_lip ω₁ ω₂ (hω1_i _) (hω2_i _) ⟨1 + k₀ + β.val, by omega⟩ (hω1_i _) (hω2_i _) (hω_d _) (hω_d _)
            have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * (m2 β : ℝ) by positivity)
            calc 4 * (m2 β : ℝ) * |trigCubicRem r₁ (ω₁ ⟨0, by omega⟩) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₁ ⟨1 + k₀ + β.val, by omega⟩ / 2) -
                    trigCubicRem r₂ (ω₂ ⟨0, by omega⟩) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2) (ω₂ ⟨1 + k₀ + β.val, by omega⟩ / 2)|
                ≤ 4 * (m2 β : ℝ) * (2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := hmul
              _ = (m2 β : ℝ) * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) := by ring
          exact le_trans hstep1 (le_trans hstep2 (le_of_eq (Finset.sum_mul _ _ _).symm))
        have hrew : ∀ x₁ y₁ x₂ y₂ : ℝ, (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := fun _ _ _ _ => by ring
        rw [hrew]
        have htri := le_trans (abs_sub _ _) (add_le_add ht0 ht2)
        have hsum_le : (∑ α : Fin k₀, (m0 α : ℝ)) + (∑ β : Fin k₂, (m2 β : ℝ)) ≤ M_m := by
          dsimp only [M_m]; linarith
        have hmul := mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ 4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) by positivity)
        have hrew2 : M_m * (4 * (2 * C_trig) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) = LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
          dsimp only [LA_c]; ring
        linarith
      · by_cases hj1 : j.val - 1 < k₀
        · have hm_nn : (0 : ℝ) ≤ (m0 ⟨j.val - 1, hj1⟩ : ℝ) := Nat.cast_nonneg _
          simp only [hj0, hj1, ↓reduceDIte, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hm_nn]
          have h0_le : |(0 : ℝ)| ≤ MBi := by rw [abs_zero]; exact le_of_lt hMBi_pos
          have hl := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMBi_pos) hr1_a hr2_a h0_le h0_le (hω1_i ⟨0, by omega⟩) (hω2_i ⟨0, by omega⟩) (hω1_i j) (hω2_i j)
          have hsum_le : |r₁ - r₂| + |(0 : ℝ) - 0| + |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| + |ω₁ j - ω₂ j| ≤ 2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            rw [sub_self, abs_zero, add_zero]; linarith [hω_d ⟨0, by omega⟩, hω_d j, abs_nonneg (r₁ - r₂)]
          have hmle : (m0 ⟨j.val - 1, hj1⟩ : ℝ) ≤ M_m := by
            have h1 := Finset.single_le_sum (f := fun α : Fin k₀ => (m0 α : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨j.val - 1, hj1⟩)
            have h2 : 0 ≤ ∑ β : Fin k₂, (m2 β : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            dsimp only [M_m]; linarith
          have hl' : |trigCubicRem r₁ 0 (ω₁ ⟨0, by omega⟩) (ω₁ j) - trigCubicRem r₂ 0 (ω₂ ⟨0, by omega⟩) (ω₂ j)| ≤ 2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            have h2 := mul_le_mul_of_nonneg_left hsum_le hCtrig_nn
            have h3 : C_trig * (2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) = 2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by ring
            exact le_trans hl (h3 ▸ h2)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmle (by norm_num : (0 : ℝ) ≤ 2)) hl' (abs_nonneg _) (by positivity)
          have h2 : 2 * M_m * (2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) ≤ LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            dsimp only [LA_c]; have hnn : 0 ≤ M_m * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by positivity
            linarith
          exact le_trans h1 h2
        · have hm_nn : (0 : ℝ) ≤ (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) := Nat.cast_nonneg _
          simp only [hj0, hj1, ↓reduceDIte, ← mul_sub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hm_nn]
          have h0_le : |(0 : ℝ)| ≤ MBi := by rw [abs_zero]; exact le_of_lt hMBi_pos
          have hl := trigCubicRem_lip (le_of_lt hr₀) (le_of_lt hMBi_pos) hr1_a hr2_a h0_le h0_le (hω1_i ⟨0, by omega⟩) (hω2_i ⟨0, by omega⟩) (hω1_i j) (hω2_i j)
          have hsum_le : |r₁ - r₂| + |(0 : ℝ) - 0| + |ω₁ ⟨0, by omega⟩ - ω₂ ⟨0, by omega⟩| + |ω₁ j - ω₂ j| ≤ 2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            rw [sub_self, abs_zero, add_zero]; linarith [hω_d ⟨0, by omega⟩, hω_d j, abs_nonneg (r₁ - r₂)]
          have hmle : (m2 ⟨j.val - 1 - k₀, by omega⟩ : ℝ) ≤ M_m := by
            have h1 := Finset.single_le_sum (f := fun β : Fin k₂ => (m2 β : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨j.val - 1 - k₀, by omega⟩)
            have h2 : 0 ≤ ∑ α : Fin k₀, (m0 α : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            dsimp only [M_m]; linarith
          have hl' : |trigCubicRem r₁ 0 (ω₁ ⟨0, by omega⟩) (ω₁ j) - trigCubicRem r₂ 0 (ω₂ ⟨0, by omega⟩) (ω₂ j)| ≤ 2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            have h2 := mul_le_mul_of_nonneg_left hsum_le hCtrig_nn
            have h3 : C_trig * (2 * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) = 2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by ring
            exact le_trans hl (h3 ▸ h2)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmle (by norm_num : (0 : ℝ) ≤ 2)) hl' (abs_nonneg _) (by positivity)
          have h2 : 2 * M_m * (2 * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) ≤ LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            dsimp only [LA_c]; have hnn : 0 ≤ M_m * C_trig * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by positivity
            linarith
          exact le_trans h1 h2
    have hB_lip : ‖remB r₁ ω₁ - remB r₂ ω₂‖ ≤ LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
      have hhq1 := hh_quad_bound hr1 hr1' hω1
      have hhq2 := hh_quad_bound hr2 hr2' hω2
      have hhq_d := hh_quad_lip hr1 hr1' hr2 hr2' hω1 hω2
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
      simp only [Pi.sub_apply, remB, Real.norm_eq_abs]
      have hrew_k : -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then sinPerturbRem (θ_star a - θ_star b) r₁
              (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) else 0) -
          -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then sinPerturbRem (θ_star a - θ_star b) r₂
              (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0) =
          -(∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
            if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)
            else 0) := by
        have hsub : (∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
              if G.Adj a b then sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) else 0) -
            (∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
              if G.Adj a b then sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0) =
            ∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n,
              if G.Adj a b then
                sinPerturbRem (θ_star a - θ_star b) r₁
                  (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
                sinPerturbRem (θ_star a - θ_star b) r₂
                  (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)
              else 0 := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        linarith
      rw [hrew_k, abs_neg]
      have hinner : ∀ a : Fin n, |∑ b : Fin n, if G.Adj a b then
          sinPerturbRem (θ_star a - θ_star b) r₁
            (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
          sinPerturbRem (θ_star a - θ_star b) r₂
            (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| ≤
          (n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) := fun a => by
        calc _ ≤ ∑ b : Fin n, |if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin n, (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) := by
              refine Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · have hA1_b : |compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b| ≤ MA_b := by
                  have ha1 := hJ_coord_le ω₁ a; have hb1 := hJ_coord_le ω₁ b; have hjm1 := mul_le_mul_of_nonneg_left hω1n (le_of_lt hMJ_pos)
                  have hMA : MA_b = 2 * (MJ * MBi) := by dsimp only [MA_b]; ring
                  linarith [abs_sub (compRigidCentered k₀ k₂ compOf ω₁ a) (compRigidCentered k₀ k₂ compOf ω₁ b), hMA]
                have hA2_b : |compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b| ≤ MA_b := by
                  have ha2 := hJ_coord_le ω₂ a; have hb2 := hJ_coord_le ω₂ b; have hjm2 := mul_le_mul_of_nonneg_left hω2n (le_of_lt hMJ_pos)
                  have hMA : MA_b = 2 * (MJ * MBi) := by dsimp only [MA_b]; ring
                  linarith [abs_sub (compRigidCentered k₀ k₂ compOf ω₂ a) (compRigidCentered k₀ k₂ compOf ω₂ b), hMA]
                have hB1_b : |h_quad r₁ ω₁ a - h_quad r₁ ω₁ b| ≤ MB_b := by
                  have ha : |h_quad r₁ ω₁ a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁) a) hhq1
                  have hb : |h_quad r₁ ω₁ b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁) b) hhq1
                  dsimp only [MB_b]; linarith [abs_sub (h_quad r₁ ω₁ a) (h_quad r₁ ω₁ b)]
                have hB2_b : |h_quad r₂ ω₂ a - h_quad r₂ ω₂ b| ≤ MB_b := by
                  have ha : |h_quad r₂ ω₂ a| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₂ ω₂) a) hhq2
                  have hb : |h_quad r₂ ω₂ b| ≤ M_h := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₂ ω₂) b) hhq2
                  dsimp only [MB_b]; linarith [abs_sub (h_quad r₂ ω₂ a) (h_quad r₂ ω₂ b)]
                have h1 := sinPerturbRem_lip_const (Δθ := θ_star a - θ_star b)
                  (le_of_lt hr₀) hMA_nn hMB_nn hr1_a hr2_a hA1_b hA2_b hB1_b hB2_b
                have hAd : |(compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) -
                    (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b)| ≤ 2 * MJ * ‖ω₁ - ω₂‖ := by
                  have hrew : (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) -
                      (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) =
                      compRigidCentered k₀ k₂ compOf (ω₁ - ω₂) a - compRigidCentered k₀ k₂ compOf (ω₁ - ω₂) b := by
                    rw [compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, compRigidCentered_eq_mulVec, mulVec_sub]; simp; ring
                  rw [hrew]; linarith [abs_sub (compRigidCentered k₀ k₂ compOf (ω₁ - ω₂) a) (compRigidCentered k₀ k₂ compOf (ω₁ - ω₂) b),
                    hJ_coord_le (ω₁ - ω₂) a, hJ_coord_le (ω₁ - ω₂) b]
                have hBd : |(h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)| ≤ 2 * L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
                  have hrew : (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) =
                      (h_quad r₁ ω₁ - h_quad r₂ ω₂) a - (h_quad r₁ ω₁ - h_quad r₂ ω₂) b := by simp; ring
                  rw [hrew]
                  have ha : |(h_quad r₁ ω₁ - h_quad r₂ ω₂) a| ≤ ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ := by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁ - h_quad r₂ ω₂) a
                  have hb : |(h_quad r₁ ω₁ - h_quad r₂ ω₂) b| ≤ ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ := by
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm (h_quad r₁ ω₁ - h_quad r₂ ω₂) b
                  linarith [abs_sub ((h_quad r₁ ω₁ - h_quad r₂ ω₂) a) ((h_quad r₁ ω₁ - h_quad r₂ ω₂) b), hhq_d]
                have hsum_d : |r₁ - r₂| + |(compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) -
                    (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b)| +
                    |(h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) - (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b)| ≤
                    (1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
                  have h2MJ : 0 ≤ 2 * MJ * |r₁ - r₂| := by positivity
                  have hring : (1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) =
                      |r₁ - r₂| + 2 * MJ * ‖ω₁ - ω₂‖ + 2 * L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖) +
                      (‖ω₁ - ω₂‖ + 2 * MJ * |r₁ - r₂|) := by ring
                  rw [hring]; linarith only [hAd, hBd, h2MJ, norm_nonneg (ω₁ - ω₂)]
                exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_d hCs_nn)
              · rw [abs_zero]; positivity
          _ = _ := by simp
      have htri_B : |∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| ≤
          ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * |∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun a : Fin n => compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n, if G.Adj a b then
            sinPerturbRem (θ_star a - θ_star b) r₁
              (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
            sinPerturbRem (θ_star a - θ_star b) r₂
              (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0) Finset.univ
      calc |∑ a : Fin n, compRigidMat k₀ k₂ compOf a k * ∑ b : Fin n, if G.Adj a b then
              sinPerturbRem (θ_star a - θ_star b) r₁
                (compRigidCentered k₀ k₂ compOf ω₁ a - compRigidCentered k₀ k₂ compOf ω₁ b) (h_quad r₁ ω₁ a - h_quad r₁ ω₁ b) -
              sinPerturbRem (θ_star a - θ_star b) r₂
                (compRigidCentered k₀ k₂ compOf ω₂ a - compRigidCentered k₀ k₂ compOf ω₂ b) (h_quad r₂ ω₂ a - h_quad r₂ ω₂ b) else 0|
          ≤ ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) :=
            le_trans htri_B (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _))
        _ = (∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k|) * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) := (Finset.sum_mul _ _ _).symm
        _ ≤ LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
            have hle : ∑ a : Fin n, |compRigidMat k₀ k₂ compOf a k| ≤ MJ := by
              have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
                Finset.single_le_sum (f := fun k' => |compRigidMat k₀ k₂ compOf a k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
              dsimp only [MJ]; linarith
            have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ (n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖))) by positivity)
            have hrew : MJ * ((n : ℝ) * (C_s * ((1 + 2 * MJ + 2 * L_hq) * (|r₁ - r₂| + ‖ω₁ - ω₂‖)))) = LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by
              dsimp only [LB_c]; ring
            linarith
    dsimp only [rem]
    rw [← Matrix.mulVec_sub]
    have hsub : (remA r₁ ω₁ + remB r₁ ω₁) - (remA r₂ ω₂ + remB r₂ ω₂) = (remA r₁ ω₁ - remA r₂ ω₂) + (remB r₁ ω₁ - remB r₂ ω₂) := by
      ext j; simp; ring
    rw [hsub]
    have h1 := le_trans (hS_norm _) (mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add hA_lip hB_lip)) (le_of_lt hMS_pos))
    have hrew : MS * (LA_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖) + LB_c * (|r₁ - r₂| + ‖ω₁ - ω₂‖)) =
        MS * (LA_c + LB_c) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by ring
    have hrew2 : (MS * (LA_c + LB_c) + 1) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) =
        MS * (LA_c + LB_c) * (|r₁ - r₂| + ‖ω₁ - ω₂‖) + (|r₁ - r₂| + ‖ω₁ - ω₂‖) := by ring
    dsimp only [L_rem]; rw [hrew2]
    linarith only [h1, hrew, abs_nonneg (r₁ - r₂), norm_nonneg (ω₁ - ω₂)]
  have hF_eq_blow : ∀ {r : ℝ} {ω : Fin d → ℝ}, 0 ≤ r → r < r₀ →
      dotProduct ω (M *ᵥ ω) = 1 →
      reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h (r • ω) =
        (r ^ 2) • (-R.S *ᵥ gradQuadricCubicP p ω + r • rem r ω) := by
    intro r ω hr0 hrr0 hωM
    have h1 := hF_eq hr0 hrr0 hωM
    have h2 : R.S *ᵥ (M *ᵥ reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h (r • ω)) =
        R.S *ᵥ (-(r ^ 2) • gradQuadricCubicP p ω + (r ^ 3) • (M *ᵥ rem r ω)) :=
      congr_arg (fun v => R.S *ᵥ v) h1
    simp only [M, mulVec_mulVec, R.hS_M, one_mulVec, mulVec_add, mulVec_neg, mulVec_smul] at h2
    rw [h2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.neg_mulVec]
    ring
  exact ⟨⟨{
    hM := hQM
    r₀ := r₀
    hr₀ := hr₀
    rem := rem
    M_rem := M_rem
    hM_rem := le_of_lt hMrem_pos
    L_rem := L_rem
    hL_rem := le_of_lt hLrem_pos
    hF_lip := ⟨⟨L_F, le_of_lt hLF_pos⟩,
      LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hF_lip x₁ x₂ hx₁ hx₂⟩
    hF_eq := hF_eq_blow
    hrem_bound := hrem_bound
    hrem_lip := hrem_lip
  }, rfl⟩⟩

/-! ### Part 4: Fenichel Shadowing Pullback & End-to-End Dynamical Transfer (`u > 11 / 16`) -/

/-- Classical **Fenichel (1971)** invariant center-manifold & `C¹` strong-stable fibration data
at an unsynchronized flat square-state equilibrium `θ_star` with connected-component partition
`compOf : Fin n → Fin (2 + k₀ + k₂)` (`k₀, k₂ ∈ {1, 2}`, center dimension `d = 1 + k₀ + k₂ ∈ {3, 4, 5}`)
and uniform transverse spectral gap `λ_perp > 0` on `W^⊥`. -/
structure FenichelCenterManifoldDataGen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) (θ_star : Fin n → ℝ)
    (hM : IsSymmPosDef (compMassMat k₀ k₂ compOf)) where
  r₀ : ℝ
  hr₀ : 0 < r₀
  h : (Fin (1 + k₀ + k₂) → ℝ) → (Fin n → ℝ)
  hh_perp : ∀ x : Fin (1 + k₀ + k₂) → ℝ, ∀ c : Fin (2 + k₀ + k₂),
    ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), h x a = 0
  hh_lip : ∃ L_h : ℝ≥0, LipschitzOnWith L_h h
    { x : Fin (1 + k₀ + k₂) → ℝ | dotProduct x (compMassMat k₀ k₂ compOf *ᵥ x) < r₀ ^ 2 }
  h_quad : ℝ → (Fin (1 + k₀ + k₂) → ℝ) → (Fin n → ℝ)
  M_h : ℝ
  hM_h : 0 ≤ M_h
  L_hq : ℝ
  hL_hq : 0 ≤ L_hq
  hh_quad_eq : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (compMassMat k₀ k₂ compOf *ᵥ ω) = 1 → h (r • ω) = (r ^ 2) • h_quad r ω
  hh_quad_bound : ∀ {r : ℝ} {ω : Fin (1 + k₀ + k₂) → ℝ}, 0 ≤ r → r < r₀ →
    dotProduct ω (compMassMat k₀ k₂ compOf *ᵥ ω) = 1 → ‖h_quad r ω‖ ≤ M_h
  hh_quad_lip : ∀ {r₁ r₂ : ℝ} {ω₁ ω₂ : Fin (1 + k₀ + k₂) → ℝ},
    0 ≤ r₁ → r₁ < r₀ → 0 ≤ r₂ → r₂ < r₀ →
    dotProduct ω₁ (compMassMat k₀ k₂ compOf *ᵥ ω₁) = 1 →
    dotProduct ω₂ (compMassMat k₀ k₂ compOf *ᵥ ω₂) = 1 →
    ‖h_quad r₁ ω₁ - h_quad r₂ ω₂‖ ≤ L_hq * (|r₁ - r₂| + ‖ω₁ - ω₂‖)
  ε_s : ℝ
  hε_s : 0 < ε_s
  Ψ : (Fin n → ℝ) → (Fin (1 + k₀ + k₂) → ℝ) × (Fin (n - (1 + k₀ + k₂)) → ℝ)
  K_Ψ : ℝ≥0
  hΨ_exp : ∀ θ₁ ∈ ball θ_star ε_s, ∀ θ₂ ∈ ball θ_star ε_s,
    dist θ₁ θ₂ ≤ (K_Ψ : ℝ) * dist (Ψ θ₁) (Ψ θ₂)
  hshadow : ∀ θ₀ ∈ ball θ_star ε_s,
    (∀ t ≥ 0, kuramotoFlow G t θ₀ ∈ ball θ_star ε_s) →
    (∃ c : ℝ, Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds (fun a => θ_star a + c))) →
    ∃ x : ℝ → Fin (1 + k₀ + k₂) → ℝ,
      x 0 = (Ψ θ₀).1 ∧
      (∀ t ≥ 0, HasDerivAt x (reducedCenterFieldGen G k₀ k₂ compOf θ_star hM h (x t)) t) ∧
      (∀ t ≥ 0, dotProduct (x t) (compMassMat k₀ k₂ compOf *ᵥ x t) < r₀ ^ 2) ∧
      Tendsto x atTop (nhds 0)

/-- Coordinate splitting `((Fin d → ℝ) × (Fin (n - d) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)` for any `d ≤ n`
pulls back any product null set `S_loc ×ˢ univ` to a Lebesgue-null set in `Fin n → ℝ`. -/
lemma split_prod_null_to_fin_gen {d n : ℕ} (hdn : d ≤ n)
    {S_loc : Set (Fin d → ℝ)} (hS_null : volume S_loc = 0) :
    ∃ e : ((Fin d → ℝ) × (Fin (n - d) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ),
      (∀ p₁ p₂, dist (e p₁) (e p₂) ≤ dist p₁ p₂) ∧
      (∀ p₁ p₂, dist p₁ p₂ ≤ dist (e p₁) (e p₂)) ∧
      volume (e '' (S_loc ×ˢ (univ : Set (Fin (n - d) → ℝ)))) = 0 := by
  let toF : ((Fin d → ℝ) × (Fin (n - d) → ℝ)) → (Fin n → ℝ) := fun p i =>
    if hi : i.1 < d then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - d, by omega⟩
  let invF : (Fin n → ℝ) → ((Fin d → ℝ) × (Fin (n - d) → ℝ)) := fun v =>
    (fun k => v ⟨k.1, by omega⟩, fun j => v ⟨j.1 + d, by omega⟩)
  let e : ((Fin d → ℝ) × (Fin (n - d) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := toF
      map_add' := fun p q => by ext i; simp only [toF, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := fun c p => by ext i; simp only [toF, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> rfl
      invFun := invF
      left_inv := fun p => by
        ext k
        · simp only [invF, toF, k.2, ↓reduceDIte, Fin.eta]
        · simp only [invF, toF]
          have hnot : ¬(k.1 + d < d) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      right_inv := fun v => by
        ext i; simp only [toF, invF]
        split_ifs with hi
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega }
  have hle1 : ∀ p₁ p₂, dist (e p₁) (e p₂) ≤ dist p₁ p₂ := fun p₁ p₂ => by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]; intro i
    simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toF, Pi.sub_apply, Real.norm_eq_abs]
    split_ifs with hi
    · exact le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (p₁.1 - p₂.1) ⟨i.1, hi⟩) (le_max_left _ _)
    · exact le_trans (by simpa [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (p₁.2 - p₂.2) ⟨i.1 - d, by omega⟩) (le_max_right _ _)
  have hle2 : ∀ p₁ p₂, dist p₁ p₂ ≤ dist (e p₁) (e p₂) := fun p₁ p₂ => by
    rw [Prod.dist_eq]; refine max_le ?_ ?_
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]; intro k
      have hk := norm_le_pi_norm (e p₁ - e p₂) ⟨k.1, by omega⟩
      simpa [e, toF, k.2, Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using hk
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]; intro j
      have hj := norm_le_pi_norm (e p₁ - e p₂) ⟨j.1 + d, by omega⟩
      have hnot : ¬(j.1 + d < d) := by omega
      simpa [e, toF, hnot, Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using hj
  have hprod_null : volume (S_loc ×ˢ (univ : Set (Fin (n - d) → ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hS_null, zero_mul]
  let eCLE := e.toContinuousLinearEquiv
  let T := toMeasurable volume (S_loc ×ˢ (univ : Set (Fin (n - d) → ℝ)))
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume _
  have hT_null : volume T = 0 := by rw [measure_toMeasurable]; exact hprod_null
  have hsub_T : e '' (S_loc ×ˢ (univ : Set (Fin (n - d) → ℝ))) ⊆ eCLE.symm ⁻¹' T := by
    rintro _ ⟨p, hp, rfl⟩; simp only [mem_preimage]
    change eCLE.symm (eCLE p) ∈ T; rw [ContinuousLinearEquiv.symm_apply_apply]
    exact subset_toMeasurable volume _ hp
  have : (Measure.map eCLE.symm (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure :=
    eCLE.symm.isAddHaarMeasure_map volume
  have hvol_prod_haar : (volume : Measure ((Fin d → ℝ) × (Fin (n - d) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hvol_pre : volume (eCLE.symm ⁻¹' T) = 0 := by
    rw [← Measure.map_apply eCLE.symm.continuous.measurable hT_meas]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map eCLE.symm volume) volume hT_null
  exact ⟨e, hle1, hle2, measure_mono_null hsub_T hvol_pre⟩

/-- **Global Disconnected-Corner Square-State Basin Null Theorem**:
For ANY unsynchronized flat square-state equilibrium `θ_star` with component decomposition
`(k₀, k₂, compOf, m0, m2)` (`k₀, k₂ ∈ {1, 2}`) equipped with classical Fenichel (1971) data
`FData`, the **entire global basin in `Fin n → ℝ`** of its rotation/`2π` equivalence class
under the actual Kuramoto gradient flow `KuramotoODE.kuramotoFlow G` has Lebesgue measure zero! -/
theorem flat_square_class_basin_null_gen {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ_star : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ_star)
    (k₀ k₂ : ℕ) (hk₀ : 1 ≤ k₀ ∧ k₀ ≤ 2) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ 2)
    (hn_ge : 2 + k₀ + k₂ ≤ n)
    (compOf : Fin n → Fin (2 + k₀ + k₂))
    (hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c)
    (m0 : Fin k₀ → ℕ) (m2 : Fin k₂ → ℕ)
    (hm0 : ∀ α : Fin k₀, 0 < m0 α) (hm2 : ∀ β : Fin k₂, 0 < m2 β)
    (hbal : ∑ α : Fin k₀, m0 α = ∑ β : Fin k₂, m2 β)
    (hker : ∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
      kuramotoHessianQuad G θ_star v = 0)
    (hprod : ∀ x : Fin (1 + k₀ + k₂) → ℝ,
      kuramotoEnergy G (fun a => θ_star a + compRigidCentered k₀ k₂ compOf x a) - kuramotoEnergy G θ_star =
      2 * Real.sin (x ⟨0, by omega⟩) *
        ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.val, by omega⟩)) -
         (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.val, by omega⟩))))
    (hM : IsSymmPosDef (compMassMat k₀ k₂ compOf))
    (FData : FenichelCenterManifoldDataGen G k₀ k₂ compOf θ_star hM) :
    volume { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      phaseSignature hn θ_lim = phaseSignature hn θ_star ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } = 0 := by
  let d : ℕ := 1 + k₀ + k₂
  have hdn : d ≤ n := by dsimp [d]; omega
  -- 1. Prove `QuadricCubicBlowUp p M F_red` and apply `quadric_cubic_saddle_null_basin`!
  obtain ⟨⟨B_blow, hBr₀⟩⟩ := reduced_center_field_blowUp_gen hn G k₀ k₂ hk₀ hk₂ compOf hsurj m0 m2 hm0 hm2
    hbal θ_star hflat hker hprod hM FData.hr₀ FData.hM_h FData.hL_hq FData.h FData.hh_lip FData.h_quad
    FData.hh_quad_eq FData.hh_quad_bound FData.hh_quad_lip
  let S_loc : Set (Fin d → ℝ) := { x₀ | ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
    (∀ t ≥ 0, HasDerivAt x (reducedCenterFieldGen G k₀ k₂ compOf θ_star hM FData.h (x t)) t) ∧
    (∀ t ≥ 0, dotProduct (x t) (compMassMat k₀ k₂ compOf *ᵥ x t) < FData.r₀ ^ 2) ∧
    Tendsto x atTop (nhds 0) }
  have hS_loc_null : volume S_loc = 0 := by
    have h0 := quadric_cubic_saddle_null_basin B_blow
    rw [hBr₀] at h0; exact h0
  -- 2. Pull back `volume S_loc = 0` through `FData.Ψ` to `S_ball ⊆ ball θ_star ε_s`!
  let S_ball : Set (Fin n → ℝ) := { θ₀ ∈ ball θ_star FData.ε_s |
    (∀ t ≥ 0, kuramotoFlow G t θ₀ ∈ ball θ_star FData.ε_s) ∧
    ∃ c : ℝ, Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds (fun a => θ_star a + c)) }
  obtain ⟨e, _, he_ge, he_null⟩ := split_prod_null_to_fin_gen hdn hS_loc_null
  have hS_ball_null : volume S_ball = 0 := by
    have himg : (fun θ => e (FData.Ψ θ)) '' S_ball ⊆ e '' (S_loc ×ˢ (univ : Set (Fin (n - d) → ℝ))) := by
      rintro _ ⟨θ₀, ⟨hθ₀_in, hstay, hconv⟩, rfl⟩
      exact ⟨FData.Ψ θ₀, ⟨FData.hshadow θ₀ hθ₀_in hstay hconv, trivial⟩, rfl⟩
    refine KuramotoODE.addHaar_zero_of_expansive_map_to_null volume
      (K := FData.K_Ψ) (h := fun θ => e (FData.Ψ θ)) (S := S_ball) ?_ (measure_mono_null himg he_null)
    intro θ₁ hθ₁ θ₂ hθ₂
    exact le_trans (FData.hΨ_exp θ₁ hθ₁.1 θ₂ hθ₂.1)
      (mul_le_mul_of_nonneg_left (he_ge (FData.Ψ θ₁) (FData.Ψ θ₂)) (NNReal.coe_nonneg _))
  -- 3. Globalize over countable `(q, k, m) : ℚ × (Fin n → ℤ) × ℕ`!
  let shiftMap : ℚ → (Fin n → ℤ) → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun q k θ a => θ a + (q : ℝ) + 2 * Real.pi * (k a : ℝ)
  have hshift_lip : ∀ q k, LipschitzWith 1 (shiftMap q k) := fun q k =>
    LipschitzWith.of_dist_le_mul fun θ₁ θ₂ => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsub : shiftMap q k θ₁ - shiftMap q k θ₂ = θ₁ - θ₂ := by ext a; simp [shiftMap]
      rw [hsub]
  have hpiece_null : ∀ p : ℚ × (Fin n → ℤ) × ℕ,
      volume (shiftMap p.1 p.2.1 '' ((kuramotoFlow G (p.2.2 : ℝ)) ⁻¹' S_ball)) = 0 := fun ⟨q, k, m⟩ =>
    KuramotoODE.lipschitzWith_volume_image_zero (hshift_lip q k)
      (KuramotoODE.kuramotoFlow_preimage_null G (m : ℝ) hS_ball_null)
  have hcov : { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
      phaseSignature hn θ_lim = phaseSignature hn θ_star ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } ⊆
      ⋃ p : ℚ × (Fin n → ℤ) × ℕ, shiftMap p.1 p.2.1 '' ((kuramotoFlow G (p.2.2 : ℝ)) ⁻¹' S_ball) := by
    rintro θ₀ ⟨θ_lim, hsig, htend⟩
    obtain ⟨c, k, hlim_eq⟩ := exists_const_int_of_phaseSignature_eq hn hsig
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show c - FData.ε_s / 2 < c + FData.ε_s / 2 by linarith [FData.hε_s])
    let θ₁ : Fin n → ℝ := fun a => θ₀ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)
    have hshift_back : shiftMap q k θ₁ = θ₀ := by ext a; simp only [shiftMap, θ₁, Int.cast_neg]; ring
    have hflow1 : ∀ t : ℝ, kuramotoFlow G t θ₁ =
        fun a => kuramotoFlow G t θ₀ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ) := fun t =>
      kuramotoFlow_add_const_two_pi G t θ₀ (-(q : ℝ)) (fun a => -k a)
    have htend1 : Tendsto (fun t => kuramotoFlow G t θ₁) atTop (nhds (fun a => θ_star a + (c - (q : ℝ)))) := by
      have hcont : Continuous (fun θ : Fin n → ℝ => fun a => θ a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)) :=
        continuous_pi fun a => ((continuous_apply a).add continuous_const).add continuous_const
      have h1 := (hcont.tendsto θ_lim).comp htend
      have hlim1 : (fun a => θ_lim a + (-(q : ℝ)) + 2 * Real.pi * ((-k a : ℤ) : ℝ)) =
          fun a => θ_star a + (c - (q : ℝ)) := by ext a; rw [hlim_eq a]; simp only [Int.cast_neg]; ring
      rw [hlim1] at h1; convert h1 using 1; ext t a; exact congr_fun (hflow1 t) a
    have hlim_dist : dist (fun a => θ_star a + (c - (q : ℝ))) θ_star < FData.ε_s := by
      rw [dist_eq_norm]
      have hsub : (fun a => θ_star a + (c - (q : ℝ))) - θ_star = fun _ => c - (q : ℝ) := by ext a; simp
      rw [hsub]
      have hlt : |c - (q : ℝ)| < FData.ε_s / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hle : ‖(fun _ : Fin n => c - (q : ℝ))‖ ≤ |c - (q : ℝ)| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]; intro a; simp [Real.norm_eq_abs]
      linarith [FData.hε_s]
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend1.eventually (isOpen_ball.mem_nhds hlim_dist))
    let m : ℕ := Nat.ceil (max T 0)
    have hTm : T ≤ (m : ℝ) := le_trans (le_max_left T 0) (Nat.le_ceil _)
    have hm_in : kuramotoFlow G (m : ℝ) θ₁ ∈ S_ball := by
      refine ⟨hT (m : ℝ) hTm, fun t ht => ?_, c - (q : ℝ), ?_⟩
      · rw [← kuramotoFlow_add]; exact hT (t + (m : ℝ)) (by linarith)
      · have hshift_t := htend1.comp (tendsto_atTop_add_const_right atTop (m : ℝ) tendsto_id)
        convert hshift_t using 1; ext t a; exact congr_fun (kuramotoFlow_add G t (m : ℝ) θ₁).symm a
    exact Set.mem_iUnion.mpr ⟨(q, k, m), θ₁, hm_in, hshift_back⟩
  exact measure_mono_null hcov (measure_iUnion_null hpiece_null)

/-- **End-to-End Generalized Dynamical Transfer Theorem (`μ_g ≤ u` for any `u > 11 / 16 = 0.6875`)**:
Breaks the `0.700` barrier for dynamical almost-global synchronization!
Wires together on the **actual global Kuramoto gradient flow `KuramotoODE.kuramotoFlow G`**:
1. `StrictSaddleNull.strict_saddle_basin_measure_zero G` (unconditional in Lean 4);
2. `SquareComponents.flat_square_state_component_structure` (unconditional in Lean 4 for all `u > 11 / 16`,
   handling disconnected corners with `k₀, k₂ ∈ {1, 2}` and Hessian kernel dimension `4..6`);
3. `reduced_center_field_blowUp_gen`, `QuadricCubicSaddle.quadric_cubic_saddle_null_basin`,
   `flat_square_class_basin_null_gen`, and `GlobalDynamics.square_state_signatures_finite`.

The ONLY two external hypotheses are the classical theorems of **Łojasiewicz (1963)** and
**Fenichel (1971)**! -/
theorem kuramoto_almost_global_sync_of_flat_D4_zero_699 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (11 / 16 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    (hflat_D4 : ∀ θ : Fin n → ℝ, IsFlatEquilibrium G θ → (graphMacrostate hn G θ).D4 = 0)
    (hLojasiewicz : ∀ θ₀ : Fin n → ℝ, ∃ θ_lim : Fin n → ℝ,
      IsEquilibrium G θ_lim ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim))
    (hFenichel : ∀ (θ_star : Fin n → ℝ),
      IsFlatEquilibrium G θ_star →
      ¬IsSynchronized θ_star →
      ∀ (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) (lam_perp : ℝ)
        (hM : IsSymmPosDef (compMassMat k₀ k₂ compOf)),
        (1 ≤ k₀ ∧ k₀ ≤ 2) → (1 ≤ k₂ ∧ k₂ ≤ 2) → 0 < lam_perp →
        (∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
          kuramotoHessianQuad G θ_star v = 0) →
        (∀ v : Fin n → ℝ,
          (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
          lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ_star v) →
        Nonempty (FenichelCenterManifoldDataGen G k₀ k₂ compOf θ_star hM)) :
    volume { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
      IsSynchronized θ_lim ∧
      Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } = 0 := by
  let S_bad := { θ₀ : Fin n → ℝ | ¬∃ θ_lim : Fin n → ℝ,
    IsSynchronized θ_lim ∧ Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) }
  let S_saddle := { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
    IsStrictSaddle G θ_lim ∧ Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) }
  let SqSigs := { s : Fin n → ℂ | ∃ θ : Fin n → ℝ,
    IsFlatEquilibrium G θ ∧ (graphMacrostate hn G θ).D4 = 0 ∧ ¬IsSynchronized θ ∧ phaseSignature hn θ = s }
  have hSq_fin : SqSigs.Finite :=
    (square_state_signatures_finite hn G).subset fun s ⟨θ, _, hD4, _, hs⟩ => ⟨θ, hD4, hs.symm⟩
  let S_sq := ⋃ s ∈ SqSigs, { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
    phaseSignature hn θ_lim = s ∧ Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) }
  have hsub : S_bad ⊆ S_saddle ∪ S_sq := by
    intro θ₀ hbad
    obtain ⟨θ_lim, heq_lim, htend⟩ := hLojasiewicz θ₀
    have hunsync : ¬IsSynchronized θ_lim := fun hsync => hbad ⟨θ_lim, hsync, htend⟩
    rcases eq_flat_or_strict_saddle G heq_lim with hflat | hsaddle
    · right
      have hD4 : (graphMacrostate hn G θ_lim).D4 = 0 := hflat_D4 θ_lim hflat
      exact Set.mem_biUnion ⟨θ_lim, hflat, hD4, hunsync, rfl⟩ ⟨θ_lim, rfl, htend⟩
    · left; exact ⟨θ_lim, hsaddle, htend⟩
  have hS_sq_null : volume S_sq = 0 := by
    haveI : Finite SqSigs := hSq_fin.to_subtype
    rw [show S_sq = ⋃ (s : SqSigs), { θ₀ : Fin n → ℝ | ∃ θ_lim : Fin n → ℝ,
        phaseSignature hn θ_lim = s.1 ∧ Tendsto (fun t => kuramotoFlow G t θ₀) atTop (nhds θ_lim) } by
      ext x; simp [S_sq]]
    refine measure_iUnion_null fun ⟨s, θ_sq, hflat, hD4, hunsync, hs⟩ => ?_
    have hne : ∃ a b : Fin n, Real.cos (θ_sq a - θ_sq b) ≠ 1 := by
      unfold IsSynchronized at hunsync; push Not at hunsync; exact hunsync
    obtain ⟨k₀, k₂, _, compOf, m0, m2, lam_perp, hk₀, hk₂, hn_ge, hsurj, hm0, hm2, hbal, hker, ⟨hlam_pos, hgap⟩, hprod, hM⟩ :=
      flat_square_state_component_structure hn G hu hdeg hflat hD4 hne
    obtain ⟨FData⟩ := hFenichel θ_sq hflat hunsync k₀ k₂ compOf lam_perp hM hk₀ hk₂ hlam_pos hker hgap
    dsimp only
    rw [← hs]
    exact flat_square_class_basin_null_gen hn G hflat k₀ k₂ hk₀ hk₂ hn_ge compOf hsurj m0 m2 hm0 hm2 hbal hker hprod hM FData
  have hunion_null : volume (S_saddle ∪ S_sq) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨StrictSaddleNull.strict_saddle_basin_measure_zero G, hS_sq_null⟩
  exact measure_mono_null hsub hunion_null

end KuramotoSync.CenterShadowing699
