import KuramotoSync.SquareComponents
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Spectral & Algebraic Classification of the Quadric-Cubic Blow-Up Flow (`d = 1 + k₀ + k₂ ∈ {3, 4, 5}`)

Provides the complete dimension-general linear algebra and algebraic classification needed for
`QuadricCubicSaddle.lean`:

1. **General `Fin d` SPD square root `SPDRoot M`** (`B = M^{1/2}`, `Binv = M^{-1/2}`, `S = M⁻¹`).
2. **General `Fin d` orthonormal tangent frame `TangentFrame u_star`** (via spectral diagonalization
   of the rank-1 projection `u* u*ᵀ`) and globally Lipschitz orthographic chart `sphereChartGen`.
3. **Quadric-cubic polynomial `P(s, y) = s * Q(y)`** with `Q(u, v) = ∑ m_{2,β} v_β² - ∑ m_{0,α} u_α²`,
   exact identity `∇P(ω) = Q(ω) e₀ + s(ω) ∇Q(ω)`, Euler identity, and Hessian remainder.
4. **Finiteness of nonzero-level critical directions** (`crit_nz_finite`):
   `{ ω | IsEllipsoidCritQ p M ω ∧ quadricCubicP p ω ≠ 0 }.Finite` for ALL `k₀, k₂ ∈ {1, 2}`
   and ANY component-centered mass matrix `M = Jᵀ J`.
5. **Strict angular instability at every `Crit_+` point** (`crit_pos_expanding_tangent`) via the
   single universal tangent vector `w = (-2 s, y)`, and at both poles `± e₀ / √(M₀₀)`
   (`pole_expanding_tangent`).
6. **Uniform transverse hyperbolicity along the compact quadric** `ZSet = { ω ∈ E_M | s = 0, Q(y) = 0 }`:
   `a c(ω) > b(ω)²`, `λ_+(ω) = √(a c(ω)) - b(ω) ≥ λ_min > 0`, `λ_-(ω) = -√(a c(ω)) - b(ω) ≤ -λ_min < 0`,
   and linear independence of `{ M ω, e₀, ∇Q(ω) }` everywhere on `ZSet`.
-/

open scoped BigOperators
open Matrix Set Filter Polynomial

namespace KuramotoSync.QuadricCubicSpec

open KuramotoSync.SquareComponents

/-! ### Part 1: General `Fin d` Symmetric Positive-Definite Square Root `SPDRoot` -/

lemma symm_bilin_comm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (u v : Fin d → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

lemma dotProduct_single_left {α : Type*} [Fintype α] [DecidableEq α] (i : α) (a : ℝ) (v : α → ℝ) :
    dotProduct (Pi.single (M := fun _ => ℝ) i a) v = a * v i := by
  simp [dotProduct, Pi.single_apply]

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

lemma smul_mat_mulVec {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma symm_pos_def_eigenvalues_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsSymmPosDef M) (i : Fin d) :
    0 < Matrix.IsHermitian.eigenvalues (hM.1 : M.IsHermitian) i := by
  have hMh : M.IsHermitian := hM.1
  let Q : Matrix (Fin d) (Fin d) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let v : Fin d → ℝ := Q *ᵥ Pi.single i 1
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : Qᵀ *ᵥ v = 0 := by rw [h0, mulVec_zero]
    have h2 : Qᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
      dsimp only [v]; rw [mulVec_mulVec, hQtQ, one_mulVec]
    rw [h2] at h1
    have := congr_fun h1 i; simp at this
  have hpos := hM.2 v hv_ne
  have hdiag : Qᵀ * M * Q = Matrix.diagonal hMh.eigenvalues := by
    have h := hMh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hval : dotProduct v (M *ᵥ v) = hMh.eigenvalues i := by
    have h1 : dotProduct (Q *ᵥ Pi.single i (1 : ℝ)) (M *ᵥ (Q *ᵥ Pi.single i 1)) =
        dotProduct (Pi.single i 1) ((Qᵀ * M * Q) *ᵥ Pi.single i 1) := by
      have hqt : dotProduct (Q *ᵥ Pi.single i (1 : ℝ)) (M *ᵥ (Q *ᵥ Pi.single i 1)) =
          dotProduct (Pi.single i 1) (Qᵀ *ᵥ (M *ᵥ (Q *ᵥ Pi.single i 1))) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      rw [hqt, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    change dotProduct (Q *ᵥ Pi.single i 1) (M *ᵥ (Q *ᵥ Pi.single i 1)) = hMh.eigenvalues i
    rw [h1, hdiag, dotProduct_single_left, Matrix.mulVec_diagonal]
    simp
  linarith

structure SPDRoot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) where
  B : Matrix (Fin d) (Fin d) ℝ
  Binv : Matrix (Fin d) (Fin d) ℝ
  S : Matrix (Fin d) (Fin d) ℝ
  hB_symm : B.IsSymm
  hBinv_symm : Binv.IsSymm
  hS_symm : S.IsSymm
  hB_Binv : B * Binv = 1
  hBinv_B : Binv * B = 1
  hB_sq : B * B = M
  hBinv_sq : Binv * Binv = S
  hS_M : S * M = 1
  hM_S : M * S = 1

lemma exists_SPDRoot {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmPosDef M) :
    Nonempty (SPDRoot M) := by
  have hMh : M.IsHermitian := hM.1
  let Q : Matrix (Fin d) (Fin d) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hMh.eigenvalues
  have hlam : ∀ i : Fin d, 0 < lam i := symm_pos_def_eigenvalues_pos hM
  have hQQ : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hMh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hdiag : Qᵀ * M * Q = Matrix.diagonal lam := by
    have h := hMh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hM_eq : M = Q * Matrix.diagonal lam * Qᵀ := by
    calc M = 1 * M * 1 := by simp
      _ = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQQ]
      _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam * Qᵀ := by rw [hdiag]
  let B := Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ
  let Binv := Q * Matrix.diagonal (fun i => 1 / Real.sqrt (lam i)) * Qᵀ
  let S := Q * Matrix.diagonal (fun i => 1 / lam i) * Qᵀ
  have hconj_symm : ∀ v : Fin d → ℝ, (Q * Matrix.diagonal v * Qᵀ).IsSymm := fun v => by
    show (Q * Matrix.diagonal v * Qᵀ)ᵀ = Q * Matrix.diagonal v * Qᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hmul_diag : ∀ v₁ v₂ : Fin d → ℝ,
      (Q * Matrix.diagonal v₁ * Qᵀ) * (Q * Matrix.diagonal v₂ * Qᵀ) =
      Q * Matrix.diagonal (fun i => v₁ i * v₂ i) * Qᵀ := fun v₁ v₂ => by
    calc (Q * Matrix.diagonal v₁ * Qᵀ) * (Q * Matrix.diagonal v₂ * Qᵀ)
        = Q * Matrix.diagonal v₁ * (Qᵀ * Q) * Matrix.diagonal v₂ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal v₁ * Matrix.diagonal v₂) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => v₁ i * v₂ i) * Qᵀ := by rw [Matrix.diagonal_mul_diagonal]
  refine ⟨⟨B, Binv, S, hconj_symm _, hconj_symm _, hconj_symm _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hmul_diag]
    have h1 : (fun i => Real.sqrt (lam i) * (1 / Real.sqrt (lam i))) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (Real.sqrt_pos.mpr (hlam i))]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  · rw [hmul_diag]
    have h1 : (fun i => 1 / Real.sqrt (lam i) * Real.sqrt (lam i)) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (Real.sqrt_pos.mpr (hlam i))]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  · rw [hmul_diag, hM_eq]
    have h1 : (fun i => Real.sqrt (lam i) * Real.sqrt (lam i)) = lam :=
      funext fun i => Real.mul_self_sqrt (le_of_lt (hlam i))
    rw [h1]
  · rw [hmul_diag]
    have h1 : (fun i => 1 / Real.sqrt (lam i) * (1 / Real.sqrt (lam i))) = fun i => 1 / lam i :=
      funext fun i => by rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hlam i))]
    rw [h1]
  · rw [hM_eq, hmul_diag]
    have h1 : (fun i => 1 / lam i * lam i) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (hlam i)]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]
  · rw [hM_eq, hmul_diag]
    have h1 : (fun i => lam i * (1 / lam i)) = fun _ => (1 : ℝ) := by
      funext i; field_simp [ne_of_gt (hlam i)]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQ]

noncomputable def mkSPDRoot {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSymmPosDef M) : SPDRoot M :=
  Classical.choice (exists_SPDRoot hM)

lemma SPDRoot.dot_B {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (R : SPDRoot M) (u v : Fin d → ℝ) :
    dotProduct (R.B *ᵥ u) (R.B *ᵥ v) = dotProduct u (M *ᵥ v) := by
  have h : dotProduct (R.B *ᵥ u) (R.B *ᵥ v) = dotProduct u ((R.B * R.B) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_comm, symm_bilin_comm R.hB_symm]
  conv_rhs => rw [← R.hB_sq]
  exact h

lemma SPDRoot.dot_Binv_M {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (R : SPDRoot M) (u v : Fin d → ℝ) :
    dotProduct (R.Binv *ᵥ u) (M *ᵥ (R.Binv *ᵥ v)) = dotProduct u v := by
  rw [← R.dot_B, mulVec_mulVec, R.hB_Binv, one_mulVec, mulVec_mulVec, R.hB_Binv, one_mulVec]

lemma SPDRoot.S_mulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (R : SPDRoot M) (v : Fin d → ℝ) :
    R.S *ᵥ v = R.Binv *ᵥ (R.Binv *ᵥ v) := by
  rw [← R.hBinv_sq, ← mulVec_mulVec]

lemma SPDRoot.S_isSymmPosDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (R : SPDRoot M) :
    IsSymmPosDef R.S := by
  refine ⟨R.hS_symm, fun v hv => ?_⟩
  have h : dotProduct v (R.S *ᵥ v) = dotProduct (R.Binv *ᵥ v) (R.Binv *ᵥ v) := by
    rw [R.S_mulVec, dotProduct_comm, symm_bilin_comm R.hBinv_symm, dotProduct_comm]
  rw [h]
  have hne : R.Binv *ᵥ v ≠ 0 := by
    intro h0; apply hv
    have := congr_arg (R.B *ᵥ ·) h0
    rw [mulVec_mulVec, R.hB_Binv, one_mulVec, mulVec_zero] at this
    exact this
  have hnn : 0 ≤ ∑ i : Fin d, (R.Binv *ᵥ v) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < ∑ i : Fin d, (R.Binv *ᵥ v) i ^ 2 := by
    refine lt_of_le_of_ne hnn fun h0 => hne ?_
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((R.Binv *ᵥ v) j))).mp h0.symm i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  simpa [dotProduct, sq] using hpos

/-! ### Part 2: General `Fin d` Orthonormal Tangent Frame & Orthographic Sphere Chart -/

/-- Orthonormal tangent basis `E : Matrix (Fin d) (Fin (d - 1)) ℝ` orthogonal to a unit vector `u*`. -/
structure TangentFrame {d : ℕ} (u_star : Fin d → ℝ) where
  E : Matrix (Fin d) (Fin (d - 1)) ℝ
  hEtE : Eᵀ * E = 1
  hEtu : Eᵀ *ᵥ u_star = 0
  hexpand : ∀ v : Fin d → ℝ, v = (dotProduct v u_star) • u_star + E *ᵥ (Eᵀ *ᵥ v)

/-- Construct an orthonormal tangent frame for any unit vector `u_star ∈ S^{d-1}` (`1 ≤ d`). -/
lemma exists_tangentFrame {d : ℕ} (hd : 1 ≤ d) {u_star : Fin d → ℝ}
    (hu : dotProduct u_star u_star = 1) :
    Nonempty (TangentFrame u_star) := by
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => u_star i * u_star j
  have hP_symm : P.IsHermitian := by
    ext i j; simp [P, mul_comm]
  let Q : Matrix (Fin d) (Fin d) ℝ := (hP_symm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hP_symm.eigenvalues
  have hQQ : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hP_symm.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hP_symm.eigenvectorUnitary
  have hdiag : Qᵀ * P * Q = Matrix.diagonal lam := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hP_symm.conjStarAlgAut_star_eigenvectorUnitary
  let c : Fin d → ℝ := Qᵀ *ᵥ u_star
  have hlam_eq : ∀ i : Fin d, lam i = (c i) ^ 2 := fun i => by
    have h1 := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at h1
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, c, mulVec, dotProduct]
    have hsep : ∑ x : Fin d, (∑ y : Fin d, Q y i * (u_star y * u_star x)) * Q x i =
        (∑ y : Fin d, Q y i * u_star y) * (∑ x : Fin d, Q x i * u_star x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hrew : ∑ x : Fin d, (∑ y : Fin d, Q y i * (u_star y * u_star x)) * Q x i =
        (∑ y : Fin d, Q y i * u_star y) ^ 2 := by rw [hsep, sq]
    convert hrew using 1
  have hc_sum : ∑ i : Fin d, (c i) ^ 2 = 1 := by
    have hdot : dotProduct c c = dotProduct u_star u_star := by
      dsimp only [c]; rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQQ, one_mulVec]
    simpa [dotProduct, sq] using hdot.trans hu
  have hPu : P *ᵥ u_star = u_star := by
    ext i; simp only [P, mulVec, dotProduct, Matrix.of_apply]
    have : ∑ j : Fin d, u_star i * u_star j * u_star j = u_star i * dotProduct u_star u_star := by
      unfold dotProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hu, mul_one]
  have hlam_c : ∀ i : Fin d, lam i * c i = c i := fun i => by
    have h1 : Matrix.diagonal lam *ᵥ c = c := by
      rw [← hdiag, Matrix.mul_assoc, ← mulVec_mulVec, show (P * Q) *ᵥ c = P *ᵥ (Q *ᵥ c) from (mulVec_mulVec _ _ _).symm,
        show Q *ᵥ c = u_star by dsimp only [c]; rw [mulVec_mulVec, hQQ, one_mulVec], hPu]
    simpa [Matrix.mulVec_diagonal] using congr_fun h1 i
  have hex_i0 : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin d, (c i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i]; norm_num
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have hci0_sq : (c i₀) ^ 2 = 1 := by
    have h := hlam_c i₀; rw [hlam_eq i₀] at h
    have hmul : ((c i₀) ^ 2 - 1) * c i₀ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi₀)
  have hc_other : ∀ i : Fin d, i ≠ i₀ → c i = 0 := fun i hi => by
    have hsum_ge : (c i) ^ 2 + (c i₀) ^ 2 ≤ ∑ j : Fin d, (c j) ^ 2 := by
      have hmem : ({i, i₀} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hmem (fun j _ _ => sq_nonneg (c j))
      rwa [Finset.sum_pair hi] at hle
    have hsq0 : (c i) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  -- Build equivalence `Fin (d - 1) ≃ { i : Fin d // i ≠ i₀ }`!
  let S_oth : Finset (Fin d) := Finset.univ.erase i₀
  have hcard : S_oth.card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let eqv : Fin (d - 1) ≃ { i : Fin d // i ∈ S_oth } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let E : Matrix (Fin d) (Fin (d - 1)) ℝ := Matrix.of fun r k => Q r (eqv k).1
  have hEtE : Eᵀ * E = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply, Matrix.one_apply]
    have h1 := congr_fun (congr_fun hQtQ (eqv k₁).1) (eqv k₂).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
    rw [h1]
    by_cases h : k₁ = k₂
    · subst h; simp
    · have hne : (eqv k₁).1 ≠ (eqv k₂).1 := fun heq => h (eqv.injective (Subtype.ext heq))
      simp [h, hne]
  have hEtu : Eᵀ *ᵥ u_star = 0 := by
    ext k
    have hne : (eqv k).1 ≠ i₀ := Finset.ne_of_mem_erase (eqv k).2
    simpa [E, mulVec, dotProduct, c, Matrix.transpose_apply, Matrix.of_apply] using hc_other (eqv k).1 hne
  have hexpand : ∀ v : Fin d → ℝ, v = (dotProduct v u_star) • u_star + E *ᵥ (Eᵀ *ᵥ v) := by
    intro v
    have hQ_u : ∀ r : Fin d, u_star r = c i₀ * Q r i₀ := fun r => by
      have hu_eq : u_star = Q *ᵥ c := by dsimp only [c]; rw [mulVec_mulVec, hQQ, one_mulVec]
      have hr := congr_fun hu_eq r
      simp only [mulVec, dotProduct] at hr
      rw [hr, Finset.sum_eq_single i₀]
      · ring
      · intro i _ hi; rw [hc_other i hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hv_eq : v = Q *ᵥ (Qᵀ *ᵥ v) := by rw [mulVec_mulVec, hQQ, one_mulVec]
    ext r
    conv_lhs => rw [hv_eq]
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, E, Matrix.of_apply]
    have hsplit : ∑ j : Fin d, Q r j * ∑ s : Fin d, Q s j * v s =
        Q r i₀ * (∑ s : Fin d, Q s i₀ * v s) +
        ∑ j ∈ S_oth, Q r j * ∑ s : Fin d, Q s j * v s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [hsplit]
    have h1 : (∑ s : Fin d, v s * u_star s) * u_star r = Q r i₀ * ∑ s : Fin d, Q s i₀ * v s := by
      simp_rw [hQ_u]
      have hfac : (∑ s : Fin d, v s * (c i₀ * Q s i₀)) * (c i₀ * Q r i₀) =
          (c i₀) ^ 2 * (Q r i₀ * ∑ s : Fin d, Q s i₀ * v s) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hfac, hci0_sq, one_mul]
    have h2 : ∑ k : Fin (d - 1), Q r (eqv k).1 * ∑ s : Fin d, Q s (eqv k).1 * v s =
        ∑ j ∈ S_oth, Q r j * ∑ s : Fin d, Q s j * v s := by
      rw [← Finset.sum_coe_sort S_oth]
      exact Equiv.sum_comp eqv (fun j : { i : Fin d // i ∈ S_oth } => Q r j.1 * ∑ s : Fin d, Q s j.1 * v s)
    rw [h1, h2]
  exact ⟨⟨E, hEtE, hEtu, hexpand⟩⟩

/-- Dimension-general orthographic sphere chart `φ(s) = (u* + E s) / √(1 + s·s) ∈ S^{d-1}`. -/
noncomputable def sphereChartGen {d : ℕ} (u_star : Fin d → ℝ) (F : TangentFrame u_star)
    (s : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt (1 + dotProduct s s)) • (u_star + F.E *ᵥ s)

lemma sphereChartGen_unit {d : ℕ} {u_star : Fin d → ℝ} (hu : dotProduct u_star u_star = 1)
    (F : TangentFrame u_star) (s : Fin (d - 1) → ℝ) :
    dotProduct (sphereChartGen u_star F s) (sphereChartGen u_star F s) = 1 := by
  have hss_nn : 0 ≤ dotProduct s s := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i : Fin (d - 1) => fun _ => sq_nonneg (s i)
  have hd_pos : 0 < 1 + dotProduct s s := by linarith
  have huE : dotProduct u_star (F.E *ᵥ s) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, F.hEtu, zero_dotProduct]
  have hEE : dotProduct (F.E *ᵥ s) (F.E *ᵥ s) = dotProduct s s := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, F.hEtE, one_mulVec]
  have hbase : dotProduct (u_star + F.E *ᵥ s) (u_star + F.E *ᵥ s) = 1 + dotProduct s s := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, huE, dotProduct_comm _ u_star, huE, hEE]; ring
  simp only [sphereChartGen, smul_dotProduct, dotProduct_smul, smul_eq_mul, hbase]
  have hsq : (1 / Real.sqrt (1 + dotProduct s s)) ^ 2 = 1 / (1 + dotProduct s s) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]
  calc 1 / Real.sqrt (1 + dotProduct s s) * (1 / Real.sqrt (1 + dotProduct s s) * (1 + dotProduct s s))
      = (1 / Real.sqrt (1 + dotProduct s s)) ^ 2 * (1 + dotProduct s s) := by ring
    _ = 1 / (1 + dotProduct s s) * (1 + dotProduct s s) := by rw [hsq]
    _ = 1 := by field_simp [ne_of_gt hd_pos]

lemma sphereChartGen_inv {d : ℕ} {u_star u : Fin d → ℝ} (hu : dotProduct u_star u_star = 1)
    (F : TangentFrame u_star) (hu_unit : dotProduct u u = 1) (hpos : 0 < dotProduct u u_star) :
    sphereChartGen u_star F ((1 / dotProduct u u_star) • (F.Eᵀ *ᵥ u)) = u := by
  have hexp := F.hexpand u
  have huE : dotProduct u_star (F.E *ᵥ (F.Eᵀ *ᵥ u)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, F.hEtu, zero_dotProduct]
  have hEE : dotProduct (F.E *ᵥ (F.Eᵀ *ᵥ u)) (F.E *ᵥ (F.Eᵀ *ᵥ u)) = dotProduct (F.Eᵀ *ᵥ u) (F.Eᵀ *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, F.hEtE, one_mulVec]
  have hpars : (dotProduct u u_star) ^ 2 + dotProduct (F.Eᵀ *ᵥ u) (F.Eᵀ *ᵥ u) = 1 := by
    have h1 := congr_arg (fun x => dotProduct x x) hexp
    rw [hu_unit] at h1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, huE, dotProduct_comm _ u_star, hEE] at h1
    rw [dotProduct_comm u_star u] at h1
    linarith
  have hden : 1 + dotProduct ((1 / dotProduct u u_star) • (F.Eᵀ *ᵥ u)) ((1 / dotProduct u u_star) • (F.Eᵀ *ᵥ u)) =
      1 / (dotProduct u u_star) ^ 2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ne_of_gt hpos]; linarith
  have hsqrt : Real.sqrt (1 + dotProduct ((1 / dotProduct u u_star) • (F.Eᵀ *ᵥ u))
      ((1 / dotProduct u u_star) • (F.Eᵀ *ᵥ u))) = 1 / dotProduct u u_star := by
    rw [hden, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (le_of_lt hpos)]
  unfold sphereChartGen
  rw [hsqrt, one_div_one_div, mulVec_smul]
  conv_rhs => rw [hexp]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [ne_of_gt hpos]

lemma sphereChartGen_lipschitz {d : ℕ} {u_star : Fin d → ℝ}
    (hu : dotProduct u_star u_star = 1) (F : TangentFrame u_star) (s₁ s₂ : Fin (d - 1) → ℝ) :
    ‖sphereChartGen u_star F s₁ - sphereChartGen u_star F s₂‖ ≤
      (2 * ((d : ℝ) + 1)) * ‖s₁ - s₂‖ := by
  have hE_norm : ∀ s : Fin (d - 1) → ℝ, ‖F.E *ᵥ s‖ ≤ Real.sqrt (dotProduct s s) := fun s => by
    have hsq : dotProduct (F.E *ᵥ s) (F.E *ᵥ s) = dotProduct s s := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, F.hEtE, one_mulVec]
    have hnn : 0 ≤ dotProduct s s := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i : Fin (d - 1) => fun _ => sq_nonneg (s i)
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hle : (F.E *ᵥ s) i ^ 2 ≤ ∑ j : Fin d, (F.E *ᵥ s) j ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin d, (F.E *ᵥ s) j ^ 2 = dotProduct s s := by simpa [dotProduct, sq] using hsq
    linarith
  have hu_n : ‖u_star‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
    have hsq : u_star i ^ 2 ≤ ∑ j : Fin d, u_star j ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin d, u_star j ^ 2 = 1 := by simpa [dotProduct, sq] using hu
    rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hss_nn : ∀ s : Fin (d - 1) → ℝ, 0 ≤ dotProduct s s := fun s => by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i : Fin (d - 1) => fun _ => sq_nonneg (s i)
  have hss_le : ∀ s : Fin (d - 1) → ℝ, Real.sqrt (dotProduct s s) ≤ ((d : ℝ) + 1) * ‖s‖ := fun s => by
    have hle : dotProduct s s ≤ ((d : ℝ) + 1) ^ 2 * ‖s‖ ^ 2 := by
      have h1 : ∑ i : Fin (d - 1), (s i) ^ 2 ≤ ((d - 1 : ℕ) : ℝ) * ‖s‖ ^ 2 := by
        calc ∑ i : Fin (d - 1), (s i) ^ 2 ≤ ∑ _i : Fin (d - 1), ‖s‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi : |s i| ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm s i
              rw [← sq_abs (s i)]; nlinarith [abs_nonneg (s i), norm_nonneg s]
          _ = ((d - 1 : ℕ) : ℝ) * ‖s‖ ^ 2 := by simp
      have h2 : ((d - 1 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
        have hd1 : (d - 1 : ℕ) ≤ d := Nat.sub_le d 1
        have hd1r : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd1
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hsum : dotProduct s s = ∑ i : Fin (d - 1), (s i) ^ 2 := by simp [dotProduct, sq]
      rw [hsum]; nlinarith [sq_nonneg ‖s‖]
    have hsq := Real.sqrt_le_sqrt hle
    rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg s))] at hsq
  let d₁ := Real.sqrt (1 + dotProduct s₁ s₁)
  let d₂ := Real.sqrt (1 + dotProduct s₂ s₂)
  have hd1_ge : 1 ≤ d₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss_nn s₁])
  have hd2_ge : 1 ≤ d₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hss_nn s₂])
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  have hrew : sphereChartGen u_star F s₁ - sphereChartGen u_star F s₂ =
      (1 / d₁ - 1 / d₂) • (u_star + F.E *ᵥ s₁) + (1 / d₂) • (F.E *ᵥ (s₁ - s₂)) := by
    unfold sphereChartGen
    rw [mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrew]
  -- Bound `|1/d₁ - 1/d₂| * ‖u* + E s₁‖ ≤ √((s₁ - s₂)·(s₁ - s₂))`!
  have hdiff_d : |d₁ - d₂| ≤ Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) := by
    have hcs : |dotProduct s₁ s₁ - dotProduct s₂ s₂| ≤
        Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) * (Real.sqrt (dotProduct s₁ s₁) + Real.sqrt (dotProduct s₂ s₂)) := by
      have hid : dotProduct s₁ s₁ - dotProduct s₂ s₂ = dotProduct (s₁ - s₂) (s₁ + s₂) := by
        rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm s₁ s₂]; ring
      rw [hid]
      have hcs1 : |dotProduct (s₁ - s₂) s₁| ≤ Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) * Real.sqrt (dotProduct s₁ s₁) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (s₁ - s₂) s₁
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hss_nn (s₁ - s₂))]
        simpa [dotProduct, sq] using Real.sqrt_le_sqrt h
      have hcs2 : |dotProduct (s₁ - s₂) s₂| ≤ Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) * Real.sqrt (dotProduct s₂ s₂) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (s₁ - s₂) s₂
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hss_nn (s₁ - s₂))]
        simpa [dotProduct, sq] using Real.sqrt_le_sqrt h
      rw [dotProduct_add]
      linarith [abs_add_le (dotProduct (s₁ - s₂) s₁) (dotProduct (s₁ - s₂) s₂)]
    have hmul : |d₁ - d₂| * (d₁ + d₂) = |dotProduct s₁ s₁ - dotProduct s₂ s₂| := by
      rw [← abs_of_pos (show 0 < d₁ + d₂ by linarith), ← abs_mul]
      have hsq : (d₁ - d₂) * (d₁ + d₂) = dotProduct s₁ s₁ - dotProduct s₂ s₂ := by
        have h1 : d₁ ^ 2 = 1 + dotProduct s₁ s₁ := Real.sq_sqrt (by linarith [hss_nn s₁])
        have h2 : d₂ ^ 2 = 1 + dotProduct s₂ s₂ := Real.sq_sqrt (by linarith [hss_nn s₂])
        linarith [show (d₁ - d₂) * (d₁ + d₂) = d₁ ^ 2 - d₂ ^ 2 by ring]
      rw [hsq]
    have hle_sum : Real.sqrt (dotProduct s₁ s₁) + Real.sqrt (dotProduct s₂ s₂) ≤ d₁ + d₂ :=
      add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    have hmul_le : |d₁ - d₂| * (d₁ + d₂) ≤ Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) * (d₁ + d₂) := by
      rw [hmul]; exact le_trans hcs (mul_le_mul_of_nonneg_left hle_sum (Real.sqrt_nonneg _))
    exact le_of_mul_le_mul_right hmul_le (by linarith)
  have hterm1 : ‖(1 / d₁ - 1 / d₂) • (u_star + F.E *ᵥ s₁)‖ ≤ ((d : ℝ) + 1) * ‖s₁ - s₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiv : |1 / d₁ - 1 / d₂| = |d₁ - d₂| / (d₁ * d₂) := by
      have hrew1 : 1 / d₁ - 1 / d₂ = -(d₁ - d₂) / (d₁ * d₂) := by field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
      rw [hrew1, abs_div, abs_neg, abs_of_pos (mul_pos hd1_pos hd2_pos)]
    -- `|u* + E s₁|_∞ ≤ √((u* + E s₁)·(u* + E s₁)) = d₁` (sharp factor 1)!
    have hbase_sharp : ‖u_star + F.E *ᵥ s₁‖ ≤ d₁ := by
      have huE : dotProduct u_star (F.E *ᵥ s₁) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, F.hEtu, zero_dotProduct]
      have hEE : dotProduct (F.E *ᵥ s₁) (F.E *ᵥ s₁) = dotProduct s₁ s₁ := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, F.hEtE, one_mulVec]
      have hsum : ∑ j : Fin d, (u_star + F.E *ᵥ s₁) j ^ 2 = 1 + dotProduct s₁ s₁ := by
        have hdot : dotProduct (u_star + F.E *ᵥ s₁) (u_star + F.E *ᵥ s₁) = 1 + dotProduct s₁ s₁ := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, huE, dotProduct_comm _ u_star, huE, hEE]; ring
        simpa [dotProduct, sq] using hdot
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hd1_pos)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have hle := Finset.single_le_sum (f := fun j => (u_star + F.E *ᵥ s₁) j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    have hsharp : |1 / d₁ - 1 / d₂| * ‖u_star + F.E *ᵥ s₁‖ ≤ |d₁ - d₂| / d₂ := by
      rw [hdiv]
      have hmul := mul_le_mul_of_nonneg_left hbase_sharp (div_nonneg (abs_nonneg (d₁ - d₂)) (le_of_lt (mul_pos hd1_pos hd2_pos)))
      have hsimp : |d₁ - d₂| / (d₁ * d₂) * d₁ = |d₁ - d₂| / d₂ := by field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
      linarith
    have hdiv1 : |d₁ - d₂| / d₂ ≤ |d₁ - d₂| := by
      rw [div_le_iff₀ hd2_pos]; nlinarith [abs_nonneg (d₁ - d₂)]
    exact le_trans hsharp (le_trans hdiv1 (le_trans hdiff_d (hss_le (s₁ - s₂))))
  have hterm2 : ‖(1 / d₂) • (F.E *ᵥ (s₁ - s₂))‖ ≤ ((d : ℝ) + 1) * ‖s₁ - s₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd2_pos)]
    have h1 : 1 / d₂ ≤ 1 := by rw [div_le_one hd2_pos]; exact hd2_ge
    calc (1 / d₂) * ‖F.E *ᵥ (s₁ - s₂)‖ ≤ 1 * ‖F.E *ᵥ (s₁ - s₂)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖F.E *ᵥ (s₁ - s₂)‖ := one_mul _
      _ ≤ Real.sqrt (dotProduct (s₁ - s₂) (s₁ - s₂)) := hE_norm (s₁ - s₂)
      _ ≤ ((d : ℝ) + 1) * ‖s₁ - s₂‖ := hss_le (s₁ - s₂)
  calc ‖(1 / d₁ - 1 / d₂) • (u_star + F.E *ᵥ s₁) + (1 / d₂) • (F.E *ᵥ (s₁ - s₂))‖
      ≤ ‖(1 / d₁ - 1 / d₂) • (u_star + F.E *ᵥ s₁)‖ + ‖(1 / d₂) • (F.E *ᵥ (s₁ - s₂))‖ := norm_add_le _ _
    _ ≤ ((d : ℝ) + 1) * ‖s₁ - s₂‖ + ((d : ℝ) + 1) * ‖s₁ - s₂‖ := add_le_add hterm1 hterm2
    _ = 2 * ((d : ℝ) + 1) * ‖s₁ - s₂‖ := by ring

/-! ### Part 3: Quadric-Cubic Parameters, Polynomial `P(s, y) = s * Q(y)`, and Derivatives -/

/-- Component weights and edge weights for an unsynchronized flat square state (`k₀, k₂ ∈ {1, 2}`). -/
structure QuadricParams (k₀ k₂ : ℕ) where
  hk₀ : 1 ≤ k₀ ∧ k₀ ≤ 2
  hk₂ : 1 ≤ k₂ ∧ k₂ ≤ 2
  w1 : ℝ
  w3 : ℝ
  w0 : Fin k₀ → ℝ
  w2 : Fin k₂ → ℝ
  m0 : Fin k₀ → ℝ
  m2 : Fin k₂ → ℝ
  hw1 : 0 < w1
  hw3 : 0 < w3
  hw0 : ∀ α, 0 < w0 α
  hw2 : ∀ β, 0 < w2 β
  hm0 : ∀ α, 0 < m0 α
  hm2 : ∀ β, 0 < m2 β

/-- Total weight `n = w1 + w3 + ∑ w0 + ∑ w2 > 0`. -/
def QuadricParams.nTot {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) : ℝ :=
  p.w1 + p.w3 + (∑ α : Fin k₀, p.w0 α) + (∑ β : Fin k₂, p.w2 β)

lemma QuadricParams.nTot_pos {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) : 0 < p.nTot := by
  unfold nTot
  have h0 : 0 ≤ ∑ α : Fin k₀, p.w0 α := Finset.sum_nonneg fun α _ => le_of_lt (p.hw0 α)
  have h2 : 0 ≤ ∑ β : Fin k₂, p.w2 β := Finset.sum_nonneg fun β _ => le_of_lt (p.hw2 β)
  linarith [p.hw1, p.hw3]

/-- Combined component weights `w_y i` on `Fin (k₀ + k₂)`. -/
def QuadricParams.wy {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (i : Fin (k₀ + k₂)) : ℝ :=
  if h : i.val < k₀ then p.w0 ⟨i.val, h⟩ else p.w2 ⟨i.val - k₀, by omega⟩

lemma QuadricParams.wy_pos {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (i : Fin (k₀ + k₂)) : 0 < p.wy i := by
  unfold wy; split_ifs with h
  · exact p.hw0 _
  · exact p.hw2 _

/-- Signed quadratic-form coefficients `qCoeff i`: `-m0 α < 0` on `B_0`, `+m2 β > 0` on `B_2`. -/
def QuadricParams.qCoeff {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (i : Fin (k₀ + k₂)) : ℝ :=
  if h : i.val < k₀ then -p.m0 ⟨i.val, h⟩ else p.m2 ⟨i.val - k₀, by omega⟩

lemma QuadricParams.qCoeff_ne_zero {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (i : Fin (k₀ + k₂)) :
    p.qCoeff i ≠ 0 := by
  unfold qCoeff; split_ifs with h
  · exact neg_ne_zero.mpr (ne_of_gt (p.hm0 _))
  · exact ne_of_gt (p.hm2 _)

/-- Indefinite nondegenerate quadratic form `Q(x) = ∑ q_i * x_{1+i}²`. -/
def quadForm {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  ∑ i : Fin (k₀ + k₂), p.qCoeff i * (x ⟨1 + i.val, by omega⟩) ^ 2

/-- Ambient `Fin (1 + k₀ + k₂)` gradient of `Q`: `0` at index `0`, `2 q_i x_{1+i}` at index `1 + i`. -/
def gradQ {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    Fin (1 + k₀ + k₂) → ℝ := fun j =>
  if h : j.val = 0 then 0
  else 2 * p.qCoeff ⟨j.val - 1, by omega⟩ * x j

/-- Leading cubic energy polynomial `P(x) = x_0 * Q(x)`. -/
def quadricCubicP {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  x ⟨0, by omega⟩ * quadForm p x

/-- Exact gradient `∇P(x) = Q(x) e₀ + x₀ ∇Q(x)`. -/
def gradQuadricCubicP {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    Fin (1 + k₀ + k₂) → ℝ := fun j =>
  if h : j.val = 0 then quadForm p x
  else 2 * x ⟨0, by omega⟩ * p.qCoeff ⟨j.val - 1, by omega⟩ * x j

/-- Exact symmetric Hessian `∇²P(x)` on `Fin (1 + k₀ + k₂)`. -/
def hessQuadricCubicP {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ := fun j k =>
  if hj : j.val = 0 then
    if hk : k.val = 0 then 0 else 2 * p.qCoeff ⟨k.val - 1, by omega⟩ * x k
  else
    if hk : k.val = 0 then 2 * p.qCoeff ⟨j.val - 1, by omega⟩ * x j
    else if j = k then 2 * x ⟨0, by omega⟩ * p.qCoeff ⟨j.val - 1, by omega⟩ else 0

lemma gradQuadricCubicP_eq_decomp {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (x : Fin (1 + k₀ + k₂) → ℝ) :
    gradQuadricCubicP p x =
      quadForm p x • Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1 +
      x ⟨0, by omega⟩ • gradQ p x := by
  ext j
  unfold gradQuadricCubicP gradQ
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, by omega⟩ := by ext; exact hj
    rw [hj0]; simp
  · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congr_arg Fin.val h)
    simp only [hj, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne]
    ring

lemma dot_gradQ_self {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    dotProduct x (gradQ p x) = 2 * quadForm p x := by
  unfold dotProduct gradQ quadForm
  rw [Finset.mul_sum]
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
    by_cases hj : j.val = 0
    · left; ext; exact hj
    · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  simp only [↓reduceDIte, mul_zero, zero_add]
  rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 + i.val ≠ 0 := by omega
  have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
  simp only [hne, ↓reduceDIte, hidx]; ring

lemma quadricCubicP_euler {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    dotProduct x (gradQuadricCubicP p x) = 3 * quadricCubicP p x := by
  rw [gradQuadricCubicP_eq_decomp, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_single, mul_one, dot_gradQ_self]
  unfold quadricCubicP; simp only [smul_eq_mul]; ring

lemma hessQuadricCubicP_isSymm {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂) (x : Fin (1 + k₀ + k₂) → ℝ) :
    (hessQuadricCubicP p x).IsSymm := by
  ext j k
  change hessQuadricCubicP p x k j = hessQuadricCubicP p x j k
  unfold hessQuadricCubicP
  by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0
  · simp [hj, hk]
  · simp [hj, hk]
  · simp [hj, hk]
  · simp only [hj, hk, ↓reduceDIte]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]

lemma quadForm_hasDerivAt {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {x x' : ℝ → Fin (1 + k₀ + k₂) → ℝ} {t : ℝ} (hd : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s => quadForm p (x s)) (dotProduct (gradQ p (x t)) (x' t)) t := by
  unfold quadForm
  have hsum : HasDerivAt (fun s => ∑ i : Fin (k₀ + k₂), p.qCoeff i * (x s ⟨1 + i.val, by omega⟩) ^ 2)
      (∑ i : Fin (k₀ + k₂), p.qCoeff i * (2 * x t ⟨1 + i.val, by omega⟩ ^ (2 - 1) * x' t ⟨1 + i.val, by omega⟩)) t :=
    HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.mp hd ⟨1 + i.val, by omega⟩).pow 2).const_mul (p.qCoeff i)
  convert hsum using 1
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
    by_cases hj : j.val = 0
    · left; ext; exact hj
    · right; exact ⟨⟨j.val - 1, by omega⟩, by ext; dsimp; omega⟩
  unfold dotProduct gradQ
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  simp only [↓reduceDIte, zero_mul, zero_add]
  rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 + i.val ≠ 0 := by omega
  have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
  simp only [hne, ↓reduceDIte, hidx]; ring

lemma quadricCubicP_hasDerivAt {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {x x' : ℝ → Fin (1 + k₀ + k₂) → ℝ} {t : ℝ} (hd : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s => quadricCubicP p (x s)) (dotProduct (gradQuadricCubicP p (x t)) (x' t)) t := by
  unfold quadricCubicP
  have h1 := (hasDerivAt_pi.mp hd ⟨0, by omega⟩).mul (quadForm_hasDerivAt p hd)
  convert h1 using 1
  rw [gradQuadricCubicP_eq_decomp, add_dotProduct, smul_dotProduct, smul_dotProduct,
    single_dotProduct, one_mul]; simp only [smul_eq_mul]; ring

/-! ### Part 4: Component-Centered Mass Matrix & Finiteness of `Crit_nz` -/

/-- Exact rank-1-shifted diagonal structure of `M = compMassMat k₀ k₂ compOf`. -/
def IsQuadricMassMat {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) : Prop :=
  IsSymmPosDef M ∧
  ∀ x : Fin (1 + k₀ + k₂) → ℝ,
    let rbar := ((p.w1 - p.w3) * x ⟨0, by omega⟩ -
      ∑ i : Fin (k₀ + k₂), p.wy i * x ⟨1 + i.val, by omega⟩) / p.nTot
    (M *ᵥ x) ⟨0, by omega⟩ = (p.w1 + p.w3) * x ⟨0, by omega⟩ - (p.w1 - p.w3) * rbar ∧
    (∀ i : Fin (k₀ + k₂), (M *ᵥ x) ⟨1 + i.val, by omega⟩ = p.wy i * (x ⟨1 + i.val, by omega⟩ + rbar))

/-- Critical direction of the blown-up quadric-cubic flow on the ellipsoid `{ ω | ωᵀ M ω = 1 }`. -/
def IsEllipsoidCritQ {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : Prop :=
  dotProduct ω (M *ᵥ ω) = 1 ∧ gradQuadricCubicP p ω = (3 * quadricCubicP p ω) • (M *ᵥ ω)

/-- Auxiliary lemma: a real quadratic equation `a t^2 + b t + c = 0` with `a ≠ 0` has at most 2 roots
(hence finite solution set). -/
lemma quadratic_roots_finite {a b c : ℝ} (ha : a ≠ 0) :
    { t : ℝ | a * t ^ 2 + b * t + c = 0 }.Finite := by
  let poly : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hne : poly ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun f => f.coeff 2) h0
    simp [poly, Polynomial.coeff_X_pow] at hcoeff
    exact ha hcoeff
  refine (poly.roots.toFinset.finite_toSet).subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  simpa [poly] using ht

/-- Auxiliary lemma: a system `w₁ x + w₂ y = L`, `w₁ x² + w₂ y² = R` with `w₁ > 0, w₂ > 0` has
finitely many real solutions `(x, y)`. -/
lemma linear_quad_2d_finite {w₁ w₂ L R : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    { q : ℝ × ℝ | w₁ * q.1 + w₂ * q.2 = L ∧ w₁ * q.1 ^ 2 + w₂ * q.2 ^ 2 = R }.Finite := by
  let Sx : Set ℝ := { x : ℝ | (w₁ * (w₁ + w₂)) * x ^ 2 + (-2 * w₁ * L) * x + (L ^ 2 - w₂ * R) = 0 }
  have hSx_fin : Sx.Finite := quadratic_roots_finite (by positivity)
  have hsub : { q : ℝ × ℝ | w₁ * q.1 + w₂ * q.2 = L ∧ w₁ * q.1 ^ 2 + w₂ * q.2 ^ 2 = R } ⊆
      (fun x : ℝ => (x, (L - w₁ * x) / w₂)) '' Sx := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨x, ?_, ?_⟩
    · show (w₁ * (w₁ + w₂)) * x ^ 2 + (-2 * w₁ * L) * x + (L ^ 2 - w₂ * R) = 0
      have hy : w₂ * y = L - w₁ * x := by linarith
      have hmul : w₂ * (w₁ * x ^ 2 + w₂ * y ^ 2) = w₂ * R := by rw [h2]
      have hsub_y : w₂ ^ 2 * y ^ 2 = (L - w₁ * x) ^ 2 := by
        calc w₂ ^ 2 * y ^ 2 = (w₂ * y) ^ 2 := by ring
          _ = (L - w₁ * x) ^ 2 := by rw [hy]
      linarith
    · ext
      · rfl
      · dsimp; field_simp [ne_of_gt hw₂]; linarith
  exact (hSx_fin.image _).subset hsub

set_option maxHeartbeats 1200000 in
/-- **Finiteness of Nonzero-Level Critical Directions (`Crit_nz`)**:
For any `k₀, k₂ ∈ {1, 2}` and any component-centered mass matrix `M` satisfying `IsQuadricMassMat p M`,
the set `{ ω | IsEllipsoidCritQ p M ω ∧ quadricCubicP p ω ≠ 0 }` is **FINITE**! -/
theorem crit_nz_finite {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsQuadricMassMat p M) :
    { ω : Fin (1 + k₀ + k₂) → ℝ | IsEllipsoidCritQ p M ω ∧ quadricCubicP p ω ≠ 0 }.Finite := by
  let S_nz : Set (Fin (1 + k₀ + k₂) → ℝ) := { ω | IsEllipsoidCritQ p M ω ∧ quadricCubicP p ω ≠ 0 }
  let rbarFn : (Fin (1 + k₀ + k₂) → ℝ) → ℝ := fun ω =>
    ((p.w1 - p.w3) * ω ⟨0, by omega⟩ -
      ∑ i : Fin (k₀ + k₂), p.wy i * ω ⟨1 + i.val, by omega⟩) / p.nTot
  -- Split `S_nz` into `rbar = 0` (`S_zero`) and `rbar ≠ 0` (`S_nonz`).
  let S_zero : Set (Fin (1 + k₀ + k₂) → ℝ) := { ω ∈ S_nz | rbarFn ω = 0 }
  let S_nonz : Set (Fin (1 + k₀ + k₂) → ℝ) := { ω ∈ S_nz | rbarFn ω ≠ 0 }
  have hcov : S_nz ⊆ S_zero ∪ S_nonz := fun ω hω => by
    by_cases hr : rbarFn ω = 0; exact Or.inl ⟨hω, hr⟩; exact Or.inr ⟨hω, hr⟩
  -- Basic equations for every `ω ∈ S_nz`:
  have heq_nz : ∀ ω ∈ S_nz,
      let lam := 3 * quadricCubicP p ω
      let s := ω ⟨0, by omega⟩
      let γ := 2 * s / lam
      lam ≠ 0 ∧ s ≠ 0 ∧ γ ≠ 0 ∧
      quadForm p ω = 2 / (3 * γ) ∧
      (p.w1 + p.w3) * s ^ 2 - (p.w1 - p.w3) * s * rbarFn ω = 1 / 3 ∧
      ∀ i : Fin (k₀ + k₂), (p.wy i - γ * p.qCoeff i) * ω ⟨1 + i.val, by omega⟩ = -p.wy i * rbarFn ω := by
    intro ω ⟨⟨_, hgrad⟩, hPne⟩ lam s γ
    have hlam_ne : lam ≠ 0 := mul_ne_zero (by norm_num) hPne
    have hs_ne : s ≠ 0 := fun hs0 => hPne (by unfold quadricCubicP; change s * quadForm p ω = 0; rw [hs0, zero_mul])
    have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hs_ne) hlam_ne
    have hQ_eq : quadForm p ω = 2 / (3 * γ) := by
      have h1 : lam = 3 * (s * quadForm p ω) := rfl
      have h2 : γ * lam = 2 * s := div_mul_cancel₀ _ hlam_ne
      rw [h1] at h2
      have h3 : (3 * γ * quadForm p ω - 2) * s = 0 := by linarith
      have h4 : 3 * γ * quadForm p ω = 2 := by linarith [(mul_eq_zero.mp h3).resolve_right hs_ne]
      field_simp [hγ_ne]; linarith
    have hMω := hM.2 ω
    have h0 := congr_fun hgrad ⟨0, by omega⟩
    simp only [gradQuadricCubicP, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, hMω.1] at h0
    have hs_eq : (p.w1 + p.w3) * s ^ 2 - (p.w1 - p.w3) * s * rbarFn ω = 1 / 3 := by
      have h1 : 2 * s * ((p.w1 + p.w3) * s - (p.w1 - p.w3) * rbarFn ω) = γ * quadForm p ω := by
        calc 2 * s * ((p.w1 + p.w3) * s - (p.w1 - p.w3) * rbarFn ω)
            = (γ * lam) * ((p.w1 + p.w3) * s - (p.w1 - p.w3) * rbarFn ω) := by
                rw [show γ * lam = 2 * s from div_mul_cancel₀ _ hlam_ne]
          _ = γ * (lam * ((p.w1 + p.w3) * s - (p.w1 - p.w3) * rbarFn ω)) := by ring
          _ = γ * quadForm p ω := by rw [← h0]
      have h2 : γ * quadForm p ω = 2 / 3 := by rw [hQ_eq]; field_simp [hγ_ne]
      linarith
    have hi_eq : ∀ i : Fin (k₀ + k₂),
        (p.wy i - γ * p.qCoeff i) * ω ⟨1 + i.val, by omega⟩ = -p.wy i * rbarFn ω := fun i => by
      have hi := congr_fun hgrad ⟨1 + i.val, by omega⟩
      have hne0 : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
      simp only [gradQuadricCubicP, hne0, ↓reduceDIte, hidx, Pi.smul_apply, smul_eq_mul, hMω.2 i] at hi
      have hmul : lam * ((p.wy i - γ * p.qCoeff i) * ω ⟨1 + i.val, by omega⟩ + p.wy i * rbarFn ω) = 0 := by
        have hγl : γ * lam = 2 * s := div_mul_cancel₀ _ hlam_ne
        calc lam * ((p.wy i - γ * p.qCoeff i) * ω ⟨1 + i.val, by omega⟩ + p.wy i * rbarFn ω)
            = lam * (p.wy i * (ω ⟨1 + i.val, by omega⟩ + rbarFn ω)) - (γ * lam) * p.qCoeff i * ω ⟨1 + i.val, by omega⟩ := by ring
          _ = lam * (p.wy i * (ω ⟨1 + i.val, by omega⟩ + rbarFn ω)) - 2 * s * p.qCoeff i * ω ⟨1 + i.val, by omega⟩ := by rw [hγl]
          _ = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hlam_ne]
    exact ⟨hlam_ne, hs_ne, hγ_ne, hQ_eq, hs_eq, hi_eq⟩
  -- Part A: `S_zero` is finite!
  have hS_zero_fin : S_zero.Finite := by
    -- For every `ω ∈ S_zero`, `γ = 2 s / lam` MUST belong to the finite set `Γ₀ = { wy i / qCoeff i | i }`!
    let Γ₀ : Set ℝ := (fun i : Fin (k₀ + k₂) => p.wy i / p.qCoeff i) '' Set.univ
    have hΓ₀_fin : Γ₀.Finite := Set.finite_univ.image _
    -- Also `s` satisfies `(w1 + w3) s² = 1/3`, so `s` belongs to a finite set `S_s`!
    let S_s : Set ℝ := { s : ℝ | (p.w1 + p.w3) * s ^ 2 + 0 * s + (-1 / 3) = 0 }
    have hSs_fin : S_s.Finite := quadratic_roots_finite (by linarith [p.hw1, p.hw3])
    -- For each `(γ, s) ∈ Γ₀ × S_s`, show `{ ω ∈ S_zero | 2 s / lam = γ ∧ ω 0 = s }` is finite!
    suffices hfiber : ∀ γ ∈ Γ₀, ∀ s ∈ S_s,
        { ω ∈ S_zero | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = γ ∧ ω ⟨0, by omega⟩ = s }.Finite by
      have hsub : S_zero ⊆ ⋃ q ∈ Γ₀ ×ˢ S_s,
          { ω ∈ S_zero | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = q.1 ∧ ω ⟨0, by omega⟩ = q.2 } := by
        intro ω hω
        obtain ⟨hlam, hs, hγ, hQ, hs_eq, hi_eq⟩ := heq_nz ω hω.1
        rw [hω.2, mul_zero, sub_zero] at hs_eq
        have hex_i : ∃ i : Fin (k₀ + k₂), ω ⟨1 + i.val, by omega⟩ ≠ 0 := by
          by_contra hall; push Not at hall
          have hQ0 : quadForm p ω = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i]; ring
          have hQne : quadForm p ω ≠ 0 := by rw [hQ]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hγ)
          exact hQne hQ0
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hgi := hi_eq i₀; rw [hω.2, mul_zero] at hgi
        have hγ_eq : 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = p.wy i₀ / p.qCoeff i₀ := by
          have h0 : p.wy i₀ - (2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω)) * p.qCoeff i₀ = 0 :=
            (mul_eq_zero.mp hgi).resolve_right hi₀
          have hq := p.qCoeff_ne_zero i₀
          have h1 : (2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω)) * p.qCoeff i₀ = p.wy i₀ := by linarith
          exact eq_div_of_mul_eq hq h1
        rw [Set.mem_iUnion₂]
        exact ⟨(2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω), ω ⟨0, by omega⟩),
          ⟨⟨i₀, trivial, hγ_eq.symm⟩, by show (p.w1 + p.w3) * ω ⟨0, by omega⟩ ^ 2 + 0 * ω ⟨0, by omega⟩ + (-1 / 3) = 0; linarith⟩,
          hω, rfl, rfl⟩
      exact ((hΓ₀_fin.prod hSs_fin).biUnion fun q hq => hfiber q.1 hq.1 q.2 hq.2).subset hsub
    intro γ hγ_mem s hs_mem
    let F_gs : Set (Fin (1 + k₀ + k₂) → ℝ) :=
      { ω ∈ S_zero | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = γ ∧ ω ⟨0, by omega⟩ = s }
    -- Notice `I_act := { i | wy i = γ * qCoeff i }` has cardinality `≤ 2` (since `qCoeff < 0` on `i < k₀`
    -- and `qCoeff > 0` on `i ≥ k₀`, so `I_act` is contained EITHER in `{i < k₀}` (card `k₀ ≤ 2`) OR in `{i ≥ k₀}` (card `k₂ ≤ 2`)!).
    let I_act : Finset (Fin (k₀ + k₂)) := Finset.univ.filter (fun i => p.wy i = γ * p.qCoeff i)
    have hI_card : I_act.card ≤ 2 := by
      by_cases hγ_lt : γ < 0
      · have hsub : I_act ⊆ Finset.univ.filter (fun i : Fin (k₀ + k₂) => i.val < k₀) := by
          intro i hi; have heq := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_contra hge
          have hq : 0 < p.qCoeff i := by unfold QuadricParams.qCoeff; simp [hge]; exact p.hm2 _
          have hw := p.wy_pos i
          nlinarith
        have hle := Finset.card_le_card hsub
        have hcard_lt : (Finset.univ.filter (fun i : Fin (k₀ + k₂) => i.val < k₀)).card = k₀ := by
          have heq : Finset.univ.filter (fun i : Fin (k₀ + k₂) => i.val < k₀) =
              Finset.univ.image (fun α : Fin k₀ => (⟨α.val, by omega⟩ : Fin (k₀ + k₂))) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨i.val, h⟩, by ext; rfl⟩, fun ⟨α, hα⟩ => by rw [← hα]; exact α.isLt⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => by ext; exact congr_arg (Fin.val : Fin (k₀ + k₂) → ℕ) h),
            Finset.card_univ, Fintype.card_fin]
        have := p.hk₀.2; omega
      · have hγ_ge : 0 ≤ γ := le_of_not_gt hγ_lt
        have hsub : I_act ⊆ Finset.univ.filter (fun i : Fin (k₀ + k₂) => ¬(i.val < k₀)) := by
          intro i hi; have heq := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          intro hlt
          have hq : p.qCoeff i < 0 := by unfold QuadricParams.qCoeff; simp [hlt]; exact p.hm0 _
          have hw := p.wy_pos i
          nlinarith
        have hle := Finset.card_le_card hsub
        have hcard_ge : (Finset.univ.filter (fun i : Fin (k₀ + k₂) => ¬(i.val < k₀))).card = k₂ := by
          have heq : Finset.univ.filter (fun i : Fin (k₀ + k₂) => ¬(i.val < k₀)) =
              Finset.univ.image (fun β : Fin k₂ => (⟨k₀ + β.val, by omega⟩ : Fin (k₀ + k₂))) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨i.val - k₀, by omega⟩, by ext; dsimp; omega⟩,
              fun ⟨β, hβ⟩ => by rw [← hβ]; dsimp; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => by ext; have := congr_arg Fin.val h; dsimp at this; omega),
            Finset.card_univ, Fintype.card_fin]
        have := p.hk₂.2; omega
    -- On `F_gs`, every `i ∉ I_act` has `ω (1+i) = 0`, and on `I_act`:
    -- `∑_{i ∈ I_act} wy i * ω (1+i) = (w1 - w3) * s` AND `∑_{i ∈ I_act} wy i * ω (1+i)² = 2 / 3`!
    have hact_eqs : ∀ ω ∈ F_gs,
        (∀ i : Fin (k₀ + k₂), i ∉ I_act → ω ⟨1 + i.val, by omega⟩ = 0) ∧
        (∑ i ∈ I_act, p.wy i * ω ⟨1 + i.val, by omega⟩ = (p.w1 - p.w3) * s) ∧
        (∑ i ∈ I_act, p.wy i * (ω ⟨1 + i.val, by omega⟩) ^ 2 = 2 / 3) := by
      intro ω ⟨⟨hω_nz, hrbar0⟩, hγ_eq, hs_eq⟩
      obtain ⟨_, _, hγ_ne, hQ, _, hi_eq⟩ := heq_nz ω hω_nz
      rw [hγ_eq] at hγ_ne hQ hi_eq
      have hzero_out : ∀ i : Fin (k₀ + k₂), i ∉ I_act → ω ⟨1 + i.val, by omega⟩ = 0 := fun i hi => by
        have hne : p.wy i - γ * p.qCoeff i ≠ 0 := by
          intro h0; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩)
        have h1 := hi_eq i; rw [hrbar0, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hne
      have hlin : ∑ i ∈ I_act, p.wy i * ω ⟨1 + i.val, by omega⟩ = (p.w1 - p.w3) * s := by
        have hnum0 : (p.w1 - p.w3) * ω ⟨0, by omega⟩ - ∑ i : Fin (k₀ + k₂), p.wy i * ω ⟨1 + i.val, by omega⟩ = 0 := by
          have := (div_eq_zero_iff.mp hrbar0).resolve_right (ne_of_gt p.nTot_pos); exact this
        have hsum_eq : ∑ i : Fin (k₀ + k₂), p.wy i * ω ⟨1 + i.val, by omega⟩ =
            ∑ i ∈ I_act, p.wy i * ω ⟨1 + i.val, by omega⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ I_act)]
          intro i _ hi; rw [hzero_out i hi, mul_zero]
        rw [← hsum_eq, ← hs_eq]; linarith
      have hquad : ∑ i ∈ I_act, p.wy i * (ω ⟨1 + i.val, by omega⟩) ^ 2 = 2 / 3 := by
        have h1 : ∑ i ∈ I_act, p.wy i * (ω ⟨1 + i.val, by omega⟩) ^ 2 = γ * quadForm p ω := by
          unfold quadForm; rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ I_act)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]; ring
          · intro i _ hi; rw [hzero_out i hi]; ring
        rw [h1, hQ]; field_simp [hγ_ne]
      exact ⟨hzero_out, hlin, hquad⟩
    -- Case split on `I_act.card ∈ {0, 1, 2}`!
    rcases (by omega : I_act.card = 0 ∨ I_act.card = 1 ∨ I_act.card = 2) with hc0 | hc1 | hc2
    · have hemp : F_gs = ∅ := by
        ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro hω
        have hI0 : I_act = ∅ := Finset.card_eq_zero.mp hc0
        have hq := (hact_eqs ω hω).2.2; rw [hI0, Finset.sum_empty] at hq; norm_num at hq
      change F_gs.Finite; rw [hemp]; exact Set.finite_empty
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
      -- `ω` is UNIQUELY determined on `F_gs`!
      have hsub : F_gs ⊆ {fun j : Fin (1 + k₀ + k₂) =>
          if j.val = 0 then s else if j.val = 1 + i₀.val then (p.w1 - p.w3) * s / p.wy i₀ else 0} := by
        intro ω hω; rw [Set.mem_singleton_iff]
        obtain ⟨hout, hlin, _⟩ := hact_eqs ω hω
        rw [hi₀, Finset.sum_singleton] at hlin
        ext j; rcases j with ⟨jv, hjv⟩
        by_cases hj0 : jv = 0
        · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj0
          rw [heq]; simp only [↓reduceIte]; exact hω.2.2
        · let i : Fin (k₀ + k₂) := ⟨jv - 1, by omega⟩
          have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
          rw [heq]; simp only [show 1 + i.val ≠ 0 by omega, ↓reduceIte]
          by_cases hii : i = i₀
          · subst hii; simp only [↓reduceIte]
            field_simp [ne_of_gt (p.wy_pos i)]; linarith
          · have hne_v : 1 + i.val ≠ 1 + i₀.val := fun h => hii (by ext; omega)
            simp only [hne_v, ↓reduceIte]
            exact hout i (by rw [hi₀, Finset.mem_singleton]; exact hii)
      exact (Set.finite_singleton _).subset hsub
    · obtain ⟨i₁, i₂, hne12, hi12⟩ := Finset.card_eq_two.mp hc2
      let P2 : Set (ℝ × ℝ) := { q | p.wy i₁ * q.1 + p.wy i₂ * q.2 = (p.w1 - p.w3) * s ∧
        p.wy i₁ * q.1 ^ 2 + p.wy i₂ * q.2 ^ 2 = 2 / 3 }
      have hP2_fin : P2.Finite := linear_quad_2d_finite (p.wy_pos i₁) (p.wy_pos i₂)
      let mkω : ℝ × ℝ → (Fin (1 + k₀ + k₂) → ℝ) := fun q j =>
        if j.val = 0 then s
        else if j.val = 1 + i₁.val then q.1
        else if j.val = 1 + i₂.val then q.2
        else 0
      have hsub : F_gs ⊆ mkω '' P2 := by
        intro ω hω
        obtain ⟨hout, hlin, hquad⟩ := hact_eqs ω hω
        rw [hi12, Finset.sum_pair hne12] at hlin hquad
        refine ⟨(ω ⟨1 + i₁.val, by omega⟩, ω ⟨1 + i₂.val, by omega⟩), ⟨hlin, hquad⟩, ?_⟩
        ext j; rcases j with ⟨jv, hjv⟩
        by_cases hj0 : jv = 0
        · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj0
          rw [heq]; simp only [mkω, ↓reduceIte]; exact hω.2.2.symm
        · let i : Fin (k₀ + k₂) := ⟨jv - 1, by omega⟩
          have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
          rw [heq]; dsimp only [mkω]
          simp only [show 1 + i.val ≠ 0 by omega, ↓reduceIte]
          by_cases h1 : i = i₁
          · subst h1; simp
          · have hv1 : 1 + i.val ≠ 1 + i₁.val := fun h => h1 (by ext; omega)
            simp only [hv1, ↓reduceIte]
            by_cases h2 : i = i₂
            · subst h2; simp
            · have hv2 : 1 + i.val ≠ 1 + i₂.val := fun h => h2 (by ext; omega)
              simp only [hv2, ↓reduceIte]
              exact (hout i (by rw [hi12, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h1, h2⟩)).symm
      exact (hP2_fin.image mkω).subset hsub
  -- Part B: `S_nonz` (`rbar ≠ 0`) is finite!
  have hS_nonz_fin : S_nonz.Finite := by
    -- Build the denominator polynomial `D(γ) = ∏ i, (wy i - γ * qCoeff i)` (nonzero at `0`: `D(0) = ∏ wy i > 0`)
    -- and the numerator polynomial `N_A(γ) = nTot * D(γ) - ∑ i, wy i ^ 2 * ∏_{j ≠ i} (wy j - γ * qCoeff j)`!
    let linP : Fin (k₀ + k₂) → Polynomial ℝ := fun i =>
      Polynomial.C (p.wy i) - Polynomial.C (p.qCoeff i) * Polynomial.X
    let D_poly : Polynomial ℝ := ∏ i : Fin (k₀ + k₂), linP i
    let D_oth : Fin (k₀ + k₂) → Polynomial ℝ := fun i =>
      ∏ j ∈ Finset.univ.erase i, linP j
    let A_poly : Polynomial ℝ :=
      Polynomial.C p.nTot * D_poly - ∑ i : Fin (k₀ + k₂), Polynomial.C (p.wy i ^ 2) * D_oth i
    let B_poly : Polynomial ℝ :=
      ∑ i : Fin (k₀ + k₂), Polynomial.C (p.qCoeff i * p.wy i ^ 2) * (D_oth i) ^ 2
    -- Note `D_poly.eval 0 = ∏ wy i > 0` and `A_poly.eval 0 = (w1 + w3) * D_poly.eval 0 > 0`!
    have hD0_pos : 0 < D_poly.eval 0 := by
      simp only [D_poly, Polynomial.eval_prod, linP, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero]
      exact Finset.prod_pos fun i _ => p.wy_pos i
    have hA0_eq : A_poly.eval 0 = (p.w1 + p.w3) * D_poly.eval 0 := by
      have hD_eval : D_poly.eval 0 = ∏ i : Fin (k₀ + k₂), p.wy i := by
        simp [D_poly, Polynomial.eval_prod, linP]
      have hDoth_eval : ∀ i : Fin (k₀ + k₂), p.wy i * (D_oth i).eval 0 = D_poly.eval 0 := fun i => by
        rw [hD_eval]
        simp only [D_oth, Polynomial.eval_prod, linP, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero]
        exact Finset.mul_prod_erase Finset.univ p.wy (Finset.mem_univ i)
      have hwy_sum : ∑ i : Fin (k₀ + k₂), p.wy i = (∑ α : Fin k₀, p.w0 α) + (∑ β : Fin k₂, p.w2 β) := by
        let s0 : Finset (Fin (k₀ + k₂)) := Finset.univ.image (fun α : Fin k₀ => (⟨α.val, by omega⟩ : Fin (k₀ + k₂)))
        let s2 : Finset (Fin (k₀ + k₂)) := Finset.univ.image (fun β : Fin k₂ => (⟨k₀ + β.val, by omega⟩ : Fin (k₀ + k₂)))
        have hdisj : Disjoint s0 s2 := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [s0, s2, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨α, hα⟩ := h1; obtain ⟨β, hβ⟩ := h2
          have := congr_arg Fin.val (hα.trans hβ.symm); dsimp at this; omega
        have hunion : s0 ∪ s2 = Finset.univ := by
          ext i; simp only [s0, s2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          by_cases hlt : i.val < k₀
          · left; exact ⟨⟨i.val, hlt⟩, by ext; rfl⟩
          · right; exact ⟨⟨i.val - k₀, by omega⟩, by ext; dsimp; omega⟩
        rw [← hunion, Finset.sum_union hdisj]
        rw [Finset.sum_image (fun a _ b _ h => by ext; exact congr_arg (Fin.val : Fin (k₀ + k₂) → ℕ) h)]
        rw [Finset.sum_image (fun a _ b _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
        congr 1
        · refine Finset.sum_congr rfl fun α _ => ?_; unfold QuadricParams.wy; simp [α.isLt]
        · refine Finset.sum_congr rfl fun β _ => ?_; unfold QuadricParams.wy
          have hnot : ¬(k₀ + β.val < k₀) := by omega
          simp [hnot]
      simp only [A_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum]
      have hsum_t : ∑ i : Fin (k₀ + k₂), p.wy i ^ 2 * (D_oth i).eval 0 = (∑ i : Fin (k₀ + k₂), p.wy i) * D_poly.eval 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc p.wy i ^ 2 * (D_oth i).eval 0 = p.wy i * (p.wy i * (D_oth i).eval 0) := by ring
          _ = p.wy i * D_poly.eval 0 := by rw [hDoth_eval i]
      rw [hsum_t, hwy_sum]; unfold QuadricParams.nTot; ring
    -- Build the master nonzero real polynomial `Master_poly(γ)` whose roots contain `γ` for ALL `ω ∈ S_nonz`!
    let Master_poly : Polynomial ℝ :=
      if p.w1 = p.w3 then A_poly
      else Polynomial.C (2 * (p.w1 + p.w3)) * A_poly ^ 2 -
           Polynomial.C (2 * (p.w1 - p.w3) ^ 2) * A_poly * D_poly -
           Polynomial.C ((p.w1 - p.w3) ^ 2) * Polynomial.X * B_poly
    have hMaster_ne : Master_poly ≠ 0 := by
      intro h0
      have hev := congr_arg (fun f => f.eval 0) h0
      simp only [Polynomial.eval_zero] at hev
      dsimp only [Master_poly] at hev
      split_ifs at hev with heqw
      · rw [hA0_eq] at hev
        have hpos : 0 < (p.w1 + p.w3) * D_poly.eval 0 := mul_pos (by linarith [p.hw1, p.hw3]) hD0_pos
        linarith
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, mul_zero, zero_mul, sub_zero] at hev
        rw [hA0_eq] at hev
        have hfac : 2 * (p.w1 + p.w3) * ((p.w1 + p.w3) * D_poly.eval 0) ^ 2 -
            2 * (p.w1 - p.w3) ^ 2 * ((p.w1 + p.w3) * D_poly.eval 0) * D_poly.eval 0 =
            8 * (p.w1 + p.w3) * p.w1 * p.w3 * (D_poly.eval 0) ^ 2 := by ring
        rw [hfac] at hev
        have hpos : 0 < 8 * (p.w1 + p.w3) * p.w1 * p.w3 * (D_poly.eval 0) ^ 2 := by
          have := p.hw1; have := p.hw3; positivity
        linarith
    let Γ_set : Set ℝ := (Master_poly.roots.toFinset : Set ℝ)
    have hΓ_fin : Γ_set.Finite := Master_poly.roots.toFinset.finite_toSet
    -- For every `ω ∈ S_nonz`, its `γ` is a root of `Master_poly` AND for each `γ ∈ Γ_set`,
    -- there are finitely many `ω ∈ S_nonz` with that `γ`!
    have hγ_mem_root : ∀ ω ∈ S_nonz,
        let γ := 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω)
        γ ∈ Γ_set ∧
        (∀ i : Fin (k₀ + k₂), p.wy i - γ * p.qCoeff i ≠ 0) ∧
        (rbarFn ω) ^ 2 * (∑ i : Fin (k₀ + k₂), p.qCoeff i * p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) ^ 2) = 2 / (3 * γ) := by
      intro ω ⟨hω_nz, hrbar_ne⟩ γ
      obtain ⟨_, hs_ne, hγ_ne, hQ, hs_eq, hi_eq⟩ := heq_nz ω hω_nz
      have hden_ne : ∀ i : Fin (k₀ + k₂), p.wy i - γ * p.qCoeff i ≠ 0 := fun i h0 => by
        have h := hi_eq i; rw [h0, zero_mul] at h
        exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (p.wy_pos i))) hrbar_ne h.symm
      have hωi : ∀ i : Fin (k₀ + k₂), ω ⟨1 + i.val, by omega⟩ = -p.wy i * rbarFn ω / (p.wy i - γ * p.qCoeff i) := fun i => by
        have h := hi_eq i; field_simp [hden_ne i]; linarith
      have hD_eval_ne : D_poly.eval γ ≠ 0 := by
        simp only [D_poly, Polynomial.eval_prod, linP, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa [mul_comm] using hden_ne i
      have hDoth_mul : ∀ i : Fin (k₀ + k₂), (p.wy i - γ * p.qCoeff i) * (D_oth i).eval γ = D_poly.eval γ := fun i => by
        simp only [D_poly, D_oth, Polynomial.eval_prod, linP, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [show p.wy i - γ * p.qCoeff i = p.wy i - p.qCoeff i * γ by ring]
        exact Finset.mul_prod_erase Finset.univ (fun j => p.wy j - p.qCoeff j * γ) (Finset.mem_univ i)
      have hA_val : A_poly.eval γ / D_poly.eval γ =
          p.nTot - ∑ i : Fin (k₀ + k₂), p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) := by
        simp only [A_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum]
        rw [sub_div, mul_div_cancel_right₀ _ hD_eval_ne, Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hDoth_ne : (D_oth i).eval γ ≠ 0 := right_ne_zero_of_mul (by rw [hDoth_mul i]; exact hD_eval_ne)
        rw [← hDoth_mul i]; field_simp [hden_ne i, hDoth_ne]
      have hB_val : B_poly.eval γ / (D_poly.eval γ) ^ 2 =
          ∑ i : Fin (k₀ + k₂), p.qCoeff i * p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) ^ 2 := by
        simp only [B_poly, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hDoth_ne : (D_oth i).eval γ ≠ 0 := right_ne_zero_of_mul (by rw [hDoth_mul i]; exact hD_eval_ne)
        rw [← hDoth_mul i]; field_simp [hden_ne i, hDoth_ne]
      -- From `rbar` definition: `(w1 - w3) * s = (A_poly.eval γ / D_poly.eval γ) * rbarFn ω`!
      have hAs : (p.w1 - p.w3) * ω ⟨0, by omega⟩ = (A_poly.eval γ / D_poly.eval γ) * rbarFn ω := by
        have hdef : p.nTot * rbarFn ω = (p.w1 - p.w3) * ω ⟨0, by omega⟩ -
            ∑ i : Fin (k₀ + k₂), p.wy i * ω ⟨1 + i.val, by omega⟩ :=
          mul_div_cancel₀ _ (ne_of_gt p.nTot_pos)
        rw [hA_val, sub_mul, sub_mul, Finset.sum_mul]
        have hsum_ω : ∑ i : Fin (k₀ + k₂), p.wy i * ω ⟨1 + i.val, by omega⟩ =
            -(∑ i : Fin (k₀ + k₂), p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) * rbarFn ω) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hωi i]; field_simp [hden_ne i]
        rw [hsum_ω] at hdef; linarith
      -- From `quadForm p ω = 2 / (3 * γ)`:
      have hB_eq : (rbarFn ω) ^ 2 * (∑ i : Fin (k₀ + k₂), p.qCoeff i * p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) ^ 2) =
          2 / (3 * γ) := by
        rw [← hQ]; unfold quadForm; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hωi i]; field_simp [hden_ne i]
      have hroot : Master_poly.eval γ = 0 := by
        dsimp only [Master_poly]
        split_ifs with heqw
        · rw [heqw, sub_self, zero_mul] at hAs
          have h0 : A_poly.eval γ / D_poly.eval γ = 0 := (mul_eq_zero.mp hAs.symm).resolve_right hrbar_ne
          exact (div_eq_zero_iff.mp h0).resolve_right hD_eval_ne
        · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          have hw_ne : p.w1 - p.w3 ≠ 0 := sub_ne_zero.mpr heqw
          have hs_val : ω ⟨0, by omega⟩ = (A_poly.eval γ / D_poly.eval γ) * rbarFn ω / (p.w1 - p.w3) := by
            field_simp [hw_ne, hD_eval_ne] at hAs ⊢; linarith
          rw [hs_val] at hs_eq
          have hB_eq' : (rbarFn ω) ^ 2 * (B_poly.eval γ / (D_poly.eval γ) ^ 2) = 2 / (3 * γ) := by
            rwa [hB_val]
          have hcomb : (rbarFn ω) ^ 2 * (2 * (p.w1 + p.w3) * (A_poly.eval γ) ^ 2 -
              2 * (p.w1 - p.w3) ^ 2 * A_poly.eval γ * D_poly.eval γ -
              (p.w1 - p.w3) ^ 2 * γ * B_poly.eval γ) = 0 := by
            -- Multiply `hs_eq` by `6 * (w1 - w3)^2 * D^2` and use `3 * γ * rbar^2 * B = 2 * D^2`!
            have h1 : 3 * (p.w1 + p.w3) * (A_poly.eval γ) ^ 2 * (rbarFn ω) ^ 2 -
                3 * (p.w1 - p.w3) ^ 2 * A_poly.eval γ * D_poly.eval γ * (rbarFn ω) ^ 2 =
                (p.w1 - p.w3) ^ 2 * (D_poly.eval γ) ^ 2 := by
              field_simp [hw_ne, hD_eval_ne] at hs_eq; linarith
            have h2 : 3 * γ * (rbarFn ω) ^ 2 * B_poly.eval γ = 2 * (D_poly.eval γ) ^ 2 := by
              have hdiv : (rbarFn ω) ^ 2 * B_poly.eval γ / (D_poly.eval γ) ^ 2 = 2 / (3 * γ) := by
                simpa [mul_div_assoc] using hB_eq'
              have hcr := (div_eq_div_iff (pow_ne_zero 2 hD_eval_ne) (mul_ne_zero (by norm_num) hγ_ne)).mp hdiv
              linear_combination hcr
            linear_combination (2 : ℝ) / 3 * h1 - ((p.w1 - p.w3) ^ 2 / 3) * h2
          exact (mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 hrbar_ne)
      exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hMaster_ne).mpr hroot), hden_ne, hB_eq⟩
    -- For each `γ ∈ Γ_set`, `{ ω ∈ S_nonz | 2 s / lam = γ }` is finite (at most 4 points)!
    suffices hfib : ∀ γ ∈ Γ_set,
        { ω ∈ S_nonz | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = γ }.Finite by
      have hsub : S_nonz ⊆ ⋃ γ ∈ Γ_set, { ω ∈ S_nonz | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = γ } :=
        fun ω hω => Set.mem_iUnion₂.mpr ⟨_, (hγ_mem_root ω hω).1, hω, rfl⟩
      exact (hΓ_fin.biUnion hfib).subset hsub
    intro γ _
    let F_γ : Set (Fin (1 + k₀ + k₂) → ℝ) :=
      { ω ∈ S_nonz | 2 * ω ⟨0, by omega⟩ / (3 * quadricCubicP p ω) = γ }
    rcases F_γ.eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩
    · change F_γ.Finite; rw [hemp]; exact Set.finite_empty
    · obtain ⟨_, hden_ne, hB_eq₀⟩ := hγ_mem_root ω₀ hω₀.1
      rw [hω₀.2] at hden_ne hB_eq₀
      obtain ⟨_, _, hγ_ne, _, _, _⟩ := heq_nz ω₀ hω₀.1.1
      rw [hω₀.2] at hγ_ne
      let Bv := ∑ i : Fin (k₀ + k₂), p.qCoeff i * p.wy i ^ 2 / (p.wy i - γ * p.qCoeff i) ^ 2
      have hBv_ne : Bv ≠ 0 := by
        intro h0
        change (rbarFn ω₀) ^ 2 * Bv = 2 / (3 * γ) at hB_eq₀
        rw [h0, mul_zero] at hB_eq₀
        exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hγ_ne) hB_eq₀.symm
      -- `rbarFn ω` satisfies `Bv * rbar^2 - 2/(3γ) = 0` (at most 2 values!),
      -- and for each `rbar`, `s = ω 0` satisfies `(w1 + w3) s^2 - (w1 - w3) rbar s - 1/3 = 0` (at most 2 values!),
      -- and `(rbar, s)` uniquely determines `ω`!
      let S_r : Set ℝ := { r : ℝ | Bv * r ^ 2 + 0 * r + (-2 / (3 * γ)) = 0 }
      have hSr_fin : S_r.Finite := quadratic_roots_finite hBv_ne
      let S_s_of : ℝ → Set ℝ := fun r => { s : ℝ | (p.w1 + p.w3) * s ^ 2 + (-(p.w1 - p.w3) * r) * s + (-1 / 3) = 0 }
      have hSs_of_fin : ∀ r : ℝ, (S_s_of r).Finite := fun r => quadratic_roots_finite (by linarith [p.hw1, p.hw3])
      let mkω : ℝ × ℝ → (Fin (1 + k₀ + k₂) → ℝ) := fun q j =>
        if h : j.val = 0 then q.2
        else -p.wy ⟨j.val - 1, by omega⟩ * q.1 / (p.wy ⟨j.val - 1, by omega⟩ - γ * p.qCoeff ⟨j.val - 1, by omega⟩)
      have hsub : F_γ ⊆ ⋃ r ∈ S_r, (fun s => mkω (r, s)) '' S_s_of r := by
        intro ω ⟨hω_nz_r, hγ_eq⟩
        obtain ⟨_, _, _, _, hs_eq, hi_eq⟩ := heq_nz ω hω_nz_r.1
        obtain ⟨_, _, hB_eq⟩ := hγ_mem_root ω hω_nz_r
        rw [hγ_eq] at hB_eq hi_eq
        have hr_mem : rbarFn ω ∈ S_r := by
          show Bv * (rbarFn ω) ^ 2 + 0 * rbarFn ω + (-2 / (3 * γ)) = 0
          dsimp only [Bv]; linear_combination hB_eq
        have hs_mem : ω ⟨0, by omega⟩ ∈ S_s_of (rbarFn ω) := by
          show (p.w1 + p.w3) * ω ⟨0, by omega⟩ ^ 2 + (-(p.w1 - p.w3) * rbarFn ω) * ω ⟨0, by omega⟩ + (-1 / 3) = 0
          linarith
        rw [Set.mem_iUnion₂]
        refine ⟨rbarFn ω, hr_mem, ω ⟨0, by omega⟩, hs_mem, ?_⟩
        ext j; rcases j with ⟨jv, hjv⟩
        by_cases hj0 : jv = 0
        · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj0
          rw [heq]; simp [mkω]
        · let i : Fin (k₀ + k₂) := ⟨jv - 1, by omega⟩
          have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
          rw [heq]; dsimp only [mkω]
          have hne : 1 + i.val ≠ 0 := by omega
          have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
          simp only [hne, ↓reduceDIte, hidx]
          have hi := hi_eq i; field_simp [hden_ne i]; linarith
      exact (hSr_fin.biUnion fun r _ => (hSs_of_fin r).image _).subset hsub
  exact (hS_zero_fin.union hS_nonz_fin).subset hcov

/-! ### Part 5: Universal Angular Instability on `Crit_+` and Both Poles -/

/-- At EVERY critical direction `ω ∈ Crit_+` (`0 < P(ω)`), the tangent vector `w = (-2 s, y)`
satisfies `wᵀ M ω = 0` and `wᵀ (3 P(ω) M - H_P(ω)) w = 3 P(ω) (wᵀ M w) + 6 P(ω) > 0`! -/
theorem crit_pos_expanding_tangent {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {ω : Fin (1 + k₀ + k₂) → ℝ}
    (hcrit : IsEllipsoidCritQ p M ω) (hP : 0 < quadricCubicP p ω) :
    ∃ w : Fin (1 + k₀ + k₂) → ℝ,
      dotProduct w (M *ᵥ ω) = 0 ∧
      0 < dotProduct w (((3 * quadricCubicP p ω) • M - hessQuadricCubicP p ω) *ᵥ w) := by
  let w : Fin (1 + k₀ + k₂) → ℝ := fun j => if j.val = 0 then -2 * ω j else ω j
  have hw_grad : dotProduct w (gradQuadricCubicP p ω) = 0 := by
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
    unfold dotProduct
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
    have h0 : w ⟨0, by omega⟩ * gradQuadricCubicP p ω ⟨0, by omega⟩ = -2 * quadricCubicP p ω := by
      simp [w, gradQuadricCubicP, quadricCubicP]; ring
    have h1 : ∑ i : Fin (k₀ + k₂), w ⟨1 + i.val, by omega⟩ * gradQuadricCubicP p ω ⟨1 + i.val, by omega⟩ =
        2 * quadricCubicP p ω := by
      unfold quadricCubicP quadForm; rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
      simp only [w, gradQuadricCubicP, hne, ↓reduceIte, ↓reduceDIte, hidx]; ring
    linarith
  have hw_orth : dotProduct w (M *ᵥ ω) = 0 := by
    have h := hw_grad
    rw [hcrit.2, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have hw_hess : dotProduct w (hessQuadricCubicP p ω *ᵥ w) = -6 * quadricCubicP p ω := by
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
    have hrow0 : (hessQuadricCubicP p ω *ᵥ w) ⟨0, by omega⟩ = 2 * quadForm p ω := by
      simp only [mulVec, dotProduct]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
      simp only [hessQuadricCubicP, ↓reduceDIte, zero_mul, zero_add]
      unfold quadForm; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
      simp only [hne, ↓reduceDIte, w, ↓reduceIte, hidx]; ring
    have hrowi : ∀ i : Fin (k₀ + k₂),
        (hessQuadricCubicP p ω *ᵥ w) ⟨1 + i.val, by omega⟩ =
          -2 * ω ⟨0, by omega⟩ * p.qCoeff i * ω ⟨1 + i.val, by omega⟩ := fun i => by
      simp only [mulVec, dotProduct]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
      have ht0 : hessQuadricCubicP p ω ⟨1 + i.val, by omega⟩ ⟨0, by omega⟩ * w ⟨0, by omega⟩ =
          -4 * ω ⟨0, by omega⟩ * p.qCoeff i * ω ⟨1 + i.val, by omega⟩ := by
        simp only [hessQuadricCubicP, hne, ↓reduceDIte, w, ↓reduceIte, hidx]; ring
      have htsum : ∑ j : Fin (k₀ + k₂),
          hessQuadricCubicP p ω ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ * w ⟨1 + j.val, by omega⟩ =
          2 * ω ⟨0, by omega⟩ * p.qCoeff i * ω ⟨1 + i.val, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · simp only [hessQuadricCubicP, hne, ↓reduceDIte, ↓reduceIte, w, hidx]
        · intro j _ hji
          have hnej : (⟨1 + i.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ ⟨1 + j.val, by omega⟩ := fun h => by
            apply hji; ext; have := congr_arg Fin.val h; dsimp at this; omega
          simp only [hessQuadricCubicP, hne, show 1 + j.val ≠ 0 by omega, hnej, ↓reduceDIte, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      linarith
    unfold dotProduct
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => by ext; have := congr_arg Fin.val h; dsimp at this; omega)]
    rw [hrow0]
    have h0 : w ⟨0, by omega⟩ * (2 * quadForm p ω) = -4 * quadricCubicP p ω := by
      simp only [w, ↓reduceIte]; unfold quadricCubicP; ring
    have h1 : ∑ i : Fin (k₀ + k₂), w ⟨1 + i.val, by omega⟩ * (hessQuadricCubicP p ω *ᵥ w) ⟨1 + i.val, by omega⟩ =
        -2 * quadricCubicP p ω := by
      unfold quadricCubicP quadForm; rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrowi i]
      have hne : 1 + i.val ≠ 0 := by omega
      simp only [w, hne, ↓reduceIte]; ring
    linarith
  refine ⟨w, hw_orth, ?_⟩
  rw [sub_mulVec, smul_mat_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hw_hess]
  have hM_nn : 0 ≤ dotProduct w (M *ᵥ w) := by
    by_cases hw0 : w = 0
    · rw [hw0, zero_dotProduct]
    · exact le_of_lt (hM.2 w hw0)
  nlinarith

/-- The compact zero-level quadric `ZSet p M = { ω | ωᵀ M ω = 1 ∧ ω 0 = 0 ∧ Q(ω) = 0 }`. -/
def ZSet {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) : Set (Fin (1 + k₀ + k₂) → ℝ) :=
  { ω | dotProduct ω (M *ᵥ ω) = 1 ∧ ω ⟨0, by omega⟩ = 0 ∧ quadForm p ω = 0 }

/-- Positive and negative poles `± (M₀₀)^{-1/2} e₀` on the ellipsoid `E_M`. -/
noncomputable def poleVec {k₀ k₂ : ℕ} (M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (sgn : ℝ) : Fin (1 + k₀ + k₂) → ℝ :=
  (sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) • Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1

lemma M00_pos {k₀ k₂ : ℕ} {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) : 0 < M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have he : (Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1 : Fin (1 + k₀ + k₂) → ℝ) ≠ 0 := by
    intro h; have := congr_fun h ⟨0, by omega⟩; simp at this
  have h := hM.2 _ he
  simpa [dotProduct_single_left, mulVec_single] using h

lemma poleVec_ell {k₀ k₂ : ℕ} {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    dotProduct (poleVec M sgn) (M *ᵥ poleVec M sgn) = 1 := by
  have hm00 := M00_pos hM
  unfold poleVec
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_single_left, mulVec_single]
  simp only [Matrix.col_apply, Pi.smul_apply, MulOpposite.op_one, one_smul, one_mul]
  have hsq : (sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) ^ 2 = 1 / M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [div_pow, hsgn, Real.sq_sqrt (le_of_lt hm00)]
  calc sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) *
        (sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) * M ⟨0, by omega⟩ ⟨0, by omega⟩)
      = (sgn / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) ^ 2 * M ⟨0, by omega⟩ ⟨0, by omega⟩ := by ring
    _ = 1 / M ⟨0, by omega⟩ ⟨0, by omega⟩ * M ⟨0, by omega⟩ ⟨0, by omega⟩ := by rw [hsq]
    _ = 1 := by field_simp [ne_of_gt hm00]

/-- Classification of `Crit_0`: every critical direction with `P(ω) = 0` is either `+pole`, `-pole`,
or lies in `ZSet p M`! -/
theorem crit_zero_classification {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {ω : Fin (1 + k₀ + k₂) → ℝ}
    (hcrit : IsEllipsoidCritQ p M ω) (hP : quadricCubicP p ω = 0) :
    ω = poleVec M 1 ∨ ω = poleVec M (-1) ∨ ω ∈ ZSet p M := by
  have hgrad0 : gradQuadricCubicP p ω = 0 := by rw [hcrit.2, hP, mul_zero, zero_smul]
  have hQ0 : quadForm p ω = 0 := by
    have h0 := congr_fun hgrad0 ⟨0, by omega⟩
    simpa [gradQuadricCubicP] using h0
  by_cases hs : ω ⟨0, by omega⟩ = 0
  · exact Or.inr (Or.inr ⟨hcrit.1, hs, hQ0⟩)
  · have hy0 : ∀ i : Fin (k₀ + k₂), ω ⟨1 + i.val, by omega⟩ = 0 := fun i => by
      have hi := congr_fun hgrad0 ⟨1 + i.val, by omega⟩
      have hne : 1 + i.val ≠ 0 := by omega
      have hidx : (⟨1 + i.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i := by ext; dsimp; omega
      simp only [gradQuadricCubicP, hne, ↓reduceDIte, hidx, Pi.zero_apply] at hi
      have hne_c : 2 * ω ⟨0, by omega⟩ * p.qCoeff i ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hs) (p.qCoeff_ne_zero i)
      exact (mul_eq_zero.mp hi).resolve_left hne_c
    have hω_eq : ω = (ω ⟨0, by omega⟩) • Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1 := by
      ext j; rcases j with ⟨jv, hjv⟩
      by_cases hj0 : jv = 0
      · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj0
        rw [heq]; simp
      · let i : Fin (k₀ + k₂) := ⟨jv - 1, by omega⟩
        have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
        rw [heq, hy0 i]; simp [show (⟨1 + i.val, by omega⟩ : Fin (1 + k₀ + k₂)) ≠ ⟨0, by omega⟩ by
          intro h; have := congr_arg Fin.val h; dsimp at this; omega]
    have hnorm := hcrit.1
    rw [hω_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_single_left, mulVec_single] at hnorm
    simp only [Matrix.col_apply, Pi.smul_apply, MulOpposite.op_one, one_smul, one_mul] at hnorm
    have hm00 := M00_pos hM
    have hsq : (ω ⟨0, by omega⟩) ^ 2 = (1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm00)]
      field_simp [ne_of_gt hm00]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; rw [hω_eq, hpos]; unfold poleVec; rfl
    · right; left; rw [hω_eq, hneg]; unfold poleVec
      congr 1; ring

/-- Strict angular instability at both poles `poleVec M (±1)`: there is a tangent vector `w`
(`wᵀ M ω = 0`) with `0 < wᵀ (-H_P(ω)) w`! -/
theorem pole_expanding_tangent {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let ω := poleVec M sgn
    ∃ w : Fin (1 + k₀ + k₂) → ℝ,
      dotProduct w (M *ᵥ ω) = 0 ∧
      0 < dotProduct w ((-hessQuadricCubicP p ω) *ᵥ w) := by
  intro ω
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hω_ell : dotProduct ω (M *ᵥ ω) = 1 := poleVec_ell hM hsgn2
  have hm00 := M00_pos hM
  -- Pick `i_pick = 0` (`qCoeff = -m0 0 < 0`) if `sgn = 1`, or `i_pick = k₀` (`qCoeff = +m2 0 > 0`) if `sgn = -1`!
  let i_pick : Fin (k₀ + k₂) := if sgn = 1 then ⟨0, by have := p.hk₀.1; omega⟩ else ⟨k₀, by have := p.hk₂.1; omega⟩
  have hsign_prod : 0 < -(ω ⟨0, by omega⟩ * p.qCoeff i_pick) := by
    have hsqrt_pos : 0 < Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := Real.sqrt_pos.mpr hm00
    rcases hsgn with rfl | rfl
    · have hω0 : ω ⟨0, by omega⟩ = 1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := by simp [ω, poleVec]
      have hq : p.qCoeff i_pick = -p.m0 ⟨0, by have := p.hk₀.1; omega⟩ := by
        simp [i_pick, QuadricParams.qCoeff, show 0 < k₀ by have := p.hk₀.1; omega]
      rw [hω0, hq]; have := p.hm0 ⟨0, by have := p.hk₀.1; omega⟩
      have hpos1 : 0 < 1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := div_pos one_pos hsqrt_pos
      nlinarith
    · have hω0 : ω ⟨0, by omega⟩ = -1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := by simp [ω, poleVec]
      have hq : p.qCoeff i_pick = p.m2 ⟨0, by have := p.hk₂.1; omega⟩ := by
        have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        have hnotlt : ¬(k₀ < k₀) := by omega
        have hsub0 : (⟨k₀ - k₀, by have := p.hk₂.1; omega⟩ : Fin k₂) = ⟨0, by have := p.hk₂.1; omega⟩ := by
          ext; dsimp; omega
        simp [i_pick, hne1, QuadricParams.qCoeff, hnotlt, hsub0]
      rw [hω0, hq]; have := p.hm2 ⟨0, by have := p.hk₂.1; omega⟩
      have hpos1 : 0 < 1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) := div_pos one_pos hsqrt_pos
      have hneg1 : -1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩) = -(1 / Real.sqrt (M ⟨0, by omega⟩ ⟨0, by omega⟩)) := by ring
      rw [hneg1]; nlinarith
  let e_i : Fin (1 + k₀ + k₂) → ℝ := Pi.single (M := fun _ => ℝ) ⟨1 + i_pick.val, by omega⟩ 1
  let w : Fin (1 + k₀ + k₂) → ℝ := e_i - (dotProduct e_i (M *ᵥ ω)) • ω
  have hw_orth : dotProduct w (M *ᵥ ω) = 0 := by
    dsimp only [w]; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hω_ell, mul_one, sub_self]
  -- Since `ω (1 + i) = 0` for all `i`, `hessQuadricCubicP p ω` vanishes on `ω` and equals `2 ω_0 q_i` on `e_i`!
  have hω_y0 : ∀ j : Fin (1 + k₀ + k₂), j.val ≠ 0 → ω j = 0 := fun j hj => by
    have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congr_arg Fin.val h)
    dsimp only [ω, poleVec]; rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
  have hH_w : ∀ j : Fin (1 + k₀ + k₂),
      (hessQuadricCubicP p ω *ᵥ w) j =
        if j = ⟨1 + i_pick.val, by omega⟩ then 2 * ω ⟨0, by omega⟩ * p.qCoeff i_pick else 0 := fun j => by
    simp only [mulVec, dotProduct]
    by_cases hj0 : j.val = 0
    · have hnej : j ≠ ⟨1 + i_pick.val, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
      simp only [hnej, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold hessQuadricCubicP; simp only [hj0, ↓reduceDIte]
      split_ifs with hk0
      · simp
      · rw [hω_y0 k hk0]; ring
    · have hterm : ∀ k : Fin (1 + k₀ + k₂),
          hessQuadricCubicP p ω j k * w k =
            if k = j then 2 * ω ⟨0, by omega⟩ * p.qCoeff ⟨j.val - 1, by omega⟩ * w j else 0 := fun k => by
        unfold hessQuadricCubicP; simp only [hj0, ↓reduceDIte]
        by_cases hk0 : k.val = 0
        · have hne : k ≠ j := fun h => hj0 (h ▸ hk0)
          simp only [hk0, ↓reduceDIte, hne, ↓reduceIte, hω_y0 j hj0]; ring
        · simp only [hk0, ↓reduceDIte]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hjk : j ≠ k := Ne.symm hkj
            simp [hkj, hjk]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hwj : w j = e_i j := by dsimp only [w]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hω_y0 j hj0, mul_zero, sub_zero]
      rw [hwj]; dsimp only [e_i]
      by_cases hji : j = ⟨1 + i_pick.val, by omega⟩
      · subst hji
        have hidx : (⟨1 + i_pick.val - 1, by omega⟩ : Fin (k₀ + k₂)) = i_pick := by ext; dsimp; omega
        simp [hidx]
      · simp [Pi.single_eq_of_ne hji, hji]
  have hw_ei : w ⟨1 + i_pick.val, by omega⟩ = 1 := by
    dsimp only [w, e_i]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hω_y0 _ (by dsimp; omega)]
    simp
  refine ⟨w, hw_orth, ?_⟩
  rw [neg_mulVec, dotProduct_neg]
  have hval : dotProduct w (hessQuadricCubicP p ω *ᵥ w) = 2 * ω ⟨0, by omega⟩ * p.qCoeff i_pick := by
    unfold dotProduct
    simp_rw [hH_w]
    rw [Finset.sum_eq_single ⟨1 + i_pick.val, by omega⟩]
    · simp [hw_ei]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval]; linarith

/-! ### Part 6: Uniform Transverse Hyperbolicity & Compactness on `ZSet p M` -/

lemma ZSet_isCompact {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ} (hM : IsSymmPosDef M) :
    IsCompact (ZSet p M) := by
  let R := mkSPDRoot hM
  have hclosed : IsClosed (ZSet p M) := by
    have h1 : IsClosed { ω : Fin (1 + k₀ + k₂) → ℝ | dotProduct ω (M *ᵥ ω) = 1 } := by
      have hMv : ∀ i, Continuous (fun ω : Fin (1 + k₀ + k₂) → ℝ => (M *ᵥ ω) i) := fun i =>
        continuous_finset_sum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
      have hdot : Continuous (fun ω : Fin (1 + k₀ + k₂) → ℝ => dotProduct ω (M *ᵥ ω)) :=
        continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).mul (hMv i)
      exact isClosed_eq hdot continuous_const
    have h2 : IsClosed { ω : Fin (1 + k₀ + k₂) → ℝ | ω ⟨0, by omega⟩ = 0 } :=
      isClosed_eq (continuous_apply _) continuous_const
    have h3 : IsClosed { ω : Fin (1 + k₀ + k₂) → ℝ | quadForm p ω = 0 } :=
      isClosed_eq (continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply _).pow 2))
        continuous_const
    exact h1.inter (h2.inter h3)
  let Bbound : ℝ := ∑ i : Fin (1 + k₀ + k₂), ∑ j : Fin (1 + k₀ + k₂), |R.Binv i j| + 1
  have hsub : ZSet p M ⊆ Metric.closedBall 0 Bbound := fun ω hω => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by dsimp only [Bbound]; positivity)]
    have hu_unit : dotProduct (R.B *ᵥ ω) (R.B *ᵥ ω) = 1 := by rw [R.dot_B, hω.1]
    have hu_le1 : ∀ j : Fin (1 + k₀ + k₂), |(R.B *ᵥ ω) j| ≤ 1 := fun j => by
      have hsq : (R.B *ᵥ ω) j ^ 2 ≤ ∑ k, (R.B *ᵥ ω) k ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hsum : ∑ k, (R.B *ᵥ ω) k ^ 2 = 1 := by simpa [dotProduct, sq] using hu_unit
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hω_eq : ω = R.Binv *ᵥ (R.B *ᵥ ω) := by rw [mulVec_mulVec, R.hBinv_B, one_mulVec]
    intro i; rw [hω_eq, Real.norm_eq_abs]
    simp only [mulVec, dotProduct]
    calc |∑ j, R.Binv i j * (R.B *ᵥ ω) j|
        ≤ ∑ j, |R.Binv i j * (R.B *ᵥ ω) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |R.Binv i j| * |(R.B *ᵥ ω) j| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |R.Binv i j| * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu_le1 j) (abs_nonneg _)
      _ = ∑ j, |R.Binv i j| := by simp
      _ ≤ Bbound := by
          have hle := Finset.single_le_sum (f := fun i' => ∑ j, |R.Binv i' j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp only [Bbound]; linarith
  exact (isCompact_closedBall (0 : Fin (1 + k₀ + k₂) → ℝ) Bbound).of_isClosed_subset hclosed hsub

/-- Scalar hyperbolicity functions on `Fin (1 + k₀ + k₂) → ℝ`:
`a = G_{00} > 0`, `b(ω) = (G e₀) · ∇Q(ω)`, `c(ω) = ∇Q(ω) · (G ∇Q(ω))`. -/
def hypA {k₀ k₂ : ℕ} (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ) : ℝ :=
  G ⟨0, by omega⟩ ⟨0, by omega⟩

def hypB {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  dotProduct (G *ᵥ Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1) (gradQ p ω)

def hypC {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    (G : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ)
    (ω : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  dotProduct (gradQ p ω) (G *ᵥ gradQ p ω)

/-- Pointwise strict hyperbolicity on `ZSet p M`: `0 < a`, `0 < c(ω)`, `b(ω)² < a * c(ω)`,
and `0 < √(a c(ω)) - |b(ω)|`! -/
theorem ZSet_pointwise_hyperbolic {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {ω : Fin (1 + k₀ + k₂) → ℝ} (hω : ω ∈ ZSet p M) :
    let G := (mkSPDRoot hM).S
    0 < hypA G ∧ 0 < hypC p G ω ∧ (hypB p G ω) ^ 2 < hypA G * hypC p G ω ∧
    0 < Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω| := by
  intro G
  let R := mkSPDRoot hM
  have hG : IsSymmPosDef G := R.S_isSymmPosDef
  have ha_pos : 0 < hypA G := M00_pos hG
  have hgradQ_ne : gradQ p ω ≠ 0 := by
    intro h0
    have hω0 : ω = 0 := by
      ext j; rcases j with ⟨jv, hjv⟩
      by_cases hj : jv = 0
      · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj
        rw [heq]; exact hω.2.1
      · have hj0 := congr_fun h0 ⟨jv, hjv⟩
        simp only [gradQ, hj, ↓reduceDIte, Pi.zero_apply] at hj0
        have hne : 2 * p.qCoeff ⟨jv - 1, by omega⟩ ≠ 0 :=
          mul_ne_zero (by norm_num) (p.qCoeff_ne_zero _)
        exact (mul_eq_zero.mp hj0).resolve_left hne
    have h1 := hω.1; rw [hω0, zero_dotProduct] at h1; norm_num at h1
  have hc_pos : 0 < hypC p G ω := hG.2 (gradQ p ω) hgradQ_ne
  -- Strict Cauchy–Schwarz `b^2 < a * c`: test `G` on `v := (-b) • e₀ + a • gradQ ω ≠ 0`!
  let e₀ : Fin (1 + k₀ + k₂) → ℝ := Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1
  let v : Fin (1 + k₀ + k₂) → ℝ := (-hypB p G ω) • e₀ + (hypA G) • gradQ p ω
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hgrad_zero : gradQ p ω = 0 := by
      ext j; by_cases hj : j.val = 0
      · simp [gradQ, hj]
      · have hjv := congr_fun hv0 j
        have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congr_arg Fin.val h)
        simp only [v, e₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
          mul_zero, zero_add, Pi.zero_apply] at hjv
        exact (mul_eq_zero.mp hjv).resolve_left (ne_of_gt ha_pos)
    exact hgradQ_ne hgrad_zero
  have hv_pos : 0 < dotProduct v (G *ᵥ v) := hG.2 v hv_ne
  have hv_expand : dotProduct v (G *ᵥ v) = hypA G * (hypA G * hypC p G ω - (hypB p G ω) ^ 2) := by
    have heGe : dotProduct e₀ (G *ᵥ e₀) = hypA G := by
      simp [e₀, hypA, dotProduct_single_left, mulVec_single]
    have heGg : dotProduct e₀ (G *ᵥ gradQ p ω) = hypB p G ω := by
      rw [symm_bilin_comm hG.1, dotProduct_comm]; rfl
    have hgGe : dotProduct (gradQ p ω) (G *ᵥ e₀) = hypB p G ω := by
      rw [dotProduct_comm]; rfl
    dsimp only [v]
    rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, heGe, heGg, hgGe]; unfold hypC; ring
  have hdet_pos : (hypB p G ω) ^ 2 < hypA G * hypC p G ω := by
    rw [hv_expand] at hv_pos; nlinarith
  have hgap : 0 < Real.sqrt (hypA G * hypC p G ω) - |hypB p G ω| := by
    have hlt : |hypB p G ω| < Real.sqrt (hypA G * hypC p G ω) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdet_pos
    linarith
  exact ⟨ha_pos, hc_pos, hdet_pos, hgap⟩

/-- Linear independence of `{ M ω, e₀, ∇Q(ω) }` at every point `ω ∈ ZSet p M`! -/
lemma ZSet_grad_indep {k₀ k₂ : ℕ} (p : QuadricParams k₀ k₂)
    {M : Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ}
    (hM : IsSymmPosDef M) {ω : Fin (1 + k₀ + k₂) → ℝ} (hω : ω ∈ ZSet p M)
    (c₁ c₂ c₃ : ℝ)
    (hlin : c₁ • (M *ᵥ ω) + c₂ • Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1 + c₃ • gradQ p ω = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hdot := congr_arg (fun v => dotProduct ω v) hlin
  rw [dotProduct_zero, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, hω.1, dotProduct_single, mul_one, hω.2.1, dot_gradQ_self, hω.2.2] at hdot
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hdot
  subst hdot
  simp only [zero_smul, zero_add] at hlin
  have hc2 : c₂ = 0 := by
    have h0 := congr_fun hlin ⟨0, by omega⟩
    simp [gradQ] at h0; exact h0
  subst hc2
  simp only [zero_smul, zero_add] at hlin
  have hgrad_ne : gradQ p ω ≠ 0 := by
    intro h0
    have hω0 : ω = 0 := by
      ext j; rcases j with ⟨jv, hjv⟩
      by_cases hj : jv = 0
      · have heq : (⟨jv, hjv⟩ : Fin (1 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hj
        rw [heq]; exact hω.2.1
      · have hj0 := congr_fun h0 ⟨jv, hjv⟩
        simp only [gradQ, hj, ↓reduceDIte, Pi.zero_apply] at hj0
        exact (mul_eq_zero.mp hj0).resolve_left (mul_ne_zero (by norm_num) (p.qCoeff_ne_zero _))
    have h1 := hω.1; rw [hω0, zero_dotProduct] at h1; norm_num at h1
  have hc3 : c₃ = 0 := (smul_eq_zero.mp hlin).resolve_right hgrad_ne
  exact ⟨rfl, rfl, hc3⟩

end KuramotoSync.QuadricCubicSpec
