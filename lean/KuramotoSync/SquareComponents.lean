import KuramotoSync.GlobalDynamics
import KuramotoSync.KuramotoODE
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Connected-Component Structure of Unsynchronized Flat Square States (`μ̂ > 11/16`)

Extends the `μ̂ > 7/10` square-state structure theorem (`GlobalDynamics.flat_square_state_structure_and_gap`)
past the `7/10` connectivity wall to **all** augmented minimum degrees `u > 11/16 = 0.6875`
(in particular `u = 699/1000 = 0.699`).

At `u > 11/16`:
1. Every corner `B_r` has `|B_r| ∈ [(u - 1/2) n, (1 - u) n]` and at most `2` connected components
   (3 components would require `5(u - 1/2) ≤ 3(1 - u) ↔ u ≤ 11/16`).
2. Not both an even corner and an odd corner can be disconnected (else `n ≤ (5 - 6u) n ↔ u ≤ 2/3`).
3. Rotating `g` by `+1` if needed, **both `B_1` and `B_3` are connected** (`1` component each), while
   `B_0` and `B_2` decompose into `k₀, k₂ ∈ {1, 2}` connected components `C_{0,α}` and `C_{2,β}`
   (total center dimension modulo global rotation: `d = 1 + k₀ + k₂ ∈ {3, 4, 5}`).
4. Each component `C_{0,α}` has equal positive edge counts `m_{0,α} > 0` to `B_1` and `B_3`, and
   each `C_{2,β}` has equal positive edge counts `m_{2,β} > 0` to `B_1` and `B_3`, with
   `∑_α m_{0,α} = ∑_β m_{2,β} = m_adj > 0`.
5. The Hessian kernel is **exact** (the `(d + 1)`-dimensional space of component-constant vectors)
   and there exists a strictly positive transverse spectral gap `λ_⊥ > 0` on the orthogonal
   complement `W^⊥ = { v | ∑_{a ∈ C} v a = 0 ∀ C }` (proved by compactness of the unit sphere).
6. Along the `d`-dimensional centered rigid component motions `J x`, the Kuramoto energy obeys the
   **exact trigonometric identity**:
     `E_G(θ* + J x) - E_G(θ*) = 2 sin(s) * (∑_α m_{0,α} cos(u_α) - ∑_β m_{2,β} cos(v_β))`,
   and the `d × d` mass matrix `M = Jᵀ J` is symmetric positive definite with explicit rank-1-shifted
   diagonal action.
-/

open scoped BigOperators
open Complex Matrix

namespace KuramotoSync.SquareComponents

open KuramotoSync.GlobalDynamics KuramotoSync.KuramotoODE

/-! ### Helper: Continuity of Finite Sums -/

lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α] {f : ι → α → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x; exact Finset.sum_insert ha

/-! ### Part 1: Rigid Component Motions and Mass Matrix -/

/-- General symmetric positive-definite predicate on `Fin d × Fin d` real matrices. -/
def IsSymmPosDef {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (M *ᵥ v)

/-- Raw rigid shift on `Fin n` for a component assignment `compOf : Fin n → Fin (2 + k₀ + k₂)`:
- component `0` (`B_1`): `+s = +x 0`
- component `1` (`B_3`): `-s = -x 0`
- component `2 + α` (`C_{0,α}`): `-u_α = -x (1 + α)`
- component `2 + k₀ + β` (`C_{2,β}`): `-v_β = -x (1 + k₀ + β)` -/
def compRigidShift {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) (a : Fin n) : ℝ :=
  let c := (compOf a).val
  if c = 0 then x ⟨0, by omega⟩
  else if c = 1 then -x ⟨0, by omega⟩
  else if h : c - 2 < k₀ + k₂ then -x ⟨1 + (c - 2), by omega⟩
  else 0

/-- Mean of `compRigidShift` over `Fin n`. -/
noncomputable def compRigidMean {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ b : Fin n, compRigidShift k₀ k₂ compOf x b

/-- Zero-mean rigid component displacement `J x` on `Fin n`. -/
noncomputable def compRigidCentered {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) (a : Fin n) : ℝ :=
  compRigidShift k₀ k₂ compOf x a - compRigidMean k₀ k₂ compOf x

/-- Matrix `J : Matrix (Fin n) (Fin (1 + k₀ + k₂)) ℝ` whose columns are `compRigidCentered (Pi.single j 1)`. -/
noncomputable def compRigidMat {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) :
    Matrix (Fin n) (Fin (1 + k₀ + k₂)) ℝ :=
  fun a j => compRigidCentered k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) a

/-- Gram mass matrix `M = Jᵀ * J` on `Fin (1 + k₀ + k₂)`. -/
noncomputable def compMassMat {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) :
    Matrix (Fin (1 + k₀ + k₂)) (Fin (1 + k₀ + k₂)) ℝ :=
  (compRigidMat k₀ k₂ compOf)ᵀ * compRigidMat k₀ k₂ compOf

lemma compRigidShift_linear {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) (a : Fin n) :
    compRigidShift k₀ k₂ compOf x a =
      ∑ j : Fin (1 + k₀ + k₂), compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) a * x j := by
  unfold compRigidShift
  dsimp only
  split_ifs with h0 h1 h2
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne (Ne.symm hj)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne (Ne.symm hj)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨1 + ((compOf a).val - 2), by omega⟩]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne (Ne.symm hj)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

lemma compRigidCentered_eq_mulVec {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) :
    compRigidCentered k₀ k₂ compOf x = compRigidMat k₀ k₂ compOf *ᵥ x := by
  ext a
  simp only [compRigidMat, compRigidCentered, compRigidMean, mulVec, dotProduct]
  have h1 := compRigidShift_linear k₀ k₂ compOf x a
  have h2 : ∑ b : Fin n, compRigidShift k₀ k₂ compOf x b =
      ∑ j : Fin (1 + k₀ + k₂), (∑ b : Fin n, compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) b) * x j := by
    simp_rw [compRigidShift_linear k₀ k₂ compOf x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma compRigidCentered_sum_zero {n : ℕ} (hn : 1 ≤ n) (k₀ k₂ : ℕ)
    (compOf : Fin n → Fin (2 + k₀ + k₂)) (x : Fin (1 + k₀ + k₂) → ℝ) :
    ∑ a : Fin n, compRigidCentered k₀ k₂ compOf x a = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold compRigidCentered compRigidMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

lemma compMassMat_isSymm {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂)) :
    (compMassMat k₀ k₂ compOf).IsSymm := by
  show (compMassMat k₀ k₂ compOf)ᵀ = compMassMat k₀ k₂ compOf
  unfold compMassMat
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma compMassMat_quad {n : ℕ} (k₀ k₂ : ℕ) (compOf : Fin n → Fin (2 + k₀ + k₂))
    (x : Fin (1 + k₀ + k₂) → ℝ) :
    dotProduct x (compMassMat k₀ k₂ compOf *ᵥ x) =
      ∑ a : Fin n, (compRigidCentered k₀ k₂ compOf x a) ^ 2 := by
  unfold compMassMat
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← compRigidCentered_eq_mulVec]
  simp only [dotProduct, sq]

lemma compMassMat_isSymmPosDef {n : ℕ} (k₀ k₂ : ℕ)
    (compOf : Fin n → Fin (2 + k₀ + k₂))
    (hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c) :
    IsSymmPosDef (compMassMat k₀ k₂ compOf) := by
  refine ⟨compMassMat_isSymm k₀ k₂ compOf, fun x hx => ?_⟩
  rw [compMassMat_quad]
  have hnn : 0 ≤ ∑ a : Fin n, (compRigidCentered k₀ k₂ compOf x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hnn fun h0 => hx ?_
  have hzero : ∀ a : Fin n, compRigidCentered k₀ k₂ compOf x a = 0 := fun a => by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (compRigidCentered k₀ k₂ compOf x b))).mp
      h0.symm a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hsq
  -- Extract `compRigidShift x a = compRigidMean x` for all `a`.
  have hconst : ∀ a : Fin n, compRigidShift k₀ k₂ compOf x a = compRigidMean k₀ k₂ compOf x := fun a =>
    sub_eq_zero.mp (hzero a)
  obtain ⟨a0, ha0⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨a1, ha1⟩ := hsurj ⟨1, by omega⟩
  have hs0 : x ⟨0, by omega⟩ = compRigidMean k₀ k₂ compOf x := by
    have h := hconst a0
    simpa [compRigidShift, ha0] using h
  have hs1 : -x ⟨0, by omega⟩ = compRigidMean k₀ k₂ compOf x := by
    have h := hconst a1
    simpa [compRigidShift, ha1] using h
  have hmean0 : compRigidMean k₀ k₂ compOf x = 0 := by linarith
  ext j
  rcases j with ⟨jv, hjv⟩
  by_cases hj0 : jv = 0
  · subst hj0; simp only [Pi.zero_apply]; linarith
  · have hlt : jv - 1 < k₀ + k₂ := by omega
    obtain ⟨ac, hac⟩ := hsurj ⟨2 + (jv - 1), by omega⟩
    have hc := hconst ac
    have hval : (compOf ac).val = 2 + (jv - 1) := by rw [hac]
    have hne0 : (compOf ac).val ≠ 0 := by omega
    have hne1 : (compOf ac).val ≠ 1 := by omega
    have hlt' : (compOf ac).val - 2 < k₀ + k₂ := by omega
    have hidx : (⟨1 + ((compOf ac).val - 2), by omega⟩ : Fin (1 + k₀ + k₂)) = ⟨jv, hjv⟩ := by
      ext; dsimp only; omega
    simp only [compRigidShift, hne0, hne1, hlt', ↓reduceIte, ↓reduceDIte, hidx, hmean0] at hc
    simp only [Pi.zero_apply]; linarith

/-- Explicit coordinate action of `compMassMat *ᵥ x` in terms of component sizes and `compRigidMean x`. -/
lemma compMassMat_mulVec_eq {n : ℕ} (hn : 1 ≤ n) (k₀ k₂ : ℕ)
    (compOf : Fin n → Fin (2 + k₀ + k₂)) (x : Fin (1 + k₀ + k₂) → ℝ) :
    let w : Fin (2 + k₀ + k₂) → ℝ := fun c => ((Finset.univ.filter (fun a => compOf a = c)).card : ℝ)
    let rbar := compRigidMean k₀ k₂ compOf x
    (compMassMat k₀ k₂ compOf *ᵥ x) ⟨0, by omega⟩ =
      (w ⟨0, by omega⟩ + w ⟨1, by omega⟩) * x ⟨0, by omega⟩ -
      (w ⟨0, by omega⟩ - w ⟨1, by omega⟩) * rbar ∧
    (∀ i : Fin (k₀ + k₂),
      (compMassMat k₀ k₂ compOf *ᵥ x) ⟨1 + i.val, by omega⟩ =
        w ⟨2 + i.val, by omega⟩ * (x ⟨1 + i.val, by omega⟩ + rbar)) ∧
    (n : ℝ) * rbar =
      (w ⟨0, by omega⟩ - w ⟨1, by omega⟩) * x ⟨0, by omega⟩ -
      ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ * x ⟨1 + i.val, by omega⟩ ∧
    (n : ℝ) = w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ := by
  intro w rbar
  -- Helper: `(Jᵀ *ᵥ (J *ᵥ x)) j = ∑ a, compRigidShift (Pi.single j 1) a * compRigidCentered x a`
  -- because `∑ a, compRigidCentered x a = 0`!
  have hmul_j : ∀ j : Fin (1 + k₀ + k₂),
      (compMassMat k₀ k₂ compOf *ᵥ x) j =
        ∑ a : Fin n, compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) a *
          compRigidCentered k₀ k₂ compOf x a := fun j => by
    unfold compMassMat
    rw [← mulVec_mulVec, ← compRigidCentered_eq_mulVec]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, compRigidMat, compRigidCentered]
    have hsum0 := compRigidCentered_sum_zero hn k₀ k₂ compOf x
    unfold compRigidCentered at hsum0
    have hsplit : (∑ a : Fin n,
        (compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) a -
          compRigidMean k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1)) *
        (compRigidShift k₀ k₂ compOf x a - compRigidMean k₀ k₂ compOf x)) =
      (∑ a : Fin n, compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) a *
        (compRigidShift k₀ k₂ compOf x a - compRigidMean k₀ k₂ compOf x)) -
      compRigidMean k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) j 1) *
        ∑ a : Fin n, (compRigidShift k₀ k₂ compOf x a - compRigidMean k₀ k₂ compOf x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit, hsum0, mul_zero, sub_zero]
  have hsum_comp : ∀ (f : Fin (2 + k₀ + k₂) → ℝ),
      ∑ a : Fin n, f (compOf a) = ∑ c : Fin (2 + k₀ + k₂), w c * f c := fun f => by
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion (fun c : Fin (2 + k₀ + k₂) => Finset.univ.filter (fun a => compOf a = c)) := by
      ext a; simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hcongr : ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), f (compOf a) =
          ∑ _a ∈ Finset.univ.filter (fun a => compOf a = c), f c :=
        Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_split : ∀ (f : Fin (2 + k₀ + k₂) → ℝ),
      ∑ c : Fin (2 + k₀ + k₂), f c =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ i : Fin (k₀ + k₂), f ⟨2 + i.val, by omega⟩ := fun f => by
    let s01 : Finset (Fin (2 + k₀ + k₂)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let srest : Finset (Fin (2 + k₀ + k₂)) :=
      Finset.univ.image (fun i : Fin (k₀ + k₂) => (⟨2 + i.val, by omega⟩ : Fin (2 + k₀ + k₂)))
    have hdisj : Disjoint s01 srest := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [s01, srest, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hc1 hc2
      obtain ⟨i, hi⟩ := hc2
      rcases hc1 with rfl | rfl <;> have := congr_arg Fin.val hi <;> dsimp at this <;> omega
    have hunion : s01 ∪ srest = Finset.univ := by
      ext c; simp only [s01, srest, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      rcases c with ⟨cv, hcv⟩
      by_cases h0 : cv = 0
      · left; left; ext; exact h0
      · by_cases h1 : cv = 1
        · left; right; ext; exact h1
        · right; exact ⟨⟨cv - 2, by omega⟩, by ext; dsimp; omega⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hs01 : ∑ c ∈ s01, f c = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
      rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)]
    have hsrest : ∑ c ∈ srest, f c = ∑ i : Fin (k₀ + k₂), f ⟨2 + i.val, by omega⟩ := by
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ h; ext; have := congr_arg Fin.val h; dsimp at this; omega
    rw [hs01, hsrest]
  have hshift_fn : ∀ (y : Fin (1 + k₀ + k₂) → ℝ),
      ∃ g : Fin (2 + k₀ + k₂) → ℝ,
        (∀ a : Fin n, compRigidShift k₀ k₂ compOf y a = g (compOf a)) ∧
        g ⟨0, by omega⟩ = y ⟨0, by omega⟩ ∧
        g ⟨1, by omega⟩ = -y ⟨0, by omega⟩ ∧
        (∀ i : Fin (k₀ + k₂), g ⟨2 + i.val, by omega⟩ = -y ⟨1 + i.val, by omega⟩) := fun y => by
    refine ⟨fun c => if c.val = 0 then y ⟨0, by omega⟩ else if c.val = 1 then -y ⟨0, by omega⟩
      else if h : c.val - 2 < k₀ + k₂ then -y ⟨1 + (c.val - 2), by omega⟩ else 0,
      fun a => rfl, by simp, by simp, fun i => ?_⟩
    have hne0 : 2 + i.val ≠ 0 := by omega
    have hne1 : 2 + i.val ≠ 1 := by omega
    have hlt : 2 + i.val - 2 < k₀ + k₂ := by omega
    have hidx : (⟨1 + (2 + i.val - 2), by omega⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + i.val, by omega⟩ := by
      ext; dsimp; omega
    simp [hne0, hne1, hlt, hidx]
  obtain ⟨gx, hgx_a, hgx0, hgx1, hgxi⟩ := hshift_fn x
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Component 0
    rw [hmul_j ⟨0, by omega⟩]
    obtain ⟨ge, hge_a, hge0, hge1, hgei⟩ := hshift_fn (Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1)
    have hrew : ∑ a : Fin n, compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) ⟨0, by omega⟩ 1) a *
        compRigidCentered k₀ k₂ compOf x a =
        ∑ a : Fin n, (ge (compOf a) * (gx (compOf a) - rbar)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hge_a a]; unfold compRigidCentered; rw [hgx_a a]
    rw [hrew, hsum_comp (fun c => ge c * (gx c - rbar)), hsum_split]
    have hsum_zero : ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ * (ge ⟨2 + i.val, by omega⟩ * (gx ⟨2 + i.val, by omega⟩ - rbar)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hgei i, Pi.single_eq_of_ne (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)]
      ring
    rw [hsum_zero, add_zero, hge0, hge1, hgx0, hgx1]
    simp only [Pi.single_eq_same]; ring
  · -- Component `1 + i`
    intro i
    rw [hmul_j ⟨1 + i.val, by omega⟩]
    obtain ⟨ge, hge_a, hge0, hge1, hgei⟩ := hshift_fn (Pi.single (M := fun _ => ℝ) ⟨1 + i.val, by omega⟩ 1)
    have hrew : ∑ a : Fin n, compRigidShift k₀ k₂ compOf (Pi.single (M := fun _ => ℝ) ⟨1 + i.val, by omega⟩ 1) a *
        compRigidCentered k₀ k₂ compOf x a =
        ∑ a : Fin n, (ge (compOf a) * (gx (compOf a) - rbar)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hge_a a]; unfold compRigidCentered; rw [hgx_a a]
    rw [hrew, hsum_comp (fun c => ge c * (gx c - rbar)), hsum_split]
    have h0z : ge ⟨0, by omega⟩ = 0 := by
      rw [hge0, Pi.single_eq_of_ne (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)]
    have h1z : ge ⟨1, by omega⟩ = 0 := by
      rw [hge1, Pi.single_eq_of_ne (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)]; ring
    rw [h0z, h1z]
    have hsum_eq : ∑ j : Fin (k₀ + k₂), w ⟨2 + j.val, by omega⟩ * (ge ⟨2 + j.val, by omega⟩ * (gx ⟨2 + j.val, by omega⟩ - rbar)) =
        w ⟨2 + i.val, by omega⟩ * (x ⟨1 + i.val, by omega⟩ + rbar) := by
      rw [Finset.sum_eq_single i]
      · rw [hgei i, hgxi i, Pi.single_eq_same]; ring
      · intro j _ hji
        rw [hgei j, Pi.single_eq_of_ne (by intro h; apply hji; ext; have := congr_arg Fin.val h; dsimp at this; omega)]
        ring
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_eq]; ring
  · -- `n * rbar`
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [rbar]; unfold compRigidMean
    have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ∑ b : Fin n, compRigidShift k₀ k₂ compOf x b) =
        ∑ b : Fin n, compRigidShift k₀ k₂ compOf x b := by field_simp [hn_ne]
    rw [hcancel]
    have hrew : ∑ b : Fin n, compRigidShift k₀ k₂ compOf x b = ∑ b : Fin n, gx (compOf b) :=
      Finset.sum_congr rfl fun b _ => hgx_a b
    rw [hrew, hsum_comp gx, hsum_split, hgx0, hgx1]
    have hneg : ∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ * gx ⟨2 + i.val, by omega⟩ =
        -(∑ i : Fin (k₀ + k₂), w ⟨2 + i.val, by omega⟩ * x ⟨1 + i.val, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hgxi i]; ring
    rw [hneg]; ring
  · -- `n = ∑ w`
    have h1 : (n : ℝ) = ∑ _a : Fin n, (1 : ℝ) := by simp
    rw [h1, hsum_comp (fun _ => (1 : ℝ)), hsum_split]
    simp

/-! ### Part 2: Connected-Component Decomposition of Flat Square States (`u > 11/16`) -/

/-- Induced connectivity relation inside a single corner `B_r = { a | g a = r }`. -/
def CornerReach {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → Fin 4) (r : Fin 4) :
    Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun a b => g a = r ∧ g b = r ∧ G.Adj a b)

lemma cornerReach_symm {n : ℕ} {G : SimpleGraph (Fin n)} {g : Fin n → Fin 4} {r : Fin 4}
    {a b : Fin n} (h : CornerReach G g r a b) : CornerReach G g r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

lemma cornerReach_corner {n : ℕ} {G : SimpleGraph (Fin n)} {g : Fin n → Fin 4} {r : Fin 4}
    {a b : Fin n} (ha : g a = r) (h : CornerReach G g r a b) : g b = r := by
  induction h with
  | refl => exact ha
  | tail _ hstep _ => exact hstep.2.1

set_option maxHeartbeats 1600000 in
/-- Complete Structural, Connected-Component, Spectral-Gap, and Exact-Energy Theorem for
unsynchronized flat square states at any augmented degree `u > 11 / 16 = 0.6875`
(in particular `u = 699 / 1000 = 0.699`). -/
theorem flat_square_state_component_structure {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hu : (11 / 16 : ℝ) < u)
    (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ)
    (hD4 : (graphMacrostate hn G θ).D4 = 0)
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
        kuramotoHessianQuad G θ v = 0) ∧
      (0 < lam_perp ∧ ∀ v : Fin n → ℝ,
        (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
        lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ v) ∧
      (∀ x : Fin (1 + k₀ + k₂) → ℝ,
        kuramotoEnergy G (fun a => θ a + compRigidCentered k₀ k₂ compOf x a) - kuramotoEnergy G θ =
        2 * Real.sin (x ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.1, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.1, by omega⟩)))) ∧
      IsSymmPosDef (compMassMat k₀ k₂ compOf) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- Step 1: Extract raw 4-corner assignment `g₀ : Fin n → Fin 4` from `D4 = 0` and flatness.
  have hnorm4 : ‖(graphMacrostate hn G θ).rho 4‖ = 1 := by
    unfold Macrostate.D4 at hD4
    have h0 : 0 ≤ ‖(graphMacrostate hn G θ).rho 4‖ := norm_nonneg _
    nlinarith
  have heq4 : ∀ a b : Fin n,
      Complex.exp (Complex.I * (4 * θ a)) = Complex.exp (Complex.I * (4 * θ b)) := by
    have h := SquareStates.eq_of_norm_weighted_sum_unit
      (x := (graphMacrostate hn G θ).x)
      (z := fun a => Complex.exp (Complex.I * ((4 : ℝ) * θ a)))
      (graphMacrostate hn G θ).hx_pos
      (graphMacrostate hn G θ).hx_sum
      (fun a => by
        have h1 : Complex.I * ((4 : ℝ) * (θ a : ℂ)) = (((4 : ℝ) * θ a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I])
      (by simpa [Macrostate.rho, graphMacrostate] using hnorm4)
    intro a b; exact h a b
  let a0 : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℂ := fun a => Complex.exp (Complex.I * (θ a - θ a0 : ℝ))
  have hz4 : ∀ a, z a ^ 4 = 1 := fun a => by
    simp only [z, ← Complex.exp_nat_mul]
    have hmul : (4 : ℕ) * (Complex.I * ((θ a - θ a0 : ℝ) : ℂ)) =
        Complex.I * (4 * θ a) - Complex.I * (4 * θ a0) := by push_cast; ring
    rw [hmul, Complex.exp_sub, heq4 a a0, div_self (Complex.exp_ne_zero _)]
  have hz_cases : ∀ a, z a = 1 ∨ z a = Complex.I ∨ z a = -1 ∨ z a = -Complex.I := fun a => by
    have hfac : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) = 0 := by
      have h4 := hz4 a
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hexp : (z a - 1) * (z a - Complex.I) * (z a + 1) * (z a + Complex.I) =
          z a ^ 4 - 1 - (z a ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
      rw [hexp, h4, hI]; ring
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h3)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h4)))
  classical
  let g₀ : Fin n → Fin 4 := fun a =>
    if z a = 1 then 0 else if z a = Complex.I then 1 else if z a = -1 then 2 else 3
  have htrig : ∀ a b : Fin n,
      Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) = z a * (z b)⁻¹ := fun a b => by
    simp only [z, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hz_val : ∀ a, z a =
      match g₀ a with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I := fun a => by
    rcases hz_cases a with h0 | h1 | h2 | h3
    · simp [g₀, h0]
    · have hne0 : Complex.I ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g₀, h1, hne0]
    · have hne0 : (-1 : ℂ) ≠ 1 := by norm_num
      have hne1 : (-1 : ℂ) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g₀, h2, hne0, hne1]
    · have hne0 : (-Complex.I) ≠ 1 := by intro h; have := congr_arg Complex.im h; simp at this
      have hne1 : (-Complex.I) ≠ Complex.I := by intro h; have := congr_arg Complex.im h; simp at this; linarith
      have hne2 : (-Complex.I) ≠ -1 := by intro h; have := congr_arg Complex.im h; simp at this
      simp [g₀, h3, hne0, hne1, hne2]
  -- Helper proving all trigonometric relations for ANY cyclic shift `g a = g₀ a + shift`!
  have htrig_shift : ∀ (shift : Fin 4),
      let g : Fin n → Fin 4 := fun a => g₀ a + shift
      (∀ a b, g a = g b → Real.cos (θ a - θ b) = 1 ∧ Real.sin (θ a - θ b) = 0) ∧
      (∀ a b, g b = g a + 2 → Real.cos (θ a - θ b) = -1 ∧ Real.sin (θ a - θ b) = 0) ∧
      (∀ a b, g b = g a + 1 → Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = -1) ∧
      (∀ a b, g a = g b + 1 → Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = 1) := by
    intro shift g
    have hcs : ∀ a b : Fin n,
        Real.cos (θ a - θ b) = (z a * (z b)⁻¹).re ∧ Real.sin (θ a - θ b) = (z a * (z b)⁻¹).im := fun a b => by
      have h := htrig a b
      exact ⟨by rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re],
             by rw [← h, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      have h0 : g₀ a = g₀ b := by simpa [g] using hab
      obtain ⟨hc, hs⟩ := hcs a b; rw [hz_val a, hz_val b, h0] at hc hs
      generalize g₀ b = gb at hc hs
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) gb with rfl | rfl | rfl | rfl <;> simp_all
    · intro a b hab
      have h0 : g₀ b = g₀ a + 2 := by
        have : g₀ b + shift = g₀ a + 2 + shift := by
          calc g₀ b + shift = g b := rfl
            _ = g a + 2 := hab
            _ = g₀ a + shift + 2 := rfl
            _ = g₀ a + 2 + shift := by abel
        exact add_right_cancel this
      obtain ⟨hc, hs⟩ := hcs a b; rw [hz_val a, hz_val b, h0] at hc hs
      generalize g₀ a = ga at hc hs
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ga with rfl | rfl | rfl | rfl <;>
        simp [Fin.reduceAdd] at hc hs <;> simp [hc, hs]
    · intro a b hab
      have h0 : g₀ b = g₀ a + 1 := by
        have : g₀ b + shift = g₀ a + 1 + shift := by
          calc g₀ b + shift = g b := rfl
            _ = g a + 1 := hab
            _ = g₀ a + shift + 1 := rfl
            _ = g₀ a + 1 + shift := by abel
        exact add_right_cancel this
      obtain ⟨hc, hs⟩ := hcs a b; rw [hz_val a, hz_val b, h0] at hc hs
      generalize g₀ a = ga at hc hs
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ga with rfl | rfl | rfl | rfl <;>
        simp [Fin.reduceAdd] at hc hs <;> simp [hc, hs]
    · intro a b hab
      have h0 : g₀ a = g₀ b + 1 := by
        have : g₀ a + shift = g₀ b + 1 + shift := by
          calc g₀ a + shift = g a := rfl
            _ = g b + 1 := hab
            _ = g₀ b + shift + 1 := rfl
            _ = g₀ b + 1 + shift := by abel
        exact add_right_cancel this
      obtain ⟨hc, hs⟩ := hcs b a; rw [hz_val a, hz_val b, h0] at hc hs
      generalize g₀ b = gb at hc hs
      have h1 : Real.cos (θ b - θ a) = 0 ∧ Real.sin (θ b - θ a) = -1 := by
        rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) gb with rfl | rfl | rfl | rfl <;>
          simp [Fin.reduceAdd] at hc hs <;> simp [hc, hs]
      constructor
      · rw [← Real.cos_neg]; convert h1.1 using 2; ring
      · rw [show θ a - θ b = -(θ b - θ a) by ring, Real.sin_neg, h1.2]; norm_num
  -- Step 2: Basic flat-square properties for `g₀` (valid for ANY `u > 1/2`):
  -- no opposite edges, vertex torque balance, positive `m_adj`, corner sizes in `[(u - 1/2) n, (1 - u) n]`.
  obtain ⟨hcos0_same, hcos0_opp, hcos0_adj, hcos0_adj_rev⟩ := htrig_shift 0
  have hno_opp0 : ∀ a b : Fin n, G.Adj a b → g₀ b ≠ g₀ a + 2 := by
    intro a b hab hopp
    let i := g₀ a
    let j := g₀ a + 2
    let v : Fin n → ℝ := fun p => if g₀ p = i then 1 else 0
    have hQ := hflat.2 v
    unfold kuramotoHessianQuad at hQ
    have hterm_nonpos : ∀ p q : Fin n,
        (if G.Adj p q then Real.cos (θ p - θ q) * (v p - v q) ^ 2 else 0) ≤
        if (p = a ∧ q = b) then (-1 : ℝ) else 0 := by
      intro p q
      by_cases hpq : G.Adj p q
      · simp only [hpq, ↓reduceIte, v]
        by_cases hpi : g₀ p = i <;> by_cases hqi : g₀ q = i
        · simp [hpi, hqi]; split_ifs with h <;> try norm_num
          exfalso; rcases h with ⟨rfl, rfl⟩
          have : g₀ p + 2 = g₀ p := hopp.symm.trans hqi
          rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ p) with h4 | h4 | h4 | h4 <;>
            rw [h4] at this <;> simp [Fin.reduceAdd] at this
        · have hdiff : (1 - (0 : ℝ)) ^ 2 = 1 := by norm_num
          simp only [hpi, hqi, ↓reduceIte, hdiff, mul_one]
          have hq_cases : g₀ q = g₀ p + 1 ∨ g₀ p = g₀ q + 1 ∨ g₀ q = g₀ p + 2 := by
            have h1 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ p)
            have h2 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ q)
            rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
            all_goals
              solve
              | (exfalso; apply hqi; rw [h2, ← h1, hpi])
              | (left; rw [h1, h2]; decide)
              | (right; left; rw [h1, h2]; decide)
              | (right; right; rw [h1, h2]; decide)
          rcases hq_cases with h | h | h
          · rw [(hcos0_adj p q (by simpa using h)).1]; split_ifs with hab'
            · rcases hab' with ⟨rfl, rfl⟩
              have : g₀ p + 2 = g₀ p + 1 := hopp.symm.trans h
              rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ p) with h4 | h4 | h4 | h4 <;>
                rw [h4] at this <;> simp [Fin.reduceAdd] at this
            · norm_num
          · rw [(hcos0_adj_rev p q (by simpa using h)).1]; split_ifs with hab'
            · rcases hab' with ⟨rfl, rfl⟩
              have : g₀ p = g₀ p + 2 + 1 := by rw [← hopp]; exact h
              rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ p) with h4 | h4 | h4 | h4 <;>
                rw [h4] at this <;> simp [Fin.reduceAdd] at this
            · norm_num
          · rw [(hcos0_opp p q (by simpa using h)).1]; split_ifs <;> norm_num
        · have hdiff : (0 - (1 : ℝ)) ^ 2 = 1 := by norm_num
          simp only [hpi, hqi, ↓reduceIte, hdiff, mul_one]
          have hq_cases : g₀ q = g₀ p + 1 ∨ g₀ p = g₀ q + 1 ∨ g₀ q = g₀ p + 2 := by
            have h1 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ p)
            have h2 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ q)
            rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
            all_goals
              solve
              | (exfalso; apply hpi; rw [h1, ← h2, hqi])
              | (left; rw [h1, h2]; decide)
              | (right; left; rw [h1, h2]; decide)
              | (right; right; rw [h1, h2]; decide)
          rcases hq_cases with h | h | h
          · rw [(hcos0_adj p q (by simpa using h)).1]; split_ifs with hab'
            · rcases hab' with ⟨rfl, rfl⟩; exact absurd rfl hpi
            · norm_num
          · rw [(hcos0_adj_rev p q (by simpa using h)).1]; split_ifs with hab'
            · rcases hab' with ⟨rfl, rfl⟩; exact absurd rfl hpi
            · norm_num
          · rw [(hcos0_opp p q (by simpa using h)).1]; split_ifs <;> norm_num
        · simp [hpi, hqi]; split_ifs with hab'
          · rcases hab' with ⟨rfl, rfl⟩; exact absurd rfl hpi
          · norm_num
      · simp only [hpq, ↓reduceIte]; split_ifs with hab'
        · rcases hab' with ⟨rfl, rfl⟩; exact absurd hab hpq
        · norm_num
    have hsum_le : (∑ p : Fin n, ∑ q : Fin n,
        if G.Adj p q then Real.cos (θ p - θ q) * (v p - v q) ^ 2 else 0) ≤ -1 := by
      calc _ ≤ ∑ p : Fin n, ∑ q : Fin n, (if (p = a ∧ q = b) then (-1 : ℝ) else 0) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm_nonpos p q
        _ = -1 := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b] <;> simp
            · intro p _ hpa; refine Finset.sum_eq_zero fun q _ => by simp [hpa]
            · intro h; exact absurd (Finset.mem_univ a) h
    linarith
  -- Step 3: Prove corner size bounds for `g₀` (all 4 corners nonempty and in `[(u - 1/2) n, (1 - u) n]`).
  let B0 : Fin 4 → Finset (Fin n) := fun r => Finset.univ.filter (fun a => g₀ a = r)
  have htorq0 : ∀ a : Fin n,
      (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card =
      (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card := by
    intro a
    have heq := hflat.1 a
    have hsplit : (∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0) =
        -((Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card : ℝ) +
        ((Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card : ℝ) := by
      have hterm : ∀ b : Fin n,
          (if G.Adj a b then Real.sin (θ a - θ b) else 0) =
          -(if G.Adj a b ∧ g₀ b = g₀ a + 1 then (1 : ℝ) else 0) +
          (if G.Adj a b ∧ g₀ b = g₀ a - 1 then (1 : ℝ) else 0) := by
        intro b
        by_cases hab : G.Adj a b
        · simp only [hab, true_and, ↓reduceIte]
          have h1 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ a)
          have h2 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g₀ b)
          rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
          all_goals
            solve
            | (exfalso; apply hno_opp0 a b hab; rw [h1, h2]; decide)
            | (rw [(hcos0_same a b (by dsimp; rw [h1, h2])).2, h1, h2];
               norm_num [show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
                         show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide,
                         show (0 : Fin 4) - 1 = 3 by decide, show (1 : Fin 4) - 1 = 0 by decide,
                         show (2 : Fin 4) - 1 = 1 by decide, show (3 : Fin 4) - 1 = 2 by decide])
            | (rw [(hcos0_adj a b (by dsimp; rw [h1, h2]; decide)).2, h1, h2];
               norm_num [show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
                         show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide,
                         show (0 : Fin 4) - 1 = 3 by decide, show (1 : Fin 4) - 1 = 0 by decide,
                         show (2 : Fin 4) - 1 = 1 by decide, show (3 : Fin 4) - 1 = 2 by decide])
            | (rw [(hcos0_adj_rev a b (by dsimp; rw [h1, h2]; decide)).2, h1, h2];
               norm_num [show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
                         show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide,
                         show (0 : Fin 4) - 1 = 3 by decide, show (1 : Fin 4) - 1 = 0 by decide,
                         show (2 : Fin 4) - 1 = 1 by decide, show (3 : Fin 4) - 1 = 2 by decide])
        · simp [hab]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter]; simp
    rw [hsplit] at heq
    have hreal : ((Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card : ℝ) =
        ((Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card : ℝ) := by linarith
    exact_mod_cast hreal
  have hadj0_symm : ∀ i j : Fin 4, adjEdgeCount G g₀ i j = adjEdgeCount G g₀ j i := fun i j => by
    unfold adjEdgeCount; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hiff : (G.Adj b a ∧ g₀ b = i ∧ g₀ a = j) ↔ (G.Adj a b ∧ g₀ a = j ∧ g₀ b = i) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    simp [hiff]
  have hadj0_step : ∀ r : Fin 4, adjEdgeCount G g₀ r (r + 1) = adjEdgeCount G g₀ (r - 1) r := fun r => by
    rw [hadj0_symm (r - 1) r]; unfold adjEdgeCount
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hga : g₀ a = r
    · subst hga
      have h1 : (∑ b : Fin n, if G.Adj a b ∧ g₀ a = g₀ a ∧ g₀ b = g₀ a + 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card := by rw [← Finset.sum_filter]; simp
      have h2 : (∑ b : Fin n, if G.Adj a b ∧ g₀ a = g₀ a ∧ g₀ b = g₀ a - 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card := by rw [← Finset.sum_filter]; simp
      rw [h1, h2, htorq0 a]
    · simp [hga]
  let m_adj0 : ℕ := adjEdgeCount G g₀ 0 1
  have hadj0_all : ∀ r : Fin 4, adjEdgeCount G g₀ r (r + 1) = m_adj0 := by
    have h1 : adjEdgeCount G g₀ 1 2 = m_adj0 := by simpa [m_adj0] using hadj0_step 1
    have h2 : adjEdgeCount G g₀ 2 3 = m_adj0 := by simpa [h1] using hadj0_step 2
    have h3 : adjEdgeCount G g₀ 3 0 = m_adj0 := by simpa [h2] using hadj0_step 3
    intro r; rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have hm0_pos : 0 < m_adj0 := by
    by_contra hm0
    have hm_eq : m_adj0 = 0 := by omega
    have hno_cross : ∀ a b : Fin n, G.Adj a b → g₀ a = g₀ b := by
      intro a b hab; by_contra hne
      have hbad : ∀ r : Fin 4, ∀ x y : Fin n, G.Adj x y → g₀ x = r → g₀ y = r + 1 → False := by
        intro r x y hxy hgx hgy
        have h0 : adjEdgeCount G g₀ r (r + 1) = 0 := by rw [hadj0_all r, hm_eq]
        unfold adjEdgeCount at h0
        have hpos : 0 < ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ g₀ p = r ∧ g₀ q = r + 1 then 1 else 0 := by
          calc 0 < (if G.Adj x y ∧ g₀ x = r ∧ g₀ y = r + 1 then 1 else 0) := by simp [hxy, hgx, hgy]
            _ ≤ ∑ q : Fin n, if G.Adj x q ∧ g₀ x = r ∧ g₀ q = r + 1 then 1 else 0 :=
                Finset.single_le_sum (f := fun q => if G.Adj x q ∧ g₀ x = r ∧ g₀ q = r + 1 then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
            _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ g₀ p = r ∧ g₀ q = r + 1 then 1 else 0 :=
                Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ g₀ p = r ∧ g₀ q = r + 1 then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        omega
      have h1 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g₀ a)
      have h2 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g₀ b)
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
      all_goals
        solve
        | (exact hne (h1.trans h2.symm))
        | (exact hno_opp0 a b hab (by rw [h1, h2]; decide))
        | (exact hbad (g₀ a) a b hab rfl (by rw [h1, h2]; decide))
        | (exact hbad (g₀ b) b a hab.symm rfl (by rw [h1, h2]; decide))
    obtain ⟨a, b, hne_cos⟩ := hunsync
    have hgab : g₀ a ≠ g₀ b := fun h => hne_cos (hcos0_same a b (by simpa using h)).1
    let Na := insert a (G.neighborFinset a)
    let Nb := insert b (G.neighborFinset b)
    have hca : Na.card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hcb : Nb.card = G.degree b + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hgt : n < Na.card + Nb.card := by
      have hr : (n : ℝ) < (Na.card : ℝ) + (Nb.card : ℝ) := by
        rw [hca, hcb]; push_cast; nlinarith [hdeg a, hdeg b]
      exact_mod_cast hr
    have hle_u : (Na ∪ Nb).card ≤ n := by
      calc (Na ∪ Nb).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hne_inter : (Na ∩ Nb).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_union_add_card_inter Na Nb
      rw [hemp, Finset.card_empty, add_zero] at this; omega
    obtain ⟨c, hc⟩ := hne_inter
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
    have h1 : g₀ a = g₀ c := by
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc1
      rcases hc1 with rfl | h; exact rfl; exact hno_cross a c h
    have h2 : g₀ b = g₀ c := by
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hc2
      rcases hc2 with rfl | h; exact rfl; exact hno_cross b c h
    exact hgab (h1.trans h2.symm)
  have hB0_ne : ∀ r : Fin 4, (B0 r).Nonempty := fun r => by
    have hpos : 0 < adjEdgeCount G g₀ r (r + 1) := by rw [hadj0_all r]; exact hm0_pos
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : adjEdgeCount G g₀ r (r + 1) = 0 := by
      unfold adjEdgeCount; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have hne : g₀ a ≠ r := fun h => by
        have : a ∈ B0 r := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
        rw [hemp] at this; exact Finset.notMem_empty a this
      simp [hne]
    omega
  have hB0_sum : ∑ r : Fin 4, (B0 r).card = n := by
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4))) (t := B0) (by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hunion : Finset.univ.biUnion B0 = (Finset.univ : Finset (Fin n)) := by ext a; simp [B0]
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  have hB0_upper : ∀ r : Fin 4, ((B0 r).card : ℝ) ≤ (1 - u) * (n : ℝ) := fun r => by
    obtain ⟨a, ha⟩ := hB0_ne (r + 2)
    have hdisj : Disjoint (insert a (G.neighborFinset a)) (B0 r) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb1
      have hga : g₀ a = r + 2 := (Finset.mem_filter.mp ha).2
      have hgb : g₀ b = r := (Finset.mem_filter.mp hb2).2
      rcases hb1 with rfl | hab
      · have : r + 2 = r := hga.symm.trans hgb
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
          simp [Fin.reduceAdd] at this
      · apply hno_opp0 a b hab
        have : r = r + 2 + 2 := by
          rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;> decide
        rw [hga, hgb]; exact this
    have hcard_le : G.degree a + 1 + (B0 r).card ≤ n := by
      have h1 : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
      calc G.degree a + 1 + (B0 r).card
          = (insert a (G.neighborFinset a) ∪ B0 r).card := by rw [← h1, Finset.card_union_of_disjoint hdisj]
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hr : (G.degree a : ℝ) + 1 + ((B0 r).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
    linarith [hdeg a]
  have hB0_lower : ∀ r : Fin 4, (u - 1 / 2) * (n : ℝ) ≤ ((B0 r).card : ℝ) := fun r => by
    obtain ⟨a, ha⟩ := hB0_ne (r + 1)
    have hga : g₀ a = r + 1 := (Finset.mem_filter.mp ha).2
    -- Neighbors of `a` lie in `B0 (r+1) ∪ B0 (r+2) ∪ B0 r`, and `#(N(a) ∩ B0 r) = #(N(a) ∩ B0 (r+2))`!
    have hsub : insert a (G.neighborFinset a) ⊆
        B0 (r + 1) ∪ Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1) ∪
          Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1) := by
      intro b hb
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B0]
      rcases hb with rfl | hab
      · left; left; exact hga
      · have h1 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g₀ a)
        have h2 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g₀ b)
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
        all_goals
          solve
          | (exfalso; apply hno_opp0 a b hab; rw [h1, h2]; decide)
          | (left; left; rw [← hga, h1, h2])
          | (left; right; exact ⟨hab, by rw [h1, h2]; decide⟩)
          | (right; exact ⟨hab, by rw [h1, h2]; decide⟩)
    have hcard_ins : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_le1 : G.degree a + 1 ≤ (B0 (r + 1)).card +
        (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card +
        (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card := by
      calc G.degree a + 1 = (insert a (G.neighborFinset a)).card := hcard_ins.symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ (B0 (r + 1) ∪ Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1)).card +
            (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hle_Br : (Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1)).card ≤ (B0 r).card := by
      refine Finset.card_le_card fun b hb => ?_
      have hgb : g₀ b = g₀ a - 1 := (Finset.mem_filter.mp hb).2.2
      rw [hga, add_sub_cancel_right] at hgb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩
    have hle_tot : G.degree a + 1 ≤ (B0 (r + 1)).card + 2 * (B0 r).card := by
      have := htorq0 a; omega
    have hreal : (G.degree a : ℝ) + 1 ≤ ((B0 (r + 1)).card : ℝ) + 2 * ((B0 r).card : ℝ) := by
      exact_mod_cast hle_tot
    have hup := hB0_upper (r + 1)
    linarith [hdeg a]
  -- Step 4: Connected-component lower bound inside any corner `B0 r`:
  -- Every component `C ⊆ B0 r` has `|C| ≥ |B0 r| + |B0 (r+2)| - (1 - u) n`.
  let Comp0 : Fin 4 → Fin n → Finset (Fin n) := fun r a => Finset.univ.filter (fun b => CornerReach G g₀ r a b)
  have hComp0_sub : ∀ r : Fin 4, ∀ a ∈ B0 r, Comp0 r a ⊆ B0 r := fun r a ha b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, cornerReach_corner (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩
  have hComp0_card : ∀ r : Fin 4, ∀ a ∈ B0 r,
      ((B0 r).card : ℝ) + ((B0 (r + 2)).card : ℝ) - (1 - u) * (n : ℝ) ≤ ((Comp0 r a).card : ℝ) := by
    intro r a ha
    have hga : g₀ a = r := (Finset.mem_filter.mp ha).2
    -- `(insert a (G.neighborFinset a))` is disjoint from `(B0 r \ Comp0 r a)` and from `B0 (r + 2)`!
    have hdisj1 : Disjoint (insert a (G.neighborFinset a)) ((B0 r \ Comp0 r a) ∪ B0 (r + 2)) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb1
      rw [Finset.mem_union, Finset.mem_sdiff] at hb2
      rcases hb2 with ⟨hb_r, hb_not⟩ | hb_opp
      · rcases hb1 with rfl | hab
        · exact hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Relation.ReflTransGen.refl⟩)
        · exact hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            Relation.ReflTransGen.single ⟨hga, (Finset.mem_filter.mp hb_r).2, hab⟩⟩)
      · have hgb : g₀ b = r + 2 := (Finset.mem_filter.mp hb_opp).2
        rcases hb1 with rfl | hab
        · have : r = r + 2 := hga.symm.trans hgb
          rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
            simp [Fin.reduceAdd] at this
        · exact hno_opp0 a b hab (by rw [hga, hgb])
    have hdisj2 : Disjoint (B0 r \ Comp0 r a) (B0 (r + 2)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have e1 : g₀ b = r := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have e2 : g₀ b = r + 2 := (Finset.mem_filter.mp h2).2
      have : r = r + 2 := e1.symm.trans e2
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) r with rfl | rfl | rfl | rfl <;>
        simp [Fin.reduceAdd] at this
    have hcard_ins : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_sdiff : (B0 r \ Comp0 r a).card + (Comp0 r a).card = (B0 r).card :=
      Finset.card_sdiff_add_card_eq_card (hComp0_sub r a ha)
    have htot : G.degree a + 1 + (B0 r \ Comp0 r a).card + (B0 (r + 2)).card ≤ n := by
      calc G.degree a + 1 + (B0 r \ Comp0 r a).card + (B0 (r + 2)).card
          = (insert a (G.neighborFinset a)).card + ((B0 r \ Comp0 r a) ∪ B0 (r + 2)).card := by
              rw [hcard_ins, Finset.card_union_of_disjoint hdisj2]; omega
        _ = (insert a (G.neighborFinset a) ∪ ((B0 r \ Comp0 r a) ∪ B0 (r + 2))).card :=
              (Finset.card_union_of_disjoint hdisj1).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have htot_r : (G.degree a : ℝ) + 1 + ((B0 r).card : ℝ) - ((Comp0 r a).card : ℝ) + ((B0 (r + 2)).card : ℝ) ≤ (n : ℝ) := by
      have h1 : G.degree a + 1 + (B0 r).card + (B0 (r + 2)).card ≤ n + (Comp0 r a).card := by omega
      have h1r : (G.degree a : ℝ) + 1 + ((B0 r).card : ℝ) + ((B0 (r + 2)).card : ℝ) ≤ (n : ℝ) + ((Comp0 r a).card : ℝ) := by
        exact_mod_cast h1
      linarith
    linarith [hdeg a]
  -- Step 5: Disconnected corner implies `|B0 r| + |B0 (r+2)| ≤ (5/2 - 3u) n`, and NO corner has 3 components!
  have hdisc_sum : ∀ r : Fin 4, ∀ a₁ ∈ B0 r, ∀ a₂ ∈ B0 r, ¬CornerReach G g₀ r a₁ a₂ →
      ((B0 r).card : ℝ) + ((B0 (r + 2)).card : ℝ) ≤ (5 / 2 - 3 * u) * (n : ℝ) := by
    intro r a₁ ha₁ a₂ ha₂ hnr
    have hdisj : Disjoint (Comp0 r a₁) (Comp0 r a₂) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact hnr ((Finset.mem_filter.mp h1).2.trans (cornerReach_symm (Finset.mem_filter.mp h2).2))
    have hle : (Comp0 r a₁).card + (Comp0 r a₂).card ≤ (B0 r).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (hComp0_sub r a₁ ha₁) (hComp0_sub r a₂ ha₂))
    have hler : ((Comp0 r a₁).card : ℝ) + ((Comp0 r a₂).card : ℝ) ≤ ((B0 r).card : ℝ) := by exact_mod_cast hle
    have hc1 := hComp0_card r a₁ ha₁
    have hc2 := hComp0_card r a₂ ha₂
    have hlo := hB0_lower (r + 2)
    linarith
  have hno_three : ∀ r : Fin 4, ∀ a₁ ∈ B0 r, ∀ a₂ ∈ B0 r, ∀ a₃ ∈ B0 r,
      CornerReach G g₀ r a₁ a₂ ∨ CornerReach G g₀ r a₁ a₃ ∨ CornerReach G g₀ r a₂ a₃ := by
    intro r a₁ ha₁ a₂ ha₂ a₃ ha₃
    by_contra h
    push Not at h
    rcases h with ⟨h12, h13, h23⟩
    have hd12 : Disjoint (Comp0 r a₁) (Comp0 r a₂) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      exact h12 ((Finset.mem_filter.mp hb1).2.trans (cornerReach_symm (Finset.mem_filter.mp hb2).2))
    have hd13 : Disjoint (Comp0 r a₁) (Comp0 r a₃) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      exact h13 ((Finset.mem_filter.mp hb1).2.trans (cornerReach_symm (Finset.mem_filter.mp hb2).2))
    have hd23 : Disjoint (Comp0 r a₂) (Comp0 r a₃) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      exact h23 ((Finset.mem_filter.mp hb1).2.trans (cornerReach_symm (Finset.mem_filter.mp hb2).2))
    have hle : (Comp0 r a₁).card + (Comp0 r a₂).card + (Comp0 r a₃).card ≤ (B0 r).card := by
      have h1 := Finset.card_union_of_disjoint hd12
      have hd12_3 : Disjoint (Comp0 r a₁ ∪ Comp0 r a₂) (Comp0 r a₃) := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      have h2 := Finset.card_union_of_disjoint hd12_3
      rw [← h1, ← h2]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.union_subset (hComp0_sub r a₁ ha₁) (hComp0_sub r a₂ ha₂)) (hComp0_sub r a₃ ha₃))
    have hler : ((Comp0 r a₁).card : ℝ) + ((Comp0 r a₂).card : ℝ) + ((Comp0 r a₃).card : ℝ) ≤ ((B0 r).card : ℝ) := by
      exact_mod_cast hle
    have hc1 := hComp0_card r a₁ ha₁
    have hc2 := hComp0_card r a₂ ha₂
    have hc3 := hComp0_card r a₃ ha₃
    have hlo1 := hB0_lower r
    have hlo2 := hB0_lower (r + 2)
    nlinarith
  -- Step 6: At least one parity (even `{0, 2}` or odd `{1, 3}`) has BOTH corners connected!
  have hparity_conn :
      ((∀ a ∈ B0 1, ∀ b ∈ B0 1, CornerReach G g₀ 1 a b) ∧
       (∀ a ∈ B0 3, ∀ b ∈ B0 3, CornerReach G g₀ 3 a b)) ∨
      ((∀ a ∈ B0 0, ∀ b ∈ B0 0, CornerReach G g₀ 0 a b) ∧
       (∀ a ∈ B0 2, ∀ b ∈ B0 2, CornerReach G g₀ 2 a b)) := by
    by_contra hboth
    push Not at hboth
    have hodd_disc : ((B0 1).card : ℝ) + ((B0 3).card : ℝ) ≤ (5 / 2 - 3 * u) * (n : ℝ) := by
      by_cases h1 : ∀ a ∈ B0 1, ∀ b ∈ B0 1, CornerReach G g₀ 1 a b
      · obtain ⟨a, ha, b, hb, hnr⟩ := hboth.1 h1
        have h := hdisc_sum 3 a ha b hb hnr
        have h32 : (3 : Fin 4) + 2 = 1 := by decide
        rw [h32] at h; linarith
      · push Not at h1; obtain ⟨a, ha, b, hb, hnr⟩ := h1
        have h := hdisc_sum 1 a ha b hb hnr
        have h12 : (1 : Fin 4) + 2 = 3 := by decide
        rw [h12] at h; linarith
    have heven_disc : ((B0 0).card : ℝ) + ((B0 2).card : ℝ) ≤ (5 / 2 - 3 * u) * (n : ℝ) := by
      by_cases h0 : ∀ a ∈ B0 0, ∀ b ∈ B0 0, CornerReach G g₀ 0 a b
      · obtain ⟨a, ha, b, hb, hnr⟩ := hboth.2 h0
        have h := hdisc_sum 2 a ha b hb hnr
        have h22 : (2 : Fin 4) + 2 = 0 := by decide
        rw [h22] at h; linarith
      · push Not at h0; obtain ⟨a, ha, b, hb, hnr⟩ := h0
        have h := hdisc_sum 0 a ha b hb hnr
        have h02 : (0 : Fin 4) + 2 = 2 := by decide
        rw [h02] at h; linarith
    have hsum_r : ((B0 0).card : ℝ) + ((B0 1).card : ℝ) + ((B0 2).card : ℝ) + ((B0 3).card : ℝ) = (n : ℝ) := by
      have h := hB0_sum; rw [Fin.sum_univ_four] at h; exact_mod_cast h
    nlinarith
  -- Step 7: Choose `shift ∈ {0, 1}` so that for `g a = g₀ a + shift`, BOTH `B 1` and `B 3` are connected!
  let shift : Fin 4 := if
      (∀ a ∈ B0 1, ∀ b ∈ B0 1, CornerReach G g₀ 1 a b) ∧
      (∀ a ∈ B0 3, ∀ b ∈ B0 3, CornerReach G g₀ 3 a b)
    then 0 else 1
  let g : Fin n → Fin 4 := fun a => g₀ a + shift
  let B : Fin 4 → Finset (Fin n) := fun r => Finset.univ.filter (fun a => g a = r)
  obtain ⟨hcos_same, hcos_opp, hcos_adj, hcos_adj_rev⟩ := htrig_shift shift
  change ∀ a b, g a = g b → Real.cos (θ a - θ b) = 1 ∧ Real.sin (θ a - θ b) = 0 at hcos_same
  change ∀ a b, g b = g a + 2 → Real.cos (θ a - θ b) = -1 ∧ Real.sin (θ a - θ b) = 0 at hcos_opp
  change ∀ a b, g b = g a + 1 → Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = -1 at hcos_adj
  change ∀ a b, g a = g b + 1 → Real.cos (θ a - θ b) = 0 ∧ Real.sin (θ a - θ b) = 1 at hcos_adj_rev
  have hB_eq : ∀ r : Fin 4, B r = B0 (r - shift) := fun r => by
    ext a; simp only [B, B0, g, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hreach_shift : ∀ r : Fin 4, ∀ a b : Fin n,
      CornerReach G g r a b ↔ CornerReach G g₀ (r - shift) a b := fun r a b => by
    have hpred : (fun x y => g x = r ∧ g y = r ∧ G.Adj x y) =
        (fun x y => g₀ x = r - shift ∧ g₀ y = r - shift ∧ G.Adj x y) := by
      ext x y
      have h1 : g x = r ↔ g₀ x = r - shift := ⟨fun h => by rw [← h]; simp [g], fun h => by simp [g, h]⟩
      have h2 : g y = r ↔ g₀ y = r - shift := ⟨fun h => by rw [← h]; simp [g], fun h => by simp [g, h]⟩
      rw [h1, h2]
    unfold CornerReach; rw [hpred]
  have hno_opp : ∀ a b : Fin n, G.Adj a b → g b ≠ g a + 2 := fun a b hab hopp => by
    apply hno_opp0 a b hab
    have : g₀ b + shift = g₀ a + 2 + shift := by
      calc g₀ b + shift = g b := rfl
        _ = g a + 2 := hopp
        _ = g₀ a + shift + 2 := rfl
        _ = g₀ a + 2 + shift := by abel
    exact add_right_cancel this
  have hB_ne : ∀ r : Fin 4, (B r).Nonempty := fun r => by rw [hB_eq]; exact hB0_ne _
  have hB_upper : ∀ r : Fin 4, ((B r).card : ℝ) ≤ (1 - u) * (n : ℝ) := fun r => by rw [hB_eq]; exact hB0_upper _
  have hB1_conn : ∀ a ∈ B 1, ∀ b ∈ B 1, CornerReach G g 1 a b := by
    intro a ha b hb; rw [hreach_shift]
    by_cases h13 : (∀ a ∈ B0 1, ∀ b ∈ B0 1, CornerReach G g₀ 1 a b) ∧
        (∀ a ∈ B0 3, ∀ b ∈ B0 3, CornerReach G g₀ 3 a b)
    · have hs0 : shift = 0 := if_pos h13
      have ha' : a ∈ B0 1 := by rw [hB_eq, hs0, sub_zero] at ha; exact ha
      have hb' : b ∈ B0 1 := by rw [hB_eq, hs0, sub_zero] at hb; exact hb
      rw [hs0, sub_zero]; exact h13.1 a ha' b hb'
    · have hs1 : shift = 1 := if_neg h13
      have h02 := hparity_conn.resolve_left h13
      have ha' : a ∈ B0 0 := by rw [hB_eq, hs1, sub_self] at ha; exact ha
      have hb' : b ∈ B0 0 := by rw [hB_eq, hs1, sub_self] at hb; exact hb
      rw [hs1, sub_self]; exact h02.1 a ha' b hb'
  have hB3_conn : ∀ a ∈ B 3, ∀ b ∈ B 3, CornerReach G g 3 a b := by
    intro a ha b hb; rw [hreach_shift]
    by_cases h13 : (∀ a ∈ B0 1, ∀ b ∈ B0 1, CornerReach G g₀ 1 a b) ∧
        (∀ a ∈ B0 3, ∀ b ∈ B0 3, CornerReach G g₀ 3 a b)
    · have hs0 : shift = 0 := if_pos h13
      have ha' : a ∈ B0 3 := by rw [hB_eq, hs0, sub_zero] at ha; exact ha
      have hb' : b ∈ B0 3 := by rw [hB_eq, hs0, sub_zero] at hb; exact hb
      rw [hs0, sub_zero]; exact h13.2 a ha' b hb'
    · have hs1 : shift = 1 := if_neg h13
      have h02 := hparity_conn.resolve_left h13
      have h31 : (3 : Fin 4) - 1 = 2 := by decide
      have ha' : a ∈ B0 2 := by rw [hB_eq, hs1, h31] at ha; exact ha
      have hb' : b ∈ B0 2 := by rw [hB_eq, hs1, h31] at hb; exact hb
      rw [hs1, h31]; exact h02.2 a ha' b hb'
  have hno_three_g : ∀ r : Fin 4, ∀ a₁ ∈ B r, ∀ a₂ ∈ B r, ∀ a₃ ∈ B r,
      CornerReach G g r a₁ a₂ ∨ CornerReach G g r a₁ a₃ ∨ CornerReach G g r a₂ a₃ := by
    intro r a₁ ha₁ a₂ ha₂ a₃ ha₃
    rw [hB_eq] at ha₁ ha₂ ha₃
    rw [hreach_shift, hreach_shift, hreach_shift]
    exact hno_three (r - shift) a₁ ha₁ a₂ ha₂ a₃ ha₃
  -- Helper: split any corner `B r` into `k ∈ {1, 2}` connected components with explicit representatives!
  have hsplit_corner : ∀ r : Fin 4,
      ∃ (k : ℕ) (rep : Fin k → Fin n),
        (1 ≤ k ∧ k ≤ 2) ∧
        (∀ i : Fin k, rep i ∈ B r) ∧
        (∀ i j : Fin k, i ≠ j → ¬CornerReach G g r (rep i) (rep j)) ∧
        (∀ a ∈ B r, ∃ i : Fin k, CornerReach G g r (rep i) a) := by
    intro r
    obtain ⟨a₁, ha₁⟩ := hB_ne r
    by_cases hconn : ∀ b ∈ B r, CornerReach G g r a₁ b
    · refine ⟨1, fun _ => a₁, ⟨le_rfl, by omega⟩, fun _ => ha₁,
        fun i j hij => absurd (Subsingleton.elim i j) hij, fun a ha => ⟨⟨0, by omega⟩, hconn a ha⟩⟩
    · push Not at hconn
      obtain ⟨a₂, ha₂, hnr⟩ := hconn
      refine ⟨2, fun i => if i.val = 0 then a₁ else a₂, ⟨by omega, le_rfl⟩,
        fun i => by dsimp; split_ifs; exact ha₁; exact ha₂,
        fun i j hij => ?_, fun a ha => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hnr
        · exact fun h => hnr (cornerReach_symm h)
        · exact absurd rfl hij
      · rcases hno_three_g r a₁ ha₁ a₂ ha₂ a ha with h12 | h1a | h2a
        · exact absurd h12 hnr
        · exact ⟨⟨0, by omega⟩, by simpa using h1a⟩
        · exact ⟨⟨1, by omega⟩, by simpa using h2a⟩
  obtain ⟨k₀, rep0, hk₀, hrep0_mem, hrep0_disj, hrep0_cov⟩ := hsplit_corner 0
  obtain ⟨k₂, rep2, hk₂, hrep2_mem, hrep2_disj, hrep2_cov⟩ := hsplit_corner 2
  -- Step 8: Define `compOf : Fin n → Fin (2 + k₀ + k₂)`!
  let compOf : Fin n → Fin (2 + k₀ + k₂) := fun a =>
    if h1 : g a = 1 then ⟨0, by omega⟩
    else if h3 : g a = 3 then ⟨1, by omega⟩
    else if h0 : g a = 0 then
      let α := (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose
      ⟨2 + α.val, by omega⟩
    else
      have h2 : g a = 2 := by
        have h4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g a)
        rcases h4 with h | h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
        · exact absurd h h3
      let β := (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)).choose
      ⟨2 + k₀ + β.val, by omega⟩
  -- Characterize the fibers of `compOf` cleanly!
  have hcomp_0 : ∀ a : Fin n, compOf a = ⟨0, by omega⟩ ↔ g a = 1 := fun a => by
    unfold compOf; split_ifs with h1 h3 h0
    · simp [h1]
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h1
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h1
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h1
  have hcomp_1 : ∀ a : Fin n, compOf a = ⟨1, by omega⟩ ↔ g a = 3 := fun a => by
    unfold compOf; split_ifs with h1 h3 h0
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; rw [h] at h1; exact absurd h1 (by decide)
    · simp [h3]
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h3
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h3
  have hcomp_0α : ∀ (a : Fin n) (α : Fin k₀),
      compOf a = ⟨2 + α.val, by omega⟩ ↔ g a = 0 ∧ CornerReach G g 0 (rep0 α) a := fun a α => by
    unfold compOf; split_ifs with h1 h3 h0
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; rw [h] at h1; exact absurd h1 (by decide)
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; rw [h] at h3; exact absurd h3 (by decide)
    · constructor
      · intro h
        have hαeq : (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose = α := by
          ext; have := congr_arg Fin.val h; dsimp at this; omega
        refine ⟨h0, ?_⟩
        rw [← hαeq]
        exact (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose_spec
      · intro ⟨_, hreach⟩
        have hch := (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose_spec
        have hαeq : (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose = α := by
          by_contra hne
          exact hrep0_disj _ α hne (hch.trans (cornerReach_symm hreach))
        ext; dsimp; rw [hαeq]
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; exact absurd h h0
  have hcomp_2β : ∀ (a : Fin n) (β : Fin k₂),
      compOf a = ⟨2 + k₀ + β.val, by omega⟩ ↔ g a = 2 ∧ CornerReach G g 2 (rep2 β) a := fun a β => by
    unfold compOf; split_ifs with h1 h3 h0
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; rw [h] at h1; exact absurd h1 (by decide)
    · constructor
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; rw [h] at h3; exact absurd h3 (by decide)
    · constructor
      · intro h
        have hlt := (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)).choose.isLt
        have := congr_arg Fin.val h; dsimp at this; omega
      · intro ⟨h, _⟩; rw [h] at h0; exact absurd h0 (by decide)
    · have h2 : g a = 2 := by
        have h4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g a)
        rcases h4 with h | h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
        · exact absurd h h3
      constructor
      · intro h
        have hβeq : (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)).choose = β := by
          ext; have := congr_arg Fin.val h; dsimp at this; omega
        refine ⟨h2, ?_⟩
        rw [← hβeq]
        exact (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)).choose_spec
      · intro ⟨_, hreach⟩
        have hch := (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)).choose_spec
        have hβeq : (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)).choose = β := by
          by_contra hne
          exact hrep2_disj _ β hne (hch.trans (cornerReach_symm hreach))
        ext; dsimp; rw [hβeq]
  -- Surjectivity of `compOf` and `2 + k₀ + k₂ ≤ n`:
  have hsurj : ∀ c : Fin (2 + k₀ + k₂), ∃ a : Fin n, compOf a = c := fun c => by
    rcases c with ⟨cv, hcv⟩
    by_cases hc0 : cv = 0
    · obtain ⟨a, ha⟩ := hB_ne 1
      refine ⟨a, ?_⟩
      have h0 : (⟨cv, hcv⟩ : Fin (2 + k₀ + k₂)) = ⟨0, by omega⟩ := by ext; exact hc0
      rw [h0, hcomp_0]; exact (Finset.mem_filter.mp ha).2
    · by_cases hc1 : cv = 1
      · obtain ⟨a, ha⟩ := hB_ne 3
        refine ⟨a, ?_⟩
        have h1 : (⟨cv, hcv⟩ : Fin (2 + k₀ + k₂)) = ⟨1, by omega⟩ := by ext; exact hc1
        rw [h1, hcomp_1]; exact (Finset.mem_filter.mp ha).2
      · by_cases hcα : cv < 2 + k₀
        · let α : Fin k₀ := ⟨cv - 2, by omega⟩
          refine ⟨rep0 α, ?_⟩
          have heq : (⟨cv, hcv⟩ : Fin (2 + k₀ + k₂)) = ⟨2 + α.val, by omega⟩ := by ext; dsimp [α]; omega
          rw [heq, hcomp_0α]
          exact ⟨(Finset.mem_filter.mp (hrep0_mem α)).2, Relation.ReflTransGen.refl⟩
        · let β : Fin k₂ := ⟨cv - 2 - k₀, by omega⟩
          refine ⟨rep2 β, ?_⟩
          have heq : (⟨cv, hcv⟩ : Fin (2 + k₀ + k₂)) = ⟨2 + k₀ + β.val, by omega⟩ := by ext; dsimp [β]; omega
          rw [heq, hcomp_2β]
          exact ⟨(Finset.mem_filter.mp (hrep2_mem β)).2, Relation.ReflTransGen.refl⟩
  have hn_ge : 2 + k₀ + k₂ ≤ n := by
    have hcard := Fintype.card_le_of_surjective compOf hsurj
    simpa only [Fintype.card_fin] using hcard
  -- Same component ↔ same corner AND `CornerReach`!
  have hcomp_same_corner : ∀ a b : Fin n, compOf a = compOf b → g a = g b := fun a b h => by
    rcases hc : compOf a with ⟨cv, hcv⟩
    have hb : compOf b = ⟨cv, hcv⟩ := h.symm.trans hc
    by_cases h0 : cv = 0
    · have ha' : compOf a = ⟨0, by omega⟩ := hc.trans (by ext; exact h0)
      have hb' : compOf b = ⟨0, by omega⟩ := hb.trans (by ext; exact h0)
      rw [(hcomp_0 a).mp ha', (hcomp_0 b).mp hb']
    · by_cases h1 : cv = 1
      · have ha' : compOf a = ⟨1, by omega⟩ := hc.trans (by ext; exact h1)
        have hb' : compOf b = ⟨1, by omega⟩ := hb.trans (by ext; exact h1)
        rw [(hcomp_1 a).mp ha', (hcomp_1 b).mp hb']
      · by_cases hα : cv < 2 + k₀
        · let α : Fin k₀ := ⟨cv - 2, by omega⟩
          have ha' : compOf a = ⟨2 + α.val, by omega⟩ := hc.trans (by ext; dsimp [α]; omega)
          have hb' : compOf b = ⟨2 + α.val, by omega⟩ := hb.trans (by ext; dsimp [α]; omega)
          rw [((hcomp_0α a α).mp ha').1, ((hcomp_0α b α).mp hb').1]
        · let β : Fin k₂ := ⟨cv - 2 - k₀, by omega⟩
          have ha' : compOf a = ⟨2 + k₀ + β.val, by omega⟩ := hc.trans (by ext; dsimp [β]; omega)
          have hb' : compOf b = ⟨2 + k₀ + β.val, by omega⟩ := hb.trans (by ext; dsimp [β]; omega)
          rw [((hcomp_2β a β).mp ha').1, ((hcomp_2β b β).mp hb').1]
  have hcomp_edge_same : ∀ a b : Fin n, G.Adj a b → g a = g b → compOf a = compOf b := fun a b hab hgab => by
    have h4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g a)
    rcases h4 with h0 | h1 | h2 | h3
    · have ha := (hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩))
      let α := ha.choose
      have ha_c : compOf a = ⟨2 + α.val, by omega⟩ := (hcomp_0α a α).mpr ⟨h0, ha.choose_spec⟩
      have hb_c : compOf b = ⟨2 + α.val, by omega⟩ := (hcomp_0α b α).mpr
        ⟨hgab.symm.trans h0, ha.choose_spec.tail ⟨h0, hgab.symm.trans h0, hab⟩⟩
      exact ha_c.trans hb_c.symm
    · exact ((hcomp_0 a).mpr h1).trans ((hcomp_0 b).mpr (hgab.symm.trans h1)).symm
    · have ha := (hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩))
      let β := ha.choose
      have ha_c : compOf a = ⟨2 + k₀ + β.val, by omega⟩ := (hcomp_2β a β).mpr ⟨h2, ha.choose_spec⟩
      have hb_c : compOf b = ⟨2 + k₀ + β.val, by omega⟩ := (hcomp_2β b β).mpr
        ⟨hgab.symm.trans h2, ha.choose_spec.tail ⟨h2, hgab.symm.trans h2, hab⟩⟩
      exact ha_c.trans hb_c.symm
    · exact ((hcomp_1 a).mpr h3).trans ((hcomp_1 b).mpr (hgab.symm.trans h3)).symm
  have hcomp_reach : ∀ a b : Fin n, compOf a = compOf b → CornerReach G g (g a) a b := fun a b h => by
    rcases hc : compOf a with ⟨cv, hcv⟩
    have hb : compOf b = ⟨cv, hcv⟩ := h.symm.trans hc
    by_cases h0 : cv = 0
    · have ha' := (hcomp_0 a).mp (hc.trans (by ext; exact h0))
      have hb' := (hcomp_0 b).mp (hb.trans (by ext; exact h0))
      rw [ha']; exact hB1_conn a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'⟩)
        b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩)
    · by_cases h1 : cv = 1
      · have ha' := (hcomp_1 a).mp (hc.trans (by ext; exact h1))
        have hb' := (hcomp_1 b).mp (hb.trans (by ext; exact h1))
        rw [ha']; exact hB3_conn a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'⟩)
          b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩)
      · by_cases hα : cv < 2 + k₀
        · let α : Fin k₀ := ⟨cv - 2, by omega⟩
          have ha' := (hcomp_0α a α).mp (hc.trans (by ext; dsimp [α]; omega))
          have hb' := (hcomp_0α b α).mp (hb.trans (by ext; dsimp [α]; omega))
          rw [ha'.1]; exact (cornerReach_symm ha'.2).trans hb'.2
        · let β : Fin k₂ := ⟨cv - 2 - k₀, by omega⟩
          have ha' := (hcomp_2β a β).mp (hc.trans (by ext; dsimp [β]; omega))
          have hb' := (hcomp_2β b β).mp (hb.trans (by ext; dsimp [β]; omega))
          rw [ha'.1]; exact (cornerReach_symm ha'.2).trans hb'.2
  -- Step 9: Component edge counts `m0 α > 0`, `m2 β > 0`, balance to `B 1` and `B 3`, and equal sums!
  let eComp : Fin (2 + k₀ + k₂) → Fin 4 → ℕ := fun c r =>
    ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ compOf a = c ∧ g b = r then 1 else 0
  let m0 : Fin k₀ → ℕ := fun α => eComp ⟨2 + α.val, by omega⟩ 1
  let m2 : Fin k₂ → ℕ := fun β => eComp ⟨2 + k₀ + β.val, by omega⟩ 1
  have htorq_g : ∀ a : Fin n,
      (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card =
      (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
    intro a
    have h := htorq0 a
    have h1 : Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1) =
        Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a + 1) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      have hiff : g₀ b + shift = g₀ a + shift + 1 ↔ g₀ b = g₀ a + 1 := by
        constructor
        · intro heq; exact add_right_cancel (by rw [heq, add_right_comm])
        · intro heq; rw [heq, add_right_comm]
      rw [hiff]
    have h2 : Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1) =
        Finset.univ.filter (fun b => G.Adj a b ∧ g₀ b = g₀ a - 1) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      have hiff : g₀ b + shift = g₀ a + shift - 1 ↔ g₀ b = g₀ a - 1 := by
        constructor
        · intro heq; exact add_right_cancel (by rw [heq, sub_eq_add_neg, sub_eq_add_neg, add_right_comm])
        · intro heq; rw [heq, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
      rw [hiff]
    rw [h1, h2, h]
  have hm0_bal : ∀ α : Fin k₀, eComp ⟨2 + α.val, by omega⟩ 3 = m0 α := fun α => by
    dsimp only [m0, eComp]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : compOf a = ⟨2 + α.val, by omega⟩
    · have hga : g a = 0 := ((hcomp_0α a α).mp ha).1
      have h1 : (∑ b : Fin n, if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
        rw [← Finset.sum_filter]; simp [ha, hga, show (0 : Fin 4) - 1 = 3 by decide]
      have h2 : (∑ b : Fin n, if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card := by
        rw [← Finset.sum_filter]; simp [ha, hga]
      rw [h1, h2, htorq_g a]
    · simp [ha]
  have hm2_bal : ∀ β : Fin k₂, eComp ⟨2 + k₀ + β.val, by omega⟩ 3 = m2 β := fun β => by
    dsimp only [m2, eComp]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : compOf a = ⟨2 + k₀ + β.val, by omega⟩
    · have hga : g a = 2 := ((hcomp_2β a β).mp ha).1
      have h1 : (∑ b : Fin n, if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card := by
        rw [← Finset.sum_filter]; simp [ha, hga, show (2 : Fin 4) + 1 = 3 by decide]
      have h2 : (∑ b : Fin n, if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
        rw [← Finset.sum_filter]; simp [ha, hga, show (2 : Fin 4) - 1 = 1 by decide]
      rw [h1, h2, htorq_g a]
    · simp [ha]
  have hm0_pos' : ∀ α : Fin k₀, 0 < m0 α := fun α => by
    -- Pick `a = rep0 α ∈ B 0`. If `m0 α = 0`, `a` has NO neighbors in `B 1 ∪ B 3`, so `deg a + 1 ≤ |B 0| ≤ (1 - u) n`!
    by_contra hle; have h0 : m0 α = 0 := by omega
    have h0' : eComp ⟨2 + α.val, by omega⟩ 3 = 0 := by rw [hm0_bal α, h0]
    let a := rep0 α
    have ha_comp : compOf a = ⟨2 + α.val, by omega⟩ :=
      (hcomp_0α a α).mpr ⟨(Finset.mem_filter.mp (hrep0_mem α)).2, Relation.ReflTransGen.refl⟩
    have hga : g a = 0 := (Finset.mem_filter.mp (hrep0_mem α)).2
    have hsub : insert a (G.neighborFinset a) ⊆ B 0 := by
      intro b hb
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb
      rcases hb with rfl | hab
      · exact hrep0_mem α
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        have h4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g b)
        rcases h4 with hgb | hgb | hgb | hgb
        · exact hgb
        · exfalso
          have hpos : 0 < m0 α := by
            dsimp only [m0, eComp]
            calc 0 < (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then 1 else 0) := by
                  simp [hab, ha_comp, hgb]
              _ ≤ ∑ q : Fin n, if G.Adj a q ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g q = 1 then 1 else 0 :=
                  Finset.single_le_sum (f := fun q => if G.Adj a q ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g q = 1 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + α.val, by omega⟩ ∧ g q = 1 then 1 else 0 :=
                  Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + α.val, by omega⟩ ∧ g q = 1 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · exfalso
          have hpos : 0 < eComp ⟨2 + α.val, by omega⟩ 3 := by
            dsimp only [eComp]
            calc 0 < (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then 1 else 0) := by
                  simp [hab, ha_comp, hgb]
              _ ≤ ∑ q : Fin n, if G.Adj a q ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g q = 3 then 1 else 0 :=
                  Finset.single_le_sum (f := fun q => if G.Adj a q ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g q = 3 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + α.val, by omega⟩ ∧ g q = 3 then 1 else 0 :=
                  Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + α.val, by omega⟩ ∧ g q = 3 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
    have hcard : G.degree a + 1 ≤ (B 0).card := by
      have h1 : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
      rw [← h1]; exact Finset.card_le_card hsub
    have hreal : (G.degree a : ℝ) + 1 ≤ ((B 0).card : ℝ) := by exact_mod_cast hcard
    nlinarith [hdeg a, hB_upper 0]
  have hm2_pos' : ∀ β : Fin k₂, 0 < m2 β := fun β => by
    by_contra hle; have h0 : m2 β = 0 := by omega
    have h0' : eComp ⟨2 + k₀ + β.val, by omega⟩ 3 = 0 := by rw [hm2_bal β, h0]
    let a := rep2 β
    have ha_comp : compOf a = ⟨2 + k₀ + β.val, by omega⟩ :=
      (hcomp_2β a β).mpr ⟨(Finset.mem_filter.mp (hrep2_mem β)).2, Relation.ReflTransGen.refl⟩
    have hga : g a = 2 := (Finset.mem_filter.mp (hrep2_mem β)).2
    have hsub : insert a (G.neighborFinset a) ⊆ B 2 := by
      intro b hb
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hb
      rcases hb with rfl | hab
      · exact hrep2_mem β
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        have h4 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g b)
        rcases h4 with hgb | hgb | hgb | hgb
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · exfalso
          have hpos : 0 < m2 β := by
            dsimp only [m2, eComp]
            calc 0 < (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then 1 else 0) := by
                  simp [hab, ha_comp, hgb]
              _ ≤ ∑ q : Fin n, if G.Adj a q ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 1 then 1 else 0 :=
                  Finset.single_le_sum (f := fun q => if G.Adj a q ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 1 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 1 then 1 else 0 :=
                  Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 1 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
        · exact hgb
        · exfalso
          have hpos : 0 < eComp ⟨2 + k₀ + β.val, by omega⟩ 3 := by
            dsimp only [eComp]
            calc 0 < (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then 1 else 0) := by
                  simp [hab, ha_comp, hgb]
              _ ≤ ∑ q : Fin n, if G.Adj a q ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 3 then 1 else 0 :=
                  Finset.single_le_sum (f := fun q => if G.Adj a q ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 3 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              _ ≤ ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 3 then 1 else 0 :=
                  Finset.single_le_sum (f := fun p => ∑ q : Fin n, if G.Adj p q ∧ compOf p = ⟨2 + k₀ + β.val, by omega⟩ ∧ g q = 3 then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
    have hcard : G.degree a + 1 ≤ (B 2).card := by
      have h1 : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), SimpleGraph.card_neighborFinset_eq_degree]
      rw [← h1]; exact Finset.card_le_card hsub
    have hreal : (G.degree a : ℝ) + 1 ≤ ((B 2).card : ℝ) := by exact_mod_cast hcard
    nlinarith [hdeg a, hB_upper 2]
  have hm_sum_eq : ∑ α : Fin k₀, m0 α = ∑ β : Fin k₂, m2 β := by
    have hsum0 : ∑ α : Fin k₀, m0 α = adjEdgeCount G g 0 1 := by
      dsimp only [m0, eComp]; unfold adjEdgeCount
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab1 : G.Adj a b ∧ g b = 1
      · by_cases ha0 : g a = 0
        · obtain ⟨α, hα⟩ := hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩)
          have hca : compOf a = ⟨2 + α.val, by omega⟩ := (hcomp_0α a α).mpr ⟨ha0, hα⟩
          rw [Finset.sum_eq_single α]
          · simp [hab1.1, hab1.2, ha0, hca]
          · intro α' _ hne
            have hne' : compOf a ≠ ⟨2 + α'.val, by omega⟩ := by
              rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ α) h
        · simp only [hab1.1, hab1.2, ha0, and_false, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun α _ => ?_
          have hne : compOf a ≠ ⟨2 + α.val, by omega⟩ := fun h => ha0 ((hcomp_0α a α).mp h).1
          simp [hne]
      · simp only [not_and] at hab1
        by_cases hab : G.Adj a b
        · have hb1 := hab1 hab; simp [hab, hb1]
        · simp [hab]
    have hsum2 : ∑ β : Fin k₂, m2 β = adjEdgeCount G g 2 1 := by
      dsimp only [m2, eComp]; unfold adjEdgeCount
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab1 : G.Adj a b ∧ g b = 1
      · by_cases ha2 : g a = 2
        · obtain ⟨β, hβ⟩ := hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha2⟩)
          have hca : compOf a = ⟨2 + k₀ + β.val, by omega⟩ := (hcomp_2β a β).mpr ⟨ha2, hβ⟩
          rw [Finset.sum_eq_single β]
          · simp [hab1.1, hab1.2, ha2, hca]
          · intro β' _ hne
            have hne' : compOf a ≠ ⟨2 + k₀ + β'.val, by omega⟩ := by
              rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ β) h
        · simp only [hab1.1, hab1.2, ha2, and_false, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun β _ => ?_
          have hne : compOf a ≠ ⟨2 + k₀ + β.val, by omega⟩ := fun h => ha2 ((hcomp_2β a β).mp h).1
          simp [hne]
      · simp only [not_and] at hab1
        by_cases hab : G.Adj a b
        · have hb1 := hab1 hab; simp [hab, hb1]
        · simp [hab]
    rw [hsum0, hsum2]
    -- Both equal `adjEdgeCount G g 1 2` = `adjEdgeCount G g 0 1` by vertex torque on `B 1`!
    have h12 : adjEdgeCount G g 2 1 = adjEdgeCount G g 1 2 := by
      unfold adjEdgeCount; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hiff : (G.Adj b a ∧ g b = 2 ∧ g a = 1) ↔ (G.Adj a b ∧ g a = 1 ∧ g b = 2) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      simp [hiff]
    have h01 : adjEdgeCount G g 0 1 = adjEdgeCount G g 1 0 := by
      unfold adjEdgeCount; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hiff : (G.Adj b a ∧ g b = 0 ∧ g a = 1) ↔ (G.Adj a b ∧ g a = 1 ∧ g b = 0) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      simp [hiff]
    rw [h12, h01]; unfold adjEdgeCount
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : g a = 1
    · have h1 : (∑ b : Fin n, if G.Adj a b ∧ g a = 1 ∧ g b = 0 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a - 1)).card := by
        rw [← Finset.sum_filter]; simp [ha]
      have h2 : (∑ b : Fin n, if G.Adj a b ∧ g a = 1 ∧ g b = 2 then 1 else 0) =
          (Finset.univ.filter (fun b => G.Adj a b ∧ g b = g a + 1)).card := by
        rw [← Finset.sum_filter]; simp [ha, show (1 : Fin 4) + 1 = 2 by decide]
      rw [h1, h2, htorq_g a]
    · simp [ha]
  -- Step 10: Exact Hessian formula, kernel, and compactness proof of `λ_perp > 0`!
  have hhess_eq : ∀ v : Fin n → ℝ,
      kuramotoHessianQuad G θ v =
        (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          if G.Adj a b ∧ compOf a = compOf b then (v a - v b) ^ 2 else 0 := fun v => by
    unfold kuramotoHessianQuad; congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : G.Adj a b
    · by_cases hgab : g a = g b
      · have hcab := hcomp_edge_same a b hab hgab
        simp only [hab, hcab, and_self, ↓reduceIte, (hcos_same a b hgab).1, one_mul]
      · have hne : compOf a ≠ compOf b := fun h => hgab (hcomp_same_corner a b h)
        simp only [hab, hne, and_false, ↓reduceIte]
        have h1 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g a)
        have h2 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (g b)
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
        all_goals
          solve
          | (exfalso; exact hgab (h1.trans h2.symm))
          | (exfalso; exact hno_opp a b hab (by rw [h1, h2]; decide))
          | (rw [(hcos_adj a b (by rw [h1, h2]; decide)).1, zero_mul])
          | (rw [(hcos_adj_rev a b (by rw [h1, h2]; decide)).1, zero_mul])
    · simp [hab]
  have hker : ∀ v : Fin n → ℝ, (∀ a b : Fin n, compOf a = compOf b → v a = v b) →
      kuramotoHessianQuad G θ v = 0 := fun v hconst => by
    rw [hhess_eq]
    have h0 : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ compOf a = compOf b then (v a - v b) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        split_ifs with h
        · rw [hconst a b h.2, sub_self, zero_pow (by norm_num)]
        · rfl
    rw [h0, mul_zero]
  have hgap_ex : ∃ lam_perp > 0, ∀ v : Fin n → ℝ,
      (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
      lam_perp * ∑ a : Fin n, (v a) ^ 2 ≤ kuramotoHessianQuad G θ v := by
    -- Positive definiteness on `W^⊥`: if `kuramotoHessianQuad G θ v = 0` and all component sums are 0, then `v = 0`!
    have hpd : ∀ v : Fin n → ℝ,
        (∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0) →
        kuramotoHessianQuad G θ v = 0 → v = 0 := by
      intro v hsum0 hq0
      rw [hhess_eq] at hq0
      have htot0 : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj a b ∧ compOf a = compOf b then (v a - v b) ^ 2 else 0) = 0 := by linarith
      have hedge_eq : ∀ a b : Fin n, G.Adj a b → g a = g b → v a = v b := fun a b hab hgab => by
        have hcab := hcomp_edge_same a b hab hgab
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Finset.sum_nonneg fun q _ => by split_ifs <;> positivity)).mp
          htot0 a (Finset.mem_univ a)
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by split_ifs <;> positivity)).mp
          ha0 b (Finset.mem_univ b)
        simp only [hab, hcab, and_self, ↓reduceIte] at hb0
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb0)
      have hcomp_eq : ∀ a b : Fin n, compOf a = compOf b → v a = v b := fun a b h => by
        have hr := hcomp_reach a b h
        clear h
        induction hr with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hedge_eq _ _ hstep.2.2 (hstep.1.trans hstep.2.1.symm))
      ext a
      have hc := hsum0 (compOf a)
      have hconst_sum : ∑ b ∈ Finset.univ.filter (fun b => compOf b = compOf a), v b =
          ((Finset.univ.filter (fun b => compOf b = compOf a)).card : ℝ) * v a := by
        have h1 : ∑ b ∈ Finset.univ.filter (fun b => compOf b = compOf a), v b =
            ∑ _b ∈ Finset.univ.filter (fun b => compOf b = compOf a), v a :=
          Finset.sum_congr rfl fun b hb => hcomp_eq b a (Finset.mem_filter.mp hb).2
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst_sum] at hc
      have hcard_pos : (0 : ℝ) < ((Finset.univ.filter (fun b => compOf b = compOf a)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩)
      exact (mul_eq_zero.mp hc).resolve_left (ne_of_gt hcard_pos)
    -- Compactness on unit sphere `K = { v | ∑ (v a)^2 = 1 ∧ ∀ c, ∑_{a ∈ C_c} v a = 0 }`!
    let K : Set (Fin n → ℝ) := { v | (∑ a : Fin n, (v a) ^ 2 = 1) ∧
      ∀ c : Fin (2 + k₀ + k₂), ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0 }
    have hK_closed : IsClosed K := by
      have h1 : IsClosed { v : Fin n → ℝ | ∑ a : Fin n, (v a) ^ 2 = 1 } :=
        isClosed_eq (continuous_finset_sum _ fun a _ => (continuous_apply a).pow 2) continuous_const
      have h2 : IsClosed { v : Fin n → ℝ | ∀ c : Fin (2 + k₀ + k₂),
          ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0 } := by
        have : { v : Fin n → ℝ | ∀ c : Fin (2 + k₀ + k₂),
            ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0 } =
            ⋂ c : Fin (2 + k₀ + k₂), { v : Fin n → ℝ |
              ∑ a ∈ Finset.univ.filter (fun a => compOf a = c), v a = 0 } := by ext v; simp
        rw [this]
        exact isClosed_iInter fun c =>
          isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const
      exact h1.inter h2
    have hK_sub : K ⊆ Metric.closedBall 0 1 := fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro a
      have hsq : (v a) ^ 2 ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun b => (v b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        linarith [hv.1]
      rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hK_closed hK_sub
    have hQ_cont : Continuous (fun v : Fin n → ℝ => kuramotoHessianQuad G θ v) := by
      have hterm : ∀ a b : Fin n, Continuous (fun v : Fin n → ℝ =>
          if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) := fun a b => by
        by_cases hab : G.Adj a b
        · simp only [hab, ↓reduceIte]
          exact continuous_const.mul (((continuous_apply a).sub (continuous_apply b)).pow 2)
        · simp only [hab, ↓reduceIte]; exact continuous_const
      have hsum1 : ∀ a : Fin n, Continuous (fun v : Fin n → ℝ =>
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) := fun a =>
        continuous_finset_sum Finset.univ (fun b _ => hterm a b)
      have hsum2 : Continuous (fun v : Fin n → ℝ =>
          ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0) :=
        continuous_finset_sum Finset.univ (fun a _ => hsum1 a)
      exact continuous_const.mul hsum2
    rcases K.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun v hv => ?_⟩
      by_cases hv0 : ∑ a : Fin n, (v a) ^ 2 = 0
      · rw [hv0, mul_zero]; exact hflat.2 v
      · exfalso
        have hpos : 0 < ∑ a : Fin n, (v a) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
        let r := Real.sqrt (∑ a : Fin n, (v a) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        let w : Fin n → ℝ := fun a => v a / r
        have hw_mem : w ∈ K := by
          refine ⟨?_, fun c => ?_⟩
          · have hsq : ∑ a : Fin n, (v a / r) ^ 2 = (∑ a : Fin n, (v a) ^ 2) / r ^ 2 := by
              simp_rw [div_pow]; rw [← Finset.sum_div]
            rw [hsq, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
          · simp_rw [w, ← Finset.sum_div, hv c, zero_div]
        rw [hemp] at hw_mem; exact hw_mem
    · obtain ⟨v_min, hv_mem, hv_min⟩ := hK_comp.exists_isMinOn hne hQ_cont.continuousOn
      let lam_p := kuramotoHessianQuad G θ v_min
      have hlam_pos : 0 < lam_p := by
        refine lt_of_le_of_ne (hflat.2 v_min) fun h0 => ?_
        have hv0 := hpd v_min hv_mem.2 h0.symm
        have hsum0 : ∑ a : Fin n, (v_min a) ^ 2 = 0 := by simp [hv0]
        linarith [hv_mem.1]
      refine ⟨lam_p, hlam_pos, fun v hv => ?_⟩
      by_cases hv0 : ∑ a : Fin n, (v a) ^ 2 = 0
      · rw [hv0, mul_zero]; exact hflat.2 v
      · have hpos : 0 < ∑ a : Fin n, (v a) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
        let r := Real.sqrt (∑ a : Fin n, (v a) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        let w : Fin n → ℝ := fun a => v a / r
        have hw_mem : w ∈ K := by
          refine ⟨?_, fun c => ?_⟩
          · have hsq : ∑ a : Fin n, (v a / r) ^ 2 = (∑ a : Fin n, (v a) ^ 2) / r ^ 2 := by
              simp_rw [div_pow]; rw [← Finset.sum_div]
            rw [hsq, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
          · simp_rw [w, ← Finset.sum_div, hv c, zero_div]
        have hmin : lam_p ≤ kuramotoHessianQuad G θ w := hv_min hw_mem
        have hscale : kuramotoHessianQuad G θ v = r ^ 2 * kuramotoHessianQuad G θ w := by
          unfold kuramotoHessianQuad
          rw [← mul_assoc, mul_comm (r ^ 2), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs
          · dsimp only [w]; field_simp [ne_of_gt hr_pos]
          · ring
        rw [hscale, Real.sq_sqrt (le_of_lt hpos)]
        nlinarith
  obtain ⟨lam_perp, hlam_pos, hlam_gap⟩ := hgap_ex
  -- Step 11: Exact trigonometric rigid energy formula!
  have henergy : ∀ x : Fin (1 + k₀ + k₂) → ℝ,
      kuramotoEnergy G (fun a => θ a + compRigidCentered k₀ k₂ compOf x a) - kuramotoEnergy G θ =
        2 * Real.sin (x ⟨0, by omega⟩) *
          ((∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (x ⟨1 + α.1, by omega⟩)) -
           (∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (x ⟨1 + k₀ + β.1, by omega⟩))) := by
    intro x
    let s := x ⟨0, by omega⟩
    let u_c : Fin k₀ → ℝ := fun α => x ⟨1 + α.val, by omega⟩
    let v_c : Fin k₂ → ℝ := fun β => x ⟨1 + k₀ + β.val, by omega⟩
    -- Shift difference cancels `compRigidMean x`:
    have hdiff : ∀ a b : Fin n,
        (θ a + compRigidCentered k₀ k₂ compOf x a) - (θ b + compRigidCentered k₀ k₂ compOf x b) =
        (θ a - θ b) + (compRigidShift k₀ k₂ compOf x a - compRigidShift k₀ k₂ compOf x b) := fun a b => by
      unfold compRigidCentered; ring
    have hshift_0 : ∀ a, g a = 1 → compRigidShift k₀ k₂ compOf x a = s := fun a h => by
      have hc := (hcomp_0 a).mpr h; simp [compRigidShift, hc, s]
    have hshift_1 : ∀ a, g a = 3 → compRigidShift k₀ k₂ compOf x a = -s := fun a h => by
      have hc := (hcomp_1 a).mpr h; simp [compRigidShift, hc, s]
    have hshift_0α : ∀ a (α : Fin k₀), compOf a = ⟨2 + α.val, by omega⟩ →
        compRigidShift k₀ k₂ compOf x a = -u_c α := fun a α h => by
      have hval : (compOf a).val = 2 + α.val := congr_arg Fin.val h
      have hne0 : (compOf a).val ≠ 0 := by omega
      have hne1 : (compOf a).val ≠ 1 := by omega
      have hlt : (compOf a).val - 2 < k₀ + k₂ := by omega
      have hidx : (⟨1 + ((compOf a).val - 2), by omega⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + α.val, by omega⟩ := by
        ext; dsimp; omega
      simp only [compRigidShift, hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte, hidx, u_c]
    have hshift_2β : ∀ a (β : Fin k₂), compOf a = ⟨2 + k₀ + β.val, by omega⟩ →
        compRigidShift k₀ k₂ compOf x a = -v_c β := fun a β h => by
      have hval : (compOf a).val = 2 + k₀ + β.val := congr_arg Fin.val h
      have hne0 : (compOf a).val ≠ 0 := by omega
      have hne1 : (compOf a).val ≠ 1 := by omega
      have hlt : (compOf a).val - 2 < k₀ + k₂ := by omega
      have hidx : (⟨1 + ((compOf a).val - 2), by omega⟩ : Fin (1 + k₀ + k₂)) = ⟨1 + k₀ + β.val, by omega⟩ := by
        ext; dsimp; omega
      simp only [compRigidShift, hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte, hidx, v_c]
    unfold kuramotoEnergy
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpair_eq : ∀ a b : Fin n,
        (if G.Adj a b then 1 - Real.cos ((θ a + compRigidCentered k₀ k₂ compOf x a) -
            (θ b + compRigidCentered k₀ k₂ compOf x b)) else 0) -
        (if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0) =
        (∑ α : Fin k₀,
          ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) +
        (∑ β : Fin k₂,
          ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) := by
      intro a b
      by_cases hab : G.Adj a b
      · simp only [hab, true_and, ↓reduceIte]
        rw [hdiff a b]
        have hga4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g a)
        have hgb4 := (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) (g b)
        rcases hga4 with hga | hga | hga | hga <;> rcases hgb4 with hgb | hgb | hgb | hgb
        · -- (0, 0): same component
          have hcab := hcomp_edge_same a b hab (hga.trans hgb.symm)
          simp [compRigidShift, hcab, hga, hgb]
        · -- (0, 1): a in C_{0, α}, b in B 1
          obtain ⟨α0, hα0⟩ := hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩)
          have hca : compOf a = ⟨2 + α0.val, by omega⟩ := (hcomp_0α a α0).mpr ⟨hga, hα0⟩
          have htrig1 := hcos_adj a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_0α a α0 hca, hshift_0 b hgb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) =
              Real.sin (s + u_c α0) := by
            rw [Finset.sum_eq_single α0]
            · simp [hca, hga, hgb]
            · intro α _ hne
              have hne' : compOf a ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ α0) h
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) = 0 :=
            Finset.sum_eq_zero fun β _ => by
              have hne : compOf a ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hca]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          rw [hsumα, hsumβ, add_zero, show -u_c α0 - s = -(s + u_c α0) by ring, Real.sin_neg]; ring
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · -- (0, 3): a in C_{0, α}, b in B 3
          obtain ⟨α0, hα0⟩ := hrep0_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩)
          have hca : compOf a = ⟨2 + α0.val, by omega⟩ := (hcomp_0α a α0).mpr ⟨hga, hα0⟩
          have htrig1 := hcos_adj_rev a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_0α a α0 hca, hshift_1 b hgb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) =
              Real.sin (s - u_c α0) := by
            rw [Finset.sum_eq_single α0]
            · simp [hca, hga, hgb]
            · intro α _ hne
              have hne' : compOf a ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ α0) h
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) = 0 :=
            Finset.sum_eq_zero fun β _ => by
              have hne : compOf a ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hca]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          rw [hsumα, hsumβ, add_zero, show -u_c α0 - -s = s - u_c α0 by ring]; ring
        · -- (1, 0): a in B 1, b in C_{0, α}
          obtain ⟨α0, hα0⟩ := hrep0_cov b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have hcb : compOf b = ⟨2 + α0.val, by omega⟩ := (hcomp_0α b α0).mpr ⟨hgb, hα0⟩
          have htrig1 := hcos_adj_rev a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_0 a hga, hshift_0α b α0 hcb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) =
              Real.sin (s + u_c α0) := by
            rw [Finset.sum_eq_single α0]
            · simp [hcb, hga, hgb]
            · intro α _ hne
              have hne' : compOf b ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hcb]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ α0) h
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) = 0 :=
            Finset.sum_eq_zero fun β _ => by
              have hne : compOf b ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hcb]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          rw [hsumα, hsumβ, add_zero, show s - -u_c α0 = s + u_c α0 by ring]; ring
        · -- (1, 1)
          have hcab := hcomp_edge_same a b hab (hga.trans hgb.symm)
          have hca0 := (hcomp_0 a).mpr hga
          have hcb0 := (hcomp_0 b).mpr hgb
          have hne0α : ∀ α : Fin k₀, (⟨0, by omega⟩ : Fin (2 + k₀ + k₂)) ≠ ⟨2 + α.val, by omega⟩ := fun _ h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          have hne0β : ∀ β : Fin k₂, (⟨0, by omega⟩ : Fin (2 + k₀ + k₂)) ≠ ⟨2 + k₀ + β.val, by omega⟩ := fun _ h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          simp [compRigidShift, hcab, hca0, hcb0, hga, hgb, hne0α, hne0β]
        · -- (1, 2): a in B 1, b in C_{2, β}
          obtain ⟨β0, hβ0⟩ := hrep2_cov b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have hcb : compOf b = ⟨2 + k₀ + β0.val, by omega⟩ := (hcomp_2β b β0).mpr ⟨hgb, hβ0⟩
          have htrig1 := hcos_adj a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_0 a hga, hshift_2β b β0 hcb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) = 0 :=
            Finset.sum_eq_zero fun α _ => by
              have hne : compOf b ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hcb]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) =
              -Real.sin (s + v_c β0) := by
            rw [Finset.sum_eq_single β0]
            · simp [hcb, hga, hgb]
            · intro β _ hne
              have hne' : compOf b ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hcb]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ β0) h
          rw [hsumα, hsumβ, zero_add, show s - -v_c β0 = s + v_c β0 by ring]; ring
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · -- (2, 1): a in C_{2, β}, b in B 1
          obtain ⟨β0, hβ0⟩ := hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩)
          have hca : compOf a = ⟨2 + k₀ + β0.val, by omega⟩ := (hcomp_2β a β0).mpr ⟨hga, hβ0⟩
          have htrig1 := hcos_adj_rev a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_2β a β0 hca, hshift_0 b hgb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) = 0 :=
            Finset.sum_eq_zero fun α _ => by
              have hne : compOf a ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hca]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) =
              -Real.sin (s + v_c β0) := by
            rw [Finset.sum_eq_single β0]
            · simp [hca, hga, hgb]
            · intro β _ hne
              have hne' : compOf a ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ β0) h
          rw [hsumα, hsumβ, zero_add, show -v_c β0 - s = -(s + v_c β0) by ring, Real.sin_neg]; ring
        · -- (2, 2)
          have hcab := hcomp_edge_same a b hab (hga.trans hgb.symm)
          simp [compRigidShift, hcab, hga, hgb]
        · -- (2, 3): a in C_{2, β}, b in B 3
          obtain ⟨β0, hβ0⟩ := hrep2_cov a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩)
          have hca : compOf a = ⟨2 + k₀ + β0.val, by omega⟩ := (hcomp_2β a β0).mpr ⟨hga, hβ0⟩
          have htrig1 := hcos_adj a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_2β a β0 hca, hshift_1 b hgb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) = 0 :=
            Finset.sum_eq_zero fun α _ => by
              have hne : compOf a ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hca]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) =
              -Real.sin (s - v_c β0) := by
            rw [Finset.sum_eq_single β0]
            · simp [hca, hga, hgb]
            · intro β _ hne
              have hne' : compOf a ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hca]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ β0) h
          rw [hsumα, hsumβ, zero_add, show -v_c β0 - -s = s - v_c β0 by ring]; ring
        · -- (3, 0): a in B 3, b in C_{0, α}
          obtain ⟨α0, hα0⟩ := hrep0_cov b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have hcb : compOf b = ⟨2 + α0.val, by omega⟩ := (hcomp_0α b α0).mpr ⟨hgb, hα0⟩
          have htrig1 := hcos_adj a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_1 a hga, hshift_0α b α0 hcb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) =
              Real.sin (s - u_c α0) := by
            rw [Finset.sum_eq_single α0]
            · simp [hcb, hga, hgb]
            · intro α _ hne
              have hne' : compOf b ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hcb]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ α0) h
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) = 0 :=
            Finset.sum_eq_zero fun β _ => by
              have hne : compOf b ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hcb]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          rw [hsumα, hsumβ, add_zero, show -s - -u_c α0 = -(s - u_c α0) by ring, Real.sin_neg]; ring
        · exfalso; exact hno_opp a b hab (by rw [hga, hgb]; decide)
        · -- (3, 2): a in B 3, b in C_{2, β}
          obtain ⟨β0, hβ0⟩ := hrep2_cov b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have hcb : compOf b = ⟨2 + k₀ + β0.val, by omega⟩ := (hcomp_2β b β0).mpr ⟨hgb, hβ0⟩
          have htrig1 := hcos_adj_rev a b (by rw [hga, hgb]; decide)
          rw [Real.cos_add, htrig1.1, htrig1.2, hshift_1 a hga, hshift_2β b β0 hcb]
          have hsumα : (∑ α : Fin k₀,
              ((if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
               (if compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
               (if compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) = 0 :=
            Finset.sum_eq_zero fun α _ => by
              have hne : compOf b ≠ ⟨2 + α.val, by omega⟩ := by
                rw [hcb]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne, hga, hgb]
          have hsumβ : (∑ β : Fin k₂,
              ((if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
               (if compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
               (if compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) =
              -Real.sin (s - v_c β0) := by
            rw [Finset.sum_eq_single β0]
            · simp [hcb, hga, hgb]
            · intro β _ hne
              have hne' : compOf b ≠ ⟨2 + k₀ + β.val, by omega⟩ := by
                rw [hcb]; intro h; apply hne; ext; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne', hga, hgb]
            · intro h; exact absurd (Finset.mem_univ β0) h
          rw [hsumα, hsumβ, zero_add, show -s - -v_c β0 = -(s - v_c β0) by ring, Real.sin_neg]; ring
        · -- (3, 3)
          have hcab := hcomp_edge_same a b hab (hga.trans hgb.symm)
          have hca1 := (hcomp_1 a).mpr hga
          have hcb1 := (hcomp_1 b).mpr hgb
          have hne1α : ∀ α : Fin k₀, (⟨1, by omega⟩ : Fin (2 + k₀ + k₂)) ≠ ⟨2 + α.val, by omega⟩ := fun _ h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          have hne1β : ∀ β : Fin k₂, (⟨1, by omega⟩ : Fin (2 + k₀ + k₂)) ≠ ⟨2 + k₀ + β.val, by omega⟩ := fun _ h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          simp [compRigidShift, hcab, hca1, hcb1, hga, hgb, hne1α, hne1β]
      · simp [hab]
    have hsum_inner : ∀ a : Fin n,
        (∑ b : Fin n, if G.Adj a b then 1 - Real.cos ((θ a + compRigidCentered k₀ k₂ compOf x a) -
            (θ b + compRigidCentered k₀ k₂ compOf x b)) else 0) -
        (∑ b : Fin n, if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0) =
        ∑ b : Fin n, ((if G.Adj a b then 1 - Real.cos ((θ a + compRigidCentered k₀ k₂ compOf x a) -
            (θ b + compRigidCentered k₀ k₂ compOf x b)) else 0) -
          (if G.Adj a b then 1 - Real.cos (θ a - θ b) else 0)) := fun a =>
      (Finset.sum_sub_distrib _ _).symm
    simp_rw [hsum_inner, hpair_eq]
    have hsplit_inner : ∀ a : Fin n,
        (∑ b : Fin n, ((∑ α : Fin k₀,
            ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
             (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) +
          (∑ β : Fin k₂,
            ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
             (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))))) =
        (∑ b : Fin n, ∑ α : Fin k₀,
            ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
             (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) +
        (∑ b : Fin n, ∑ β : Fin k₂,
            ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
             (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
             (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) :=
      fun _ => Finset.sum_add_distrib
    simp_rw [hsplit_inner]
    rw [Finset.sum_add_distrib]
    have hecnt_fwd : ∀ (c : Fin (2 + k₀ + k₂)) (r : Fin 4) (val : ℝ),
        (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ compOf a = c ∧ g b = r then val else 0) =
        (eComp c r : ℝ) * val := fun c r val => by
      dsimp only [eComp]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have hecnt_rev : ∀ (c : Fin (2 + k₀ + k₂)) (r : Fin 4) (val : ℝ),
        (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ compOf b = c ∧ g a = r then val else 0) =
        (eComp c r : ℝ) * val := fun c r val => by
      rw [Finset.sum_comm]
      rw [← hecnt_fwd c r val]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have hiff : (G.Adj a b ∧ compOf b = c ∧ g a = r) ↔ (G.Adj b a ∧ compOf b = c ∧ g a = r) :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩⟩
      simp [hiff]
    -- Swap `∑ a, ∑ b` past `∑ α` and `∑ β`!
    have hA : (∑ a : Fin n, ∑ b : Fin n, ∑ α : Fin k₀,
        ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
         (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
         (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
         (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0))) =
        4 * Real.sin s * ∑ α : Fin k₀, (m0 α : ℝ) * Real.cos (u_c α) := by
      have hsw1 : ∀ a : Fin n, ∑ b : Fin n, ∑ α : Fin k₀,
          ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0)) =
          ∑ α : Fin k₀, ∑ b : Fin n,
          ((if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 1 then Real.sin (s + u_c α) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + α.val, by omega⟩ ∧ g b = 3 then Real.sin (s - u_c α) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + α.val, by omega⟩ ∧ g a = 3 then Real.sin (s - u_c α) else 0)) :=
        fun _ => Finset.sum_comm
      simp_rw [hsw1]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.sum_add_distrib]
      rw [hecnt_fwd, hecnt_rev, hecnt_fwd, hecnt_rev, hm0_bal α]
      dsimp only [m0]; rw [Real.sin_add, Real.sin_sub]; ring
    have hB : (∑ a : Fin n, ∑ b : Fin n, ∑ β : Fin k₂,
        ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
         (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
         (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
         (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0))) =
        -(4 * Real.sin s * ∑ β : Fin k₂, (m2 β : ℝ) * Real.cos (v_c β)) := by
      have hsw1 : ∀ a : Fin n, ∑ b : Fin n, ∑ β : Fin k₂,
          ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0)) =
          ∑ β : Fin k₂, ∑ b : Fin n,
          ((if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 1 then -Real.sin (s + v_c β) else 0) +
           (if G.Adj a b ∧ compOf a = ⟨2 + k₀ + β.val, by omega⟩ ∧ g b = 3 then -Real.sin (s - v_c β) else 0) +
           (if G.Adj a b ∧ compOf b = ⟨2 + k₀ + β.val, by omega⟩ ∧ g a = 3 then -Real.sin (s - v_c β) else 0)) :=
        fun _ => Finset.sum_comm
      simp_rw [hsw1]; rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.sum_add_distrib]
      rw [hecnt_fwd, hecnt_rev, hecnt_fwd, hecnt_rev, hm2_bal β]
      dsimp only [m2]; rw [Real.sin_add, Real.sin_sub]; ring
    rw [hA, hB]; ring
  exact ⟨k₀, k₂, g, compOf, m0, m2, lam_perp, hk₀, hk₂, hn_ge, hsurj, hm0_pos', hm2_pos', hm_sum_eq,
    hker, ⟨hlam_pos, hlam_gap⟩, henergy, compMassMat_isSymmPosDef k₀ k₂ compOf hsurj⟩

end KuramotoSync.SquareComponents
