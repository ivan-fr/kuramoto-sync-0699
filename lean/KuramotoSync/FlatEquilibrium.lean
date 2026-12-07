import KuramotoSync.Macrostate
import Mathlib.Tactic

/-!
# Flat Equilibria and Strict Saddles for Dense Kuramoto Networks

Static-only characterization of Kuramoto equilibria:
- `IsEquilibrium G θ`: zero-torque equilibrium (`∇E_G(θ) = 0`),
- `IsFlatEquilibrium G θ`: equilibrium with positive semidefinite Hessian (`∇^2 E_G(θ) ⪰ 0`),
- `IsStrictSaddle G θ`: equilibrium possessing a strict negative-curvature Hessian direction,
- `graph_flat_eq_to_macrostate`: every flat equilibrium at `deg(v) + 1 ≥ u * n` induces a
  `Macrostate.LinearlyStable u` macrostate (without assuming local minimality).
-/

open scoped BigOperators

namespace KuramotoSync.FlatEquilibrium

/-- Zero-torque equilibrium condition for the homogeneous Kuramoto gradient flow on `G`. -/
def IsEquilibrium {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, ∑ b : Fin n, (if G.Adj a b then Real.sin (θ a - θ b) else 0) = 0

/-- Real Hessian quadratic form of `kuramotoEnergy G` at `θ`:
`H_θ(v) = (1/2) ∑_{a,b} A_{ab} cos(θ_a - θ_b) (v_a - v_b)^2`. -/
noncomputable def kuramotoHessianQuad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
    if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0

/-- A flat (linearly stable) equilibrium has zero torque and positive semidefinite Hessian. -/
def IsFlatEquilibrium {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  IsEquilibrium G θ ∧ ∀ v : Fin n → ℝ, 0 ≤ kuramotoHessianQuad G θ v

/-- An ordinary (strict) saddle is an equilibrium with a strictly negative Hessian direction. -/
def IsStrictSaddle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (θ : Fin n → ℝ) : Prop :=
  IsEquilibrium G θ ∧ ∃ v : Fin n → ℝ, kuramotoHessianQuad G θ v < 0

/-- Every equilibrium is either flat (PSD Hessian) or a strict saddle (negative Hessian direction). -/
lemma eq_flat_or_strict_saddle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ : Fin n → ℝ} (heq : IsEquilibrium G θ) :
    IsFlatEquilibrium G θ ∨ IsStrictSaddle G θ := by
  by_cases h : ∀ v : Fin n → ℝ, 0 ≤ kuramotoHessianQuad G θ v
  · exact Or.inl ⟨heq, h⟩
  · push Not at h
    exact Or.inr ⟨heq, h⟩

/-- Every flat equilibrium on a graph with `(G.degree v + 1) ≥ u * n` induces a
`Macrostate.LinearlyStable u` macrostate (without requiring local minimality). -/
theorem graph_flat_eq_to_macrostate {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u : ℝ} (hdeg : ∀ v : Fin n, u * n ≤ (G.degree v : ℝ) + 1)
    {θ : Fin n → ℝ} (hflat : IsFlatEquilibrium G θ) :
    Macrostate.LinearlyStable u (graphMacrostate hn G θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Degree condition: deg a = (G.degree a + 1) / n ≥ u
    intro a
    unfold Macrostate.deg graphMacrostate
    simp only
    have hsum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0)) =
        ((G.degree a : ℝ) + 1) / n := by
      rw [← Finset.mul_sum]
      have hcnt : (∑ b : Fin n, if a = b ∨ G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) + 1 := by
        have hpart : ∀ b : Fin n,
            (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) =
            (if a = b then (1 : ℝ) else 0) + (if G.Adj a b then (1 : ℝ) else 0) := by
          intro b
          by_cases heq : a = b
          · subst heq; simp
          · simp [heq]
        simp_rw [hpart, Finset.sum_add_distrib]
        have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
        have h2 : (∑ b : Fin n, if G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) := by
          rw [← Finset.sum_filter]
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        linarith
      rw [hcnt]; ring
    rw [hsum, le_div_iff₀ hn_pos]
    exact hdeg a
  · -- Equilibrium: torque a = 0
    intro a
    unfold Macrostate.torque graphMacrostate
    simp only
    have heq_sum : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.sin (θ a - θ b)) =
        (1 / n : ℝ) * ∑ b : Fin n, if G.Adj a b then Real.sin (θ a - θ b) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> simp [heq, hab]
    rw [heq_sum, hflat.1 a, mul_zero]
  · -- Microscopic stability: 0 ≤ diagC a (test Hessian on Pi.single a 1)
    intro a
    have h2 := hflat.2 (Pi.single (M := fun _ => ℝ) a 1)
    unfold kuramotoHessianQuad at h2
    have hquad : (∑ c : Fin n, ∑ b : Fin n,
        if G.Adj c b then Real.cos (θ c - θ b) *
          (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
        2 * ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
      have hterm : ∀ c b : Fin n,
          (if G.Adj c b then Real.cos (θ c - θ b) *
            (Pi.single (M := fun _ => ℝ) a (1 : ℝ) c - Pi.single (M := fun _ => ℝ) a (1 : ℝ) b) ^ 2 else 0) =
          (if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) +
          (if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) := by
        intro c b
        by_cases hca : c = a <;> by_cases hba : b = a
        · subst hca; subst hba; simp
        · subst hca; simp [hba]
        · subst hba; simp [hca]
        · simp [hca, hba]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hA : (∑ c : Fin n, ∑ b : Fin n, if c = a ∧ G.Adj a b then Real.cos (θ a - θ b) else 0) =
          ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hB : (∑ c : Fin n, ∑ b : Fin n, if b = a ∧ G.Adj c a then Real.cos (θ c - θ a) else 0) =
          ∑ c : Fin n, if G.Adj a c then Real.cos (θ a - θ c) else 0 := by
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hiff : G.Adj c a ↔ G.Adj a c := ⟨fun h => h.symm, fun h => h.symm⟩
          by_cases hca : G.Adj a c
          · simp only [true_and, hiff.mpr hca, hca, ↓reduceIte]
            rw [← Real.cos_neg]; congr 1; ring
          · simp [hca, hiff]
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      linarith
    rw [hquad] at h2
    have hcos_nonneg : 0 ≤ ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0 := by linarith
    unfold Macrostate.diagC graphMacrostate
    simp only
    have heq_diag : (∑ b : Fin n, (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b)) =
        (1 / n : ℝ) * (1 + ∑ b : Fin n, if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
      have hpart : ∀ b : Fin n,
          (1 : ℝ) / n * (if a = b ∨ G.Adj a b then (1 : ℝ) else 0) * Real.cos (θ a - θ b) =
          (1 / n : ℝ) * ((if a = b then (1 : ℝ) else 0) + if G.Adj a b then Real.cos (θ a - θ b) else 0) := by
        intro b
        by_cases heq : a = b
        · subst heq; simp
        · by_cases hab : G.Adj a b <;> simp [heq, hab]
      simp_rw [hpart, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by simp
      rw [h1]
    rw [heq_diag]
    exact mul_nonneg (by positivity) (by linarith)
  · -- Complex Hessian Q(f) ≥ 0
    intro f
    rw [Macrostate.hessQ_eq_re_add_im]
    suffices hreal : ∀ v : Fin n → ℝ, 0 ≤ (graphMacrostate hn G θ).hessQReal v by
      exact add_nonneg (hreal _) (hreal _)
    intro v
    have hv := hflat.2 v
    unfold kuramotoHessianQuad at hv
    have heq_q : (graphMacrostate hn G θ).hessQReal v =
        (1 / n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
          if G.Adj a b then Real.cos (θ a - θ b) * (v a - v b) ^ 2 else 0 := by
      unfold Macrostate.hessQReal Macrostate.N graphMacrostate
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases heq : a = b
      · subst heq; simp
      · by_cases hab : G.Adj a b <;> (simp [heq, hab]; try ring)
    rw [heq_q]
    exact mul_nonneg (sq_nonneg _) (by linarith)

end KuramotoSync.FlatEquilibrium
