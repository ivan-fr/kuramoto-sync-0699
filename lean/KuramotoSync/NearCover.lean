import KuramotoSync.NearStray
import KuramotoSync.CertNear.Cases

/-!
# Near-Region Cover for `μ = 699 / 1000`, `D_4 ∈ (0, 1 / 2500000]`

Combines the verified 6-Case Rational Pythagorean Rhombus certificates:
- `Case 0` (`d ∈ [0, 3/100]`, rhombus `(19319/19601, 19879/19601)`),
- `Case 1` (`d ∈ [3/100, 3/50]`, rhombus `(2399/2501, 2599/2501)`),
- `Case 2` (`d ∈ [3/50, 9/100]`, rhombus `(623/677, 727/677)`),
- `Case 3` (`d ∈ [9/100, 1/8]`, rhombus `(161/181, 199/181)`),
- `Case 4` (`d ∈ [1/8, 4/25]`, rhombus `(97/113, 127/113)`),
- `Case 5` (`d ∈ [4/25, 1]`, rhombus `(223/257, 287/257)`),
strengthened with the exact 4-cut torque-degree inequality `E_4cut`,
via `NearStray.near_case_impossible` (keeping `NearStray.lean` untouched!).
-/

namespace KuramotoSync.NearCover

open KuramotoSync.NearChecker
open KuramotoSync.CertNear.Params
open KuramotoSync.CertNear.Cases

/-- No linearly stable macrostate at `μ = 699 / 1000` can have `0 < D_4 ≤ 1 / 2500000`. -/
theorem near_region_impossible_699 {m : ℕ} (T0 : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T0)
    (hD4_pos : 0 < T0.D4) (hD4_le : T0.D4 ≤ (1 : ℝ) / 2500000) :
    False := by
  have hmu : ((np699.mu : Rat) : ℝ) = (699 : ℝ) / 1000 := by norm_num [np699]
  have hDel : ((np699.Delta : Rat) : ℝ) = (1 : ℝ) / 2500000 := by norm_num [np699]
  rw [← hmu] at hLS
  rw [← hDel] at hD4_le
  have hSc := NearBase.validNearScalars_of_check check_near_scalars
  have hC0 := NearMain.validCaseScalars_of_check check_case0_scalars
  have hC1 := NearMain.validCaseScalars_of_check check_case1_scalars
  have hC2 := NearMain.validCaseScalars_of_check check_case2_scalars
  have hC3 := NearMain.validCaseScalars_of_check check_case3_scalars
  have hC4 := NearMain.validCaseScalars_of_check check_case4_scalars
  have hC5 := NearMain.validCaseScalars_of_check check_case5_scalars
  obtain ⟨T, ⟨ns⟩⟩ := NearBase.exists_nearState hSc T0 hLS hD4_pos hD4_le
  have hdiff_nn : 0 ≤ (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) := by linarith [ns.hWLOG]
  have hdiff_le1 : (ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3) ≤ 1 := by
    have hX1 : 0 ≤ ns.X 1 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 1)
    have hX3 : 0 ≤ ns.X 3 := le_trans (le_of_lt hSc.hm3_pos) (ns.hX_lo 3)
    have hb_nn : 0 ≤ ns.b := by rw [ns.hb_def]; exact Finset.sum_nonneg fun e _ => T.hx_nonneg e
    linarith [ns.hX_sum]
  have hd0_lo : cp0.dLo = 0 := rfl
  have hd01 : cp0.dHi = cp1.dLo := rfl
  have hd12 : cp1.dHi = cp2.dLo := rfl
  have hd23 : cp2.dHi = cp3.dLo := rfl
  have hd34 : cp3.dHi = cp4.dLo := rfl
  have hd45 : cp4.dHi = cp5.dLo := rfl
  have hd5_hi : cp5.dHi = 1 := rfl
  rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp0.dHi : ℝ) with hle0 | hge0
  · exact NearStray.near_case_impossible hSc hC0 ns (by rw [hd0_lo]; simpa using hdiff_nn) hle0 check_main_tree0 check_stray0_tree0 check_stray1_tree0
  · rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp1.dHi : ℝ) with hle1 | hge1
    · exact NearStray.near_case_impossible hSc hC1 ns (by rw [← hd01]; exact hge0) hle1 check_main_tree1 check_stray0_tree1 check_stray1_tree1
    · rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp2.dHi : ℝ) with hle2 | hge2
      · exact NearStray.near_case_impossible hSc hC2 ns (by rw [← hd12]; exact hge1) hle2 check_main_tree2 check_stray0_tree2 check_stray1_tree2
      · rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp3.dHi : ℝ) with hle3 | hge3
        · exact NearStray.near_case_impossible hSc hC3 ns (by rw [← hd23]; exact hge2) hle3 check_main_tree3 check_stray0_tree3 check_stray1_tree3
        · rcases le_total ((ns.X 0 + ns.X 2) - (ns.X 1 + ns.X 3)) (cp4.dHi : ℝ) with hle4 | hge4
          · exact NearStray.near_case_impossible hSc hC4 ns (by rw [← hd34]; exact hge3) hle4 check_main_tree4 check_stray0_tree4 check_stray1_tree4
          · exact NearStray.near_case_impossible hSc hC5 ns (by rw [← hd45]; exact hge4) (by rw [hd5_hi]; simpa using hdiff_le1) check_main_tree5 check_stray0_tree5 check_stray1_tree5

end KuramotoSync.NearCover
