import KuramotoSync.CertFar.Far01
import KuramotoSync.CertFar.Far02
import KuramotoSync.CertFar.Far03
import KuramotoSync.CertFar.Far04
import KuramotoSync.CertFar.Far05
import KuramotoSync.CertFar.Far06
import KuramotoSync.CertFar.Far07
import KuramotoSync.CertFar.Far08
import KuramotoSync.CertFar.Far09
import KuramotoSync.CertFar.Far10
import KuramotoSync.CertFar.Far11
import KuramotoSync.CertFar.Far12
import KuramotoSync.CertFar.Far13
import KuramotoSync.CertFar.Far14
import KuramotoSync.CertFar.Far15
import KuramotoSync.CertFar.Far16
import KuramotoSync.CertFar.Far17
import KuramotoSync.CertFar.Far18
import KuramotoSync.CertFar.Far19
import KuramotoSync.CertFar.Far20
import KuramotoSync.CertFar.Far21
import KuramotoSync.CertFar.Far22
import KuramotoSync.CertFar.Far23
import KuramotoSync.CertFar.Far24
import KuramotoSync.CertFar.Far25
import KuramotoSync.CertFar.Far26
import KuramotoSync.CertFar.Far27
import KuramotoSync.CertFar.Far28
import KuramotoSync.CertFar.Far29
import KuramotoSync.CertFar.Far30
import KuramotoSync.CertFar.Far31
import KuramotoSync.CertFar.Far32
import KuramotoSync.CertFar.Far33
import KuramotoSync.CertFar.Far34
import KuramotoSync.CertFar.Far35
import KuramotoSync.CertFar.Far36

/-!
# Far-Region Cover for `μ = 699 / 1000`, `D_4 ∈ [1 / 2500000, 1]`

Combines all 141 exact integer-verified Farkas certificates (`CertFar.Far01..Far36`)
across 26 atomic `D_4`-bands and `‖ρ_1‖ ∈ [0, 301/1000]` to prove that NO linearly stable
macrostate at `μ = 699/1000` can have `1/2500000 ≤ D_4`.
-/

namespace KuramotoSync.FarCover

open KuramotoSync.FarRelaxation

/-- Helper: at `μ = 699 / 1000`, `OrderBounds.linear_order_bound` implies `‖ρ_2‖ ≤ 7019 / 10000`. -/
private lemma norm_rho2_le_h2c {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T) (hD4_pos : 0 < T.D4) :
    ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000 := by
  have hu : (1 / 2 : ℝ) < (699 : ℝ) / 1000 := by norm_num
  have hlin := OrderBounds.linear_order_bound hu T hLS hD4_pos
  have h1 : 0 ≤ ‖T.rho 1‖ ^ 2 := sq_nonneg _
  have hsq : ‖T.rho 2‖ ^ 2 ≤ ((7019 : ℝ) / 10000) ^ 2 := by nlinarith
  have hnn : (0 : ℝ) ≤ (7019 : ℝ) / 10000 := by norm_num
  nlinarith [norm_nonneg (T.rho 2)]

private lemma band_0_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 2500000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 5000000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far16.leaf_0_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_0, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_0, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_0, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_0, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_0, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_0, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_0, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_0, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_0, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_0, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far25.leaf_1_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far25.spec_1, qVal]; norm_num
        hLS := by simpa only [CertFar.Far25.spec_1, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far25.spec_1, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far25.spec_1, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far25.spec_1, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far25.spec_1, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far25.spec_1, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far25.spec_1, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far25.spec_1, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far25.spec_1, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far07.leaf_2_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far07.spec_2, qVal]; norm_num
          hLS := by simpa only [CertFar.Far07.spec_2, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far07.spec_2, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far07.spec_2, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far07.spec_2, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far07.spec_2, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far07.spec_2, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far07.spec_2, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far07.spec_2, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far07.spec_2, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far03.leaf_3_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
            hLS := by simpa only [CertFar.Far03.spec_3, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far03.spec_3, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far03.spec_3, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far03.spec_3, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far03.spec_3, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far14.leaf_4_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far14.spec_4, qVal]; norm_num
              hLS := by simpa only [CertFar.Far14.spec_4, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far14.spec_4, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far14.spec_4, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far14.spec_4, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far14.spec_4, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far14.spec_4, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far14.spec_4, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far14.spec_4, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far14.spec_4, qVal]; norm_num
            }
          ·
            exact CertFar.Far19.leaf_5_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far19.spec_5, qVal]; norm_num
              hLS := by simpa only [CertFar.Far19.spec_5, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far19.spec_5, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far19.spec_5, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far19.spec_5, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far19.spec_5, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far19.spec_5, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far19.spec_5, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far19.spec_5, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far19.spec_5, qVal]; norm_num
            }

private lemma band_1_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 5000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 1000000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far15.leaf_6_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far15.spec_6, qVal]; norm_num
      hLS := by simpa only [CertFar.Far15.spec_6, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far15.spec_6, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far15.spec_6, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far15.spec_6, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far15.spec_6, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far15.spec_6, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far15.spec_6, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far15.spec_6, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far15.spec_6, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far06.leaf_7_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far06.spec_7, qVal]; norm_num
        hLS := by simpa only [CertFar.Far06.spec_7, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far06.spec_7, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far06.spec_7, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far06.spec_7, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far06.spec_7, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far06.spec_7, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far06.spec_7, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far06.spec_7, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far06.spec_7, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 80) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far30.leaf_8_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far30.spec_8, qVal]; norm_num
          hLS := by simpa only [CertFar.Far30.spec_8, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far30.spec_8, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far30.spec_8, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far30.spec_8, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far30.spec_8, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far30.spec_8, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far30.spec_8, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far30.spec_8, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far30.spec_8, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far32.leaf_9_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far32.spec_9, qVal]; norm_num
            hLS := by simpa only [CertFar.Far32.spec_9, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far32.spec_9, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far32.spec_9, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far32.spec_9, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far32.spec_9, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far32.spec_9, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far32.spec_9, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far32.spec_9, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far32.spec_9, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far10.leaf_10_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far10.spec_10, qVal]; norm_num
              hLS := by simpa only [CertFar.Far10.spec_10, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far10.spec_10, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far10.spec_10, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far10.spec_10, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far10.spec_10, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far10.spec_10, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far10.spec_10, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far10.spec_10, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far10.spec_10, qVal]; norm_num
            }
          ·
            rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_5 | hr1_ge_5
            ·
              exact CertFar.Far09.leaf_11_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far09.spec_11, qVal]; norm_num
                hLS := by simpa only [CertFar.Far09.spec_11, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far09.spec_11, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far09.spec_11, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far09.spec_11, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far09.spec_11, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far09.spec_11, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far09.spec_11, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far09.spec_11, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far09.spec_11, qVal]; norm_num
              }
            ·
              exact CertFar.Far20.leaf_12_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far20.spec_12, qVal]; norm_num
                hLS := by simpa only [CertFar.Far20.spec_12, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far20.spec_12, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far20.spec_12, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far20.spec_12, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far20.spec_12, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far20.spec_12, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far20.spec_12, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far20.spec_12, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far20.spec_12, qVal]; norm_num
              }

private lemma band_2_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 1000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (17 : ℝ) / 10000000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far01.leaf_13_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far01.spec_13, qVal]; norm_num
      hLS := by simpa only [CertFar.Far01.spec_13, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far01.spec_13, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far01.spec_13, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far01.spec_13, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far01.spec_13, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far01.spec_13, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far01.spec_13, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far01.spec_13, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far01.spec_13, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far19.leaf_14_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far19.spec_14, qVal]; norm_num
        hLS := by simpa only [CertFar.Far19.spec_14, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far19.spec_14, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far19.spec_14, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far19.spec_14, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far19.spec_14, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far19.spec_14, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far19.spec_14, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far19.spec_14, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far19.spec_14, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 80) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far12.leaf_15_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far12.spec_15, qVal]; norm_num
          hLS := by simpa only [CertFar.Far12.spec_15, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far12.spec_15, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far12.spec_15, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far12.spec_15, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far12.spec_15, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far12.spec_15, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far12.spec_15, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far12.spec_15, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far12.spec_15, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far16.leaf_16_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far16.spec_16, qVal]; norm_num
            hLS := by simpa only [CertFar.Far16.spec_16, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far16.spec_16, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far16.spec_16, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far16.spec_16, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far16.spec_16, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far16.spec_16, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far16.spec_16, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far16.spec_16, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far16.spec_16, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far11.leaf_17_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far11.spec_17, qVal]; norm_num
              hLS := by simpa only [CertFar.Far11.spec_17, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far11.spec_17, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far11.spec_17, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far11.spec_17, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far11.spec_17, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far11.spec_17, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far11.spec_17, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far11.spec_17, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far11.spec_17, qVal]; norm_num
            }
          ·
            rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_5 | hr1_ge_5
            ·
              exact CertFar.Far08.leaf_18_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far08.spec_18, qVal]; norm_num
                hLS := by simpa only [CertFar.Far08.spec_18, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far08.spec_18, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far08.spec_18, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far08.spec_18, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far08.spec_18, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far08.spec_18, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far08.spec_18, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far08.spec_18, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far08.spec_18, qVal]; norm_num
              }
            ·
              exact CertFar.Far33.leaf_19_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far33.spec_19, qVal]; norm_num
                hLS := by simpa only [CertFar.Far33.spec_19, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far33.spec_19, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far33.spec_19, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far33.spec_19, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far33.spec_19, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far33.spec_19, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far33.spec_19, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far33.spec_19, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far33.spec_19, qVal]; norm_num
              }

private lemma band_3_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (17 : ℝ) / 10000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 1000000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far04.leaf_20_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far04.spec_20, qVal]; norm_num
      hLS := by simpa only [CertFar.Far04.spec_20, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far04.spec_20, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far04.spec_20, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far04.spec_20, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far04.spec_20, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far04.spec_20, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far04.spec_20, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far04.spec_20, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far04.spec_20, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far01.leaf_21_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far01.spec_21, qVal]; norm_num
        hLS := by simpa only [CertFar.Far01.spec_21, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far01.spec_21, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far01.spec_21, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far01.spec_21, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far01.spec_21, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far01.spec_21, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far01.spec_21, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far01.spec_21, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far01.spec_21, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 80) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far04.leaf_22_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far04.spec_22, qVal]; norm_num
          hLS := by simpa only [CertFar.Far04.spec_22, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far04.spec_22, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far04.spec_22, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far04.spec_22, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far04.spec_22, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far04.spec_22, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far04.spec_22, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far04.spec_22, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far04.spec_22, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far29.leaf_23_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far29.spec_23, qVal]; norm_num
            hLS := by simpa only [CertFar.Far29.spec_23, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far29.spec_23, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far29.spec_23, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far29.spec_23, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far29.spec_23, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far29.spec_23, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far29.spec_23, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far29.spec_23, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far29.spec_23, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far28.leaf_24_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far28.spec_24, qVal]; norm_num
              hLS := by simpa only [CertFar.Far28.spec_24, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far28.spec_24, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far28.spec_24, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far28.spec_24, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far28.spec_24, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far28.spec_24, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far28.spec_24, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far28.spec_24, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far28.spec_24, qVal]; norm_num
            }
          ·
            rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_5 | hr1_ge_5
            ·
              exact CertFar.Far18.leaf_25_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far18.spec_25, qVal]; norm_num
                hLS := by simpa only [CertFar.Far18.spec_25, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far18.spec_25, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far18.spec_25, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far18.spec_25, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far18.spec_25, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far18.spec_25, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far18.spec_25, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far18.spec_25, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far18.spec_25, qVal]; norm_num
              }
            ·
              exact CertFar.Far23.leaf_26_impossible {
                huDen := by decide
                hdLoDen := by decide
                hdHiDen := by decide
                hl1Den := by decide
                hh1Den := by decide
                hh2Den := by decide
                hu_gt_half := by simp only [CertFar.Far23.spec_26, qVal]; norm_num
                hLS := by simpa only [CertFar.Far23.spec_26, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
                hD4_pos := hD4_pos
                hD4_lo := by simp only [CertFar.Far23.spec_26, qVal]; linarith
                hD4_hi := by simp only [CertFar.Far23.spec_26, qVal]; linarith
                hr1_lo := by simp only [CertFar.Far23.spec_26, qVal]; linarith [norm_nonneg (T.rho 1)]
                hr1_hi := by simp only [CertFar.Far23.spec_26, qVal]; linarith
                hr2_hi := by simp only [CertFar.Far23.spec_26, qVal]; linarith
                hl1_nn := by simp only [CertFar.Far23.spec_26, qVal]; norm_num
                hh1_nn := by simp only [CertFar.Far23.spec_26, qVal]; norm_num
                hh2_nn := by simp only [CertFar.Far23.spec_26, qVal]; norm_num
              }

private lemma band_4_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 1000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 200000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far17.leaf_27_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far17.spec_27, qVal]; norm_num
      hLS := by simpa only [CertFar.Far17.spec_27, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far17.spec_27, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far17.spec_27, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far17.spec_27, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far17.spec_27, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far17.spec_27, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far17.spec_27, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far17.spec_27, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far17.spec_27, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far26.leaf_28_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far26.spec_28, qVal]; norm_num
        hLS := by simpa only [CertFar.Far26.spec_28, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far26.spec_28, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far26.spec_28, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far26.spec_28, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far26.spec_28, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far26.spec_28, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far26.spec_28, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far26.spec_28, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far26.spec_28, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far13.leaf_29_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far13.spec_29, qVal]; norm_num
          hLS := by simpa only [CertFar.Far13.spec_29, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far13.spec_29, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far13.spec_29, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far13.spec_29, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far13.spec_29, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far13.spec_29, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far13.spec_29, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far13.spec_29, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far13.spec_29, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far22.leaf_30_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far22.spec_30, qVal]; norm_num
            hLS := by simpa only [CertFar.Far22.spec_30, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far22.spec_30, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far22.spec_30, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far22.spec_30, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far22.spec_30, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far22.spec_30, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far22.spec_30, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far22.spec_30, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far22.spec_30, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far25.leaf_31_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far25.spec_31, qVal]; norm_num
              hLS := by simpa only [CertFar.Far25.spec_31, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far25.spec_31, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far25.spec_31, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far25.spec_31, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far25.spec_31, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far25.spec_31, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far25.spec_31, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far25.spec_31, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far25.spec_31, qVal]; norm_num
            }
          ·
            exact CertFar.Far27.leaf_32_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far27.spec_32, qVal]; norm_num
              hLS := by simpa only [CertFar.Far27.spec_32, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far27.spec_32, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far27.spec_32, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far27.spec_32, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far27.spec_32, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far27.spec_32, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far27.spec_32, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far27.spec_32, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far27.spec_32, qVal]; norm_num
            }

private lemma band_5_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 200000 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 1000000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far03.leaf_33_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far03.spec_33, qVal]; norm_num
      hLS := by simpa only [CertFar.Far03.spec_33, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far03.spec_33, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far03.spec_33, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far03.spec_33, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far03.spec_33, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far03.spec_33, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far03.spec_33, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far03.spec_33, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far03.spec_33, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far02.leaf_34_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far02.spec_34, qVal]; norm_num
        hLS := by simpa only [CertFar.Far02.spec_34, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far02.spec_34, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far02.spec_34, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far02.spec_34, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far02.spec_34, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far02.spec_34, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far02.spec_34, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far02.spec_34, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far02.spec_34, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far05.leaf_35_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far05.spec_35, qVal]; norm_num
          hLS := by simpa only [CertFar.Far05.spec_35, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far05.spec_35, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far05.spec_35, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far05.spec_35, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far05.spec_35, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far05.spec_35, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far05.spec_35, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far05.spec_35, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far05.spec_35, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far21.leaf_36_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far21.spec_36, qVal]; norm_num
            hLS := by simpa only [CertFar.Far21.spec_36, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far21.spec_36, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far21.spec_36, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far21.spec_36, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far21.spec_36, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far21.spec_36, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far21.spec_36, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far21.spec_36, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far21.spec_36, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far31.leaf_37_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far31.spec_37, qVal]; norm_num
              hLS := by simpa only [CertFar.Far31.spec_37, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far31.spec_37, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far31.spec_37, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far31.spec_37, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far31.spec_37, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far31.spec_37, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far31.spec_37, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far31.spec_37, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far31.spec_37, qVal]; norm_num
            }
          ·
            exact CertFar.Far32.leaf_38_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far32.spec_38, qVal]; norm_num
              hLS := by simpa only [CertFar.Far32.spec_38, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far32.spec_38, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far32.spec_38, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far32.spec_38, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far32.spec_38, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far32.spec_38, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far32.spec_38, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far32.spec_38, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far32.spec_38, qVal]; norm_num
            }

private lemma band_6_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 1000000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 62500)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far14.leaf_39_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far14.spec_39, qVal]; norm_num
      hLS := by simpa only [CertFar.Far14.spec_39, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far14.spec_39, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far14.spec_39, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far14.spec_39, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far14.spec_39, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far14.spec_39, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far14.spec_39, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far14.spec_39, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far14.spec_39, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far20.leaf_40_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far20.spec_40, qVal]; norm_num
        hLS := by simpa only [CertFar.Far20.spec_40, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far20.spec_40, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far20.spec_40, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far20.spec_40, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far20.spec_40, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far20.spec_40, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far20.spec_40, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far20.spec_40, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far20.spec_40, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far08.leaf_41_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far08.spec_41, qVal]; norm_num
          hLS := by simpa only [CertFar.Far08.spec_41, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far08.spec_41, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far08.spec_41, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far08.spec_41, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far08.spec_41, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far08.spec_41, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far08.spec_41, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far08.spec_41, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far08.spec_41, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far20.leaf_42_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far20.spec_42, qVal]; norm_num
            hLS := by simpa only [CertFar.Far20.spec_42, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far20.spec_42, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far20.spec_42, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far20.spec_42, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far20.spec_42, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far20.spec_42, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far20.spec_42, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far20.spec_42, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far20.spec_42, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far22.leaf_43_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far22.spec_43, qVal]; norm_num
              hLS := by simpa only [CertFar.Far22.spec_43, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far22.spec_43, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far22.spec_43, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far22.spec_43, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far22.spec_43, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far22.spec_43, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far22.spec_43, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far22.spec_43, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far22.spec_43, qVal]; norm_num
            }
          ·
            exact CertFar.Far31.leaf_44_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far31.spec_44, qVal]; norm_num
              hLS := by simpa only [CertFar.Far31.spec_44, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far31.spec_44, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far31.spec_44, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far31.spec_44, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far31.spec_44, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far31.spec_44, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far31.spec_44, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far31.spec_44, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far31.spec_44, qVal]; norm_num
            }

private lemma band_7_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 62500 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 100000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far02.leaf_45_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far02.spec_45, qVal]; norm_num
      hLS := by simpa only [CertFar.Far02.spec_45, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far02.spec_45, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far02.spec_45, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far02.spec_45, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far02.spec_45, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far02.spec_45, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far02.spec_45, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far02.spec_45, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far02.spec_45, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far09.leaf_46_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far09.spec_46, qVal]; norm_num
        hLS := by simpa only [CertFar.Far09.spec_46, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far09.spec_46, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far09.spec_46, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far09.spec_46, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far09.spec_46, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far09.spec_46, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far09.spec_46, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far09.spec_46, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far09.spec_46, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far28.leaf_47_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far28.spec_47, qVal]; norm_num
          hLS := by simpa only [CertFar.Far28.spec_47, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far28.spec_47, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far28.spec_47, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far28.spec_47, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far28.spec_47, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far28.spec_47, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far28.spec_47, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far28.spec_47, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far28.spec_47, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far14.leaf_48_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far14.spec_48, qVal]; norm_num
            hLS := by simpa only [CertFar.Far14.spec_48, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far14.spec_48, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far14.spec_48, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far14.spec_48, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far14.spec_48, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far14.spec_48, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far14.spec_48, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far14.spec_48, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far14.spec_48, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far30.leaf_49_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far30.spec_49, qVal]; norm_num
              hLS := by simpa only [CertFar.Far30.spec_49, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far30.spec_49, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far30.spec_49, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far30.spec_49, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far30.spec_49, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far30.spec_49, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far30.spec_49, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far30.spec_49, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far30.spec_49, qVal]; norm_num
            }
          ·
            exact CertFar.Far30.leaf_50_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far30.spec_50, qVal]; norm_num
              hLS := by simpa only [CertFar.Far30.spec_50, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far30.spec_50, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far30.spec_50, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far30.spec_50, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far30.spec_50, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far30.spec_50, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far30.spec_50, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far30.spec_50, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far30.spec_50, qVal]; norm_num
            }

private lemma band_8_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 100000 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 200000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far05.leaf_51_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_51, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_51, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_51, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_51, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_51, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_51, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_51, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_51, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_51, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_51, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far24.leaf_52_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far24.spec_52, qVal]; norm_num
        hLS := by simpa only [CertFar.Far24.spec_52, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far24.spec_52, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far24.spec_52, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far24.spec_52, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far24.spec_52, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far24.spec_52, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far24.spec_52, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far24.spec_52, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far24.spec_52, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far23.leaf_53_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far23.spec_53, qVal]; norm_num
          hLS := by simpa only [CertFar.Far23.spec_53, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far23.spec_53, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far23.spec_53, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far23.spec_53, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far23.spec_53, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far23.spec_53, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far23.spec_53, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far23.spec_53, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far23.spec_53, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far21.leaf_54_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far21.spec_54, qVal]; norm_num
            hLS := by simpa only [CertFar.Far21.spec_54, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far21.spec_54, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far21.spec_54, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far21.spec_54, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far21.spec_54, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far21.spec_54, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far21.spec_54, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far21.spec_54, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far21.spec_54, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far13.leaf_55_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far13.spec_55, qVal]; norm_num
              hLS := by simpa only [CertFar.Far13.spec_55, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far13.spec_55, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far13.spec_55, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far13.spec_55, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far13.spec_55, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far13.spec_55, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far13.spec_55, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far13.spec_55, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far13.spec_55, qVal]; norm_num
            }
          ·
            exact CertFar.Far22.leaf_56_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far22.spec_56, qVal]; norm_num
              hLS := by simpa only [CertFar.Far22.spec_56, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far22.spec_56, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far22.spec_56, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far22.spec_56, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far22.spec_56, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far22.spec_56, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far22.spec_56, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far22.spec_56, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far22.spec_56, qVal]; norm_num
            }

private lemma band_9_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 200000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 10000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far12.leaf_57_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far12.spec_57, qVal]; norm_num
      hLS := by simpa only [CertFar.Far12.spec_57, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far12.spec_57, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far12.spec_57, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far12.spec_57, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far12.spec_57, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far12.spec_57, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far12.spec_57, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far12.spec_57, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far12.spec_57, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far19.leaf_58_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far19.spec_58, qVal]; norm_num
        hLS := by simpa only [CertFar.Far19.spec_58, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far19.spec_58, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far19.spec_58, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far19.spec_58, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far19.spec_58, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far19.spec_58, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far19.spec_58, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far19.spec_58, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far19.spec_58, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far01.leaf_59_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far01.spec_59, qVal]; norm_num
          hLS := by simpa only [CertFar.Far01.spec_59, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far01.spec_59, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far01.spec_59, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far01.spec_59, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far01.spec_59, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far01.spec_59, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far01.spec_59, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far01.spec_59, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far01.spec_59, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far17.leaf_60_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far17.spec_60, qVal]; norm_num
            hLS := by simpa only [CertFar.Far17.spec_60, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far17.spec_60, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far17.spec_60, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far17.spec_60, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far17.spec_60, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far17.spec_60, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far17.spec_60, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far17.spec_60, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far17.spec_60, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far25.leaf_61_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far25.spec_61, qVal]; norm_num
              hLS := by simpa only [CertFar.Far25.spec_61, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far25.spec_61, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far25.spec_61, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far25.spec_61, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far25.spec_61, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far25.spec_61, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far25.spec_61, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far25.spec_61, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far25.spec_61, qVal]; norm_num
            }
          ·
            exact CertFar.Far26.leaf_62_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far26.spec_62, qVal]; norm_num
              hLS := by simpa only [CertFar.Far26.spec_62, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far26.spec_62, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far26.spec_62, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far26.spec_62, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far26.spec_62, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far26.spec_62, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far26.spec_62, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far26.spec_62, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far26.spec_62, qVal]; norm_num
            }

private lemma band_10_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 10000 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 50000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far13.leaf_63_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far13.spec_63, qVal]; norm_num
      hLS := by simpa only [CertFar.Far13.spec_63, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far13.spec_63, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far13.spec_63, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far13.spec_63, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far13.spec_63, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far13.spec_63, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far13.spec_63, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far13.spec_63, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far13.spec_63, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far26.leaf_64_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far26.spec_64, qVal]; norm_num
        hLS := by simpa only [CertFar.Far26.spec_64, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far26.spec_64, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far26.spec_64, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far26.spec_64, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far26.spec_64, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far26.spec_64, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far26.spec_64, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far26.spec_64, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far26.spec_64, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far24.leaf_65_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far24.spec_65, qVal]; norm_num
          hLS := by simpa only [CertFar.Far24.spec_65, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far24.spec_65, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far24.spec_65, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far24.spec_65, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far24.spec_65, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far24.spec_65, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far24.spec_65, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far24.spec_65, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far24.spec_65, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far18.leaf_66_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far18.spec_66, qVal]; norm_num
            hLS := by simpa only [CertFar.Far18.spec_66, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far18.spec_66, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far18.spec_66, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far18.spec_66, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far18.spec_66, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far18.spec_66, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far18.spec_66, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far18.spec_66, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far18.spec_66, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far30.leaf_67_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far30.spec_67, qVal]; norm_num
              hLS := by simpa only [CertFar.Far30.spec_67, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far30.spec_67, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far30.spec_67, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far30.spec_67, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far30.spec_67, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far30.spec_67, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far30.spec_67, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far30.spec_67, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far30.spec_67, qVal]; norm_num
            }
          ·
            exact CertFar.Far36.leaf_68_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far36.spec_68, qVal]; norm_num
              hLS := by simpa only [CertFar.Far36.spec_68, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far36.spec_68, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far36.spec_68, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far36.spec_68, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far36.spec_68, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far36.spec_68, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far36.spec_68, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far36.spec_68, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far36.spec_68, qVal]; norm_num
            }

private lemma band_11_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 50000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 3125)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far06.leaf_69_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far06.spec_69, qVal]; norm_num
      hLS := by simpa only [CertFar.Far06.spec_69, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far06.spec_69, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far06.spec_69, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far06.spec_69, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far06.spec_69, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far06.spec_69, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far06.spec_69, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far06.spec_69, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far06.spec_69, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far07.leaf_70_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far07.spec_70, qVal]; norm_num
        hLS := by simpa only [CertFar.Far07.spec_70, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far07.spec_70, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far07.spec_70, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far07.spec_70, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far07.spec_70, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far07.spec_70, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far07.spec_70, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far07.spec_70, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far07.spec_70, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far15.leaf_71_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far15.spec_71, qVal]; norm_num
          hLS := by simpa only [CertFar.Far15.spec_71, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far15.spec_71, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far15.spec_71, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far15.spec_71, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far15.spec_71, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far15.spec_71, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far15.spec_71, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far15.spec_71, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far15.spec_71, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far32.leaf_72_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far32.spec_72, qVal]; norm_num
            hLS := by simpa only [CertFar.Far32.spec_72, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far32.spec_72, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far32.spec_72, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far32.spec_72, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far32.spec_72, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far32.spec_72, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far32.spec_72, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far32.spec_72, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far32.spec_72, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far06.leaf_73_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far06.spec_73, qVal]; norm_num
              hLS := by simpa only [CertFar.Far06.spec_73, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far06.spec_73, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far06.spec_73, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far06.spec_73, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far06.spec_73, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far06.spec_73, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far06.spec_73, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far06.spec_73, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far06.spec_73, qVal]; norm_num
            }
          ·
            exact CertFar.Far35.leaf_74_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far35.spec_74, qVal]; norm_num
              hLS := by simpa only [CertFar.Far35.spec_74, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far35.spec_74, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far35.spec_74, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far35.spec_74, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far35.spec_74, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far35.spec_74, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far35.spec_74, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far35.spec_74, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far35.spec_74, qVal]; norm_num
            }

private lemma band_12_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 3125 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 5000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far16.leaf_75_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far16.spec_75, qVal]; norm_num
      hLS := by simpa only [CertFar.Far16.spec_75, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far16.spec_75, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far16.spec_75, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far16.spec_75, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far16.spec_75, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far16.spec_75, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far16.spec_75, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far16.spec_75, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far16.spec_75, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far05.leaf_76_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far05.spec_76, qVal]; norm_num
        hLS := by simpa only [CertFar.Far05.spec_76, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far05.spec_76, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far05.spec_76, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far05.spec_76, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far05.spec_76, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far05.spec_76, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far05.spec_76, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far05.spec_76, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far05.spec_76, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far24.leaf_77_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far24.spec_77, qVal]; norm_num
          hLS := by simpa only [CertFar.Far24.spec_77, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far24.spec_77, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far24.spec_77, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far24.spec_77, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far24.spec_77, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far24.spec_77, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far24.spec_77, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far24.spec_77, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far24.spec_77, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far31.leaf_78_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far31.spec_78, qVal]; norm_num
            hLS := by simpa only [CertFar.Far31.spec_78, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far31.spec_78, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far31.spec_78, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far31.spec_78, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far31.spec_78, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far31.spec_78, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far31.spec_78, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far31.spec_78, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far31.spec_78, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far35.leaf_79_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far35.spec_79, qVal]; norm_num
              hLS := by simpa only [CertFar.Far35.spec_79, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far35.spec_79, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far35.spec_79, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far35.spec_79, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far35.spec_79, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far35.spec_79, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far35.spec_79, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far35.spec_79, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far35.spec_79, qVal]; norm_num
            }
          ·
            exact CertFar.Far18.leaf_80_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far18.spec_80, qVal]; norm_num
              hLS := by simpa only [CertFar.Far18.spec_80, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far18.spec_80, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far18.spec_80, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far18.spec_80, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far18.spec_80, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far18.spec_80, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far18.spec_80, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far18.spec_80, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far18.spec_80, qVal]; norm_num
            }

private lemma band_13_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 5000 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 10000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far14.leaf_81_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far14.spec_81, qVal]; norm_num
      hLS := by simpa only [CertFar.Far14.spec_81, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far14.spec_81, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far14.spec_81, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far14.spec_81, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far14.spec_81, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far14.spec_81, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far14.spec_81, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far14.spec_81, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far14.spec_81, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far34.leaf_82_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far34.spec_82, qVal]; norm_num
        hLS := by simpa only [CertFar.Far34.spec_82, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far34.spec_82, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far34.spec_82, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far34.spec_82, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far34.spec_82, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far34.spec_82, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far34.spec_82, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far34.spec_82, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far34.spec_82, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far26.leaf_83_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far26.spec_83, qVal]; norm_num
          hLS := by simpa only [CertFar.Far26.spec_83, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far26.spec_83, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far26.spec_83, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far26.spec_83, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far26.spec_83, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far26.spec_83, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far26.spec_83, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far26.spec_83, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far26.spec_83, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far27.leaf_84_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far27.spec_84, qVal]; norm_num
            hLS := by simpa only [CertFar.Far27.spec_84, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far27.spec_84, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far27.spec_84, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far27.spec_84, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far27.spec_84, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far27.spec_84, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far27.spec_84, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far27.spec_84, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far27.spec_84, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far04.leaf_85_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far04.spec_85, qVal]; norm_num
              hLS := by simpa only [CertFar.Far04.spec_85, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far04.spec_85, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far04.spec_85, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far04.spec_85, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far04.spec_85, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far04.spec_85, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far04.spec_85, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far04.spec_85, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far04.spec_85, qVal]; norm_num
            }
          ·
            exact CertFar.Far21.leaf_86_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far21.spec_86, qVal]; norm_num
              hLS := by simpa only [CertFar.Far21.spec_86, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far21.spec_86, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far21.spec_86, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far21.spec_86, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far21.spec_86, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far21.spec_86, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far21.spec_86, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far21.spec_86, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far21.spec_86, qVal]; norm_num
            }

private lemma band_14_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 10000 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 500)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far10.leaf_87_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_87, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_87, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_87, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_87, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_87, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_87, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_87, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_87, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_87, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_87, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far34.leaf_88_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far34.spec_88, qVal]; norm_num
        hLS := by simpa only [CertFar.Far34.spec_88, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far34.spec_88, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far34.spec_88, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far34.spec_88, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far34.spec_88, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far34.spec_88, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far34.spec_88, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far34.spec_88, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far34.spec_88, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far19.leaf_89_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far19.spec_89, qVal]; norm_num
          hLS := by simpa only [CertFar.Far19.spec_89, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far19.spec_89, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far19.spec_89, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far19.spec_89, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far19.spec_89, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far19.spec_89, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far19.spec_89, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far19.spec_89, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far19.spec_89, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far12.leaf_90_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far12.spec_90, qVal]; norm_num
            hLS := by simpa only [CertFar.Far12.spec_90, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far12.spec_90, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far12.spec_90, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far12.spec_90, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far12.spec_90, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far12.spec_90, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far12.spec_90, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far12.spec_90, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far12.spec_90, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far33.leaf_91_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far33.spec_91, qVal]; norm_num
              hLS := by simpa only [CertFar.Far33.spec_91, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far33.spec_91, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far33.spec_91, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far33.spec_91, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far33.spec_91, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far33.spec_91, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far33.spec_91, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far33.spec_91, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far33.spec_91, qVal]; norm_num
            }
          ·
            exact CertFar.Far34.leaf_92_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far34.spec_92, qVal]; norm_num
              hLS := by simpa only [CertFar.Far34.spec_92, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far34.spec_92, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far34.spec_92, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far34.spec_92, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far34.spec_92, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far34.spec_92, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far34.spec_92, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far34.spec_92, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far34.spec_92, qVal]; norm_num
            }

private lemma band_15_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 500 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 2500)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far07.leaf_93_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far07.spec_93, qVal]; norm_num
      hLS := by simpa only [CertFar.Far07.spec_93, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far07.spec_93, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far07.spec_93, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far07.spec_93, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far07.spec_93, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far07.spec_93, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far07.spec_93, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far07.spec_93, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far07.spec_93, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far10.leaf_94_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far10.spec_94, qVal]; norm_num
        hLS := by simpa only [CertFar.Far10.spec_94, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far10.spec_94, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far10.spec_94, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far10.spec_94, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far10.spec_94, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far10.spec_94, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far10.spec_94, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far10.spec_94, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far10.spec_94, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far21.leaf_95_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far21.spec_95, qVal]; norm_num
          hLS := by simpa only [CertFar.Far21.spec_95, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far21.spec_95, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far21.spec_95, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far21.spec_95, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far21.spec_95, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far21.spec_95, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far21.spec_95, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far21.spec_95, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far21.spec_95, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far36.leaf_96_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far36.spec_96, qVal]; norm_num
            hLS := by simpa only [CertFar.Far36.spec_96, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far36.spec_96, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far36.spec_96, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far36.spec_96, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far36.spec_96, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far36.spec_96, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far36.spec_96, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far36.spec_96, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far36.spec_96, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far36.leaf_97_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far36.spec_97, qVal]; norm_num
              hLS := by simpa only [CertFar.Far36.spec_97, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far36.spec_97, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far36.spec_97, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far36.spec_97, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far36.spec_97, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far36.spec_97, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far36.spec_97, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far36.spec_97, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far36.spec_97, qVal]; norm_num
            }
          ·
            exact CertFar.Far04.leaf_98_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far04.spec_98, qVal]; norm_num
              hLS := by simpa only [CertFar.Far04.spec_98, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far04.spec_98, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far04.spec_98, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far04.spec_98, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far04.spec_98, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far04.spec_98, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far04.spec_98, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far04.spec_98, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far04.spec_98, qVal]; norm_num
            }

private lemma band_16_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 2500 ≤ T.D4)
    (hdhi : T.D4 ≤ (13 : ℝ) / 2000)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far08.leaf_99_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far08.spec_99, qVal]; norm_num
      hLS := by simpa only [CertFar.Far08.spec_99, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far08.spec_99, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far08.spec_99, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far08.spec_99, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far08.spec_99, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far08.spec_99, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far08.spec_99, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far08.spec_99, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far08.spec_99, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far32.leaf_100_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far32.spec_100, qVal]; norm_num
        hLS := by simpa only [CertFar.Far32.spec_100, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far32.spec_100, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far32.spec_100, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far32.spec_100, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far32.spec_100, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far32.spec_100, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far32.spec_100, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far32.spec_100, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far32.spec_100, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far34.leaf_101_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far34.spec_101, qVal]; norm_num
          hLS := by simpa only [CertFar.Far34.spec_101, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far34.spec_101, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far34.spec_101, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far34.spec_101, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far34.spec_101, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far34.spec_101, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far34.spec_101, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far34.spec_101, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far34.spec_101, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far35.leaf_102_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far35.spec_102, qVal]; norm_num
            hLS := by simpa only [CertFar.Far35.spec_102, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far35.spec_102, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far35.spec_102, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far35.spec_102, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far35.spec_102, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far35.spec_102, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far35.spec_102, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far35.spec_102, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far35.spec_102, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far29.leaf_103_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far29.spec_103, qVal]; norm_num
              hLS := by simpa only [CertFar.Far29.spec_103, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far29.spec_103, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far29.spec_103, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far29.spec_103, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far29.spec_103, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far29.spec_103, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far29.spec_103, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far29.spec_103, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far29.spec_103, qVal]; norm_num
            }
          ·
            exact CertFar.Far25.leaf_104_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far25.spec_104, qVal]; norm_num
              hLS := by simpa only [CertFar.Far25.spec_104, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far25.spec_104, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far25.spec_104, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far25.spec_104, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far25.spec_104, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far25.spec_104, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far25.spec_104, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far25.spec_104, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far25.spec_104, qVal]; norm_num
            }

private lemma band_17_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (13 : ℝ) / 2000 ≤ T.D4)
    (hdhi : T.D4 ≤ (3 : ℝ) / 250)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far12.leaf_105_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far12.spec_105, qVal]; norm_num
      hLS := by simpa only [CertFar.Far12.spec_105, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far12.spec_105, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far12.spec_105, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far12.spec_105, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far12.spec_105, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far12.spec_105, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far12.spec_105, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far12.spec_105, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far12.spec_105, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far23.leaf_106_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far23.spec_106, qVal]; norm_num
        hLS := by simpa only [CertFar.Far23.spec_106, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far23.spec_106, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far23.spec_106, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far23.spec_106, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far23.spec_106, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far23.spec_106, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far23.spec_106, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far23.spec_106, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far23.spec_106, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far27.leaf_107_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far27.spec_107, qVal]; norm_num
          hLS := by simpa only [CertFar.Far27.spec_107, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far27.spec_107, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far27.spec_107, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far27.spec_107, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far27.spec_107, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far27.spec_107, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far27.spec_107, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far27.spec_107, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far27.spec_107, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far15.leaf_108_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far15.spec_108, qVal]; norm_num
            hLS := by simpa only [CertFar.Far15.spec_108, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far15.spec_108, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far15.spec_108, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far15.spec_108, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far15.spec_108, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far15.spec_108, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far15.spec_108, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far15.spec_108, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far15.spec_108, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far31.leaf_109_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far31.spec_109, qVal]; norm_num
              hLS := by simpa only [CertFar.Far31.spec_109, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far31.spec_109, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far31.spec_109, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far31.spec_109, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far31.spec_109, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far31.spec_109, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far31.spec_109, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far31.spec_109, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far31.spec_109, qVal]; norm_num
            }
          ·
            exact CertFar.Far08.leaf_110_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far08.spec_110, qVal]; norm_num
              hLS := by simpa only [CertFar.Far08.spec_110, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far08.spec_110, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far08.spec_110, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far08.spec_110, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far08.spec_110, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far08.spec_110, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far08.spec_110, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far08.spec_110, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far08.spec_110, qVal]; norm_num
            }

private lemma band_18_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (3 : ℝ) / 250 ≤ T.D4)
    (hdhi : T.D4 ≤ (11 : ℝ) / 500)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far11.leaf_111_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_111, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_111, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_111, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_111, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_111, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_111, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_111, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_111, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_111, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_111, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far02.leaf_112_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far02.spec_112, qVal]; norm_num
        hLS := by simpa only [CertFar.Far02.spec_112, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far02.spec_112, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far02.spec_112, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far02.spec_112, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far02.spec_112, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far02.spec_112, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far02.spec_112, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far02.spec_112, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far02.spec_112, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far33.leaf_113_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far33.spec_113, qVal]; norm_num
          hLS := by simpa only [CertFar.Far33.spec_113, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far33.spec_113, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far33.spec_113, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far33.spec_113, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far33.spec_113, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far33.spec_113, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far33.spec_113, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far33.spec_113, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far33.spec_113, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far28.leaf_114_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far28.spec_114, qVal]; norm_num
            hLS := by simpa only [CertFar.Far28.spec_114, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far28.spec_114, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far28.spec_114, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far28.spec_114, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far28.spec_114, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far28.spec_114, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far28.spec_114, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far28.spec_114, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far28.spec_114, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far18.leaf_115_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far18.spec_115, qVal]; norm_num
              hLS := by simpa only [CertFar.Far18.spec_115, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far18.spec_115, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far18.spec_115, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far18.spec_115, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far18.spec_115, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far18.spec_115, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far18.spec_115, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far18.spec_115, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far18.spec_115, qVal]; norm_num
            }
          ·
            exact CertFar.Far09.leaf_116_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far09.spec_116, qVal]; norm_num
              hLS := by simpa only [CertFar.Far09.spec_116, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far09.spec_116, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far09.spec_116, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far09.spec_116, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far09.spec_116, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far09.spec_116, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far09.spec_116, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far09.spec_116, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far09.spec_116, qVal]; norm_num
            }

private lemma band_19_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (11 : ℝ) / 500 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ) / 25)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 40) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far09.leaf_117_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far09.spec_117, qVal]; norm_num
      hLS := by simpa only [CertFar.Far09.spec_117, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far09.spec_117, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far09.spec_117, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far09.spec_117, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far09.spec_117, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far09.spec_117, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far09.spec_117, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far09.spec_117, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far09.spec_117, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far17.leaf_118_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far17.spec_118, qVal]; norm_num
        hLS := by simpa only [CertFar.Far17.spec_118, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far17.spec_118, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far17.spec_118, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far17.spec_118, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far17.spec_118, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far17.spec_118, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far17.spec_118, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far17.spec_118, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far17.spec_118, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 25) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far16.leaf_119_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far16.spec_119, qVal]; norm_num
          hLS := by simpa only [CertFar.Far16.spec_119, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far16.spec_119, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far16.spec_119, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far16.spec_119, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far16.spec_119, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far16.spec_119, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far16.spec_119, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far16.spec_119, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far16.spec_119, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far22.leaf_120_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far22.spec_120, qVal]; norm_num
            hLS := by simpa only [CertFar.Far22.spec_120, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far22.spec_120, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far22.spec_120, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far22.spec_120, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far22.spec_120, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far22.spec_120, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far22.spec_120, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far22.spec_120, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far22.spec_120, qVal]; norm_num
          }
        ·
          rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 50) with hr1_le_4 | hr1_ge_4
          ·
            exact CertFar.Far17.leaf_121_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far17.spec_121, qVal]; norm_num
              hLS := by simpa only [CertFar.Far17.spec_121, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far17.spec_121, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far17.spec_121, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far17.spec_121, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far17.spec_121, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far17.spec_121, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far17.spec_121, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far17.spec_121, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far17.spec_121, qVal]; norm_num
            }
          ·
            exact CertFar.Far07.leaf_122_impossible {
              huDen := by decide
              hdLoDen := by decide
              hdHiDen := by decide
              hl1Den := by decide
              hh1Den := by decide
              hh2Den := by decide
              hu_gt_half := by simp only [CertFar.Far07.spec_122, qVal]; norm_num
              hLS := by simpa only [CertFar.Far07.spec_122, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
              hD4_pos := hD4_pos
              hD4_lo := by simp only [CertFar.Far07.spec_122, qVal]; linarith
              hD4_hi := by simp only [CertFar.Far07.spec_122, qVal]; linarith
              hr1_lo := by simp only [CertFar.Far07.spec_122, qVal]; linarith [norm_nonneg (T.rho 1)]
              hr1_hi := by simp only [CertFar.Far07.spec_122, qVal]; linarith
              hr2_hi := by simp only [CertFar.Far07.spec_122, qVal]; linarith
              hl1_nn := by simp only [CertFar.Far07.spec_122, qVal]; norm_num
              hh1_nn := by simp only [CertFar.Far07.spec_122, qVal]; norm_num
              hh2_nn := by simp only [CertFar.Far07.spec_122, qVal]; norm_num
            }

private lemma band_20_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (1 : ℝ) / 25 ≤ T.D4)
    (hdhi : T.D4 ≤ (2 : ℝ) / 25)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 250) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far11.leaf_123_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_123, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_123, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_123, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_123, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_123, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_123, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_123, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_123, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_123, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_123, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((73 : ℝ) / 2000) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far36.leaf_124_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far36.spec_124, qVal]; norm_num
        hLS := by simpa only [CertFar.Far36.spec_124, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far36.spec_124, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far36.spec_124, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far36.spec_124, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far36.spec_124, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far36.spec_124, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far36.spec_124, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far36.spec_124, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far36.spec_124, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far23.leaf_125_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far23.spec_125, qVal]; norm_num
          hLS := by simpa only [CertFar.Far23.spec_125, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far23.spec_125, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far23.spec_125, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far23.spec_125, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far23.spec_125, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far23.spec_125, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far23.spec_125, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far23.spec_125, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far23.spec_125, qVal]; norm_num
        }
      ·
        rcases le_total ‖T.rho 1‖ ((13 : ℝ) / 200) with hr1_le_3 | hr1_ge_3
        ·
          exact CertFar.Far20.leaf_126_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far20.spec_126, qVal]; norm_num
            hLS := by simpa only [CertFar.Far20.spec_126, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far20.spec_126, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far20.spec_126, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far20.spec_126, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far20.spec_126, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far20.spec_126, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far20.spec_126, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far20.spec_126, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far20.spec_126, qVal]; norm_num
          }
        ·
          exact CertFar.Far28.leaf_127_impossible {
            huDen := by decide
            hdLoDen := by decide
            hdHiDen := by decide
            hl1Den := by decide
            hh1Den := by decide
            hh2Den := by decide
            hu_gt_half := by simp only [CertFar.Far28.spec_127, qVal]; norm_num
            hLS := by simpa only [CertFar.Far28.spec_127, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
            hD4_pos := hD4_pos
            hD4_lo := by simp only [CertFar.Far28.spec_127, qVal]; linarith
            hD4_hi := by simp only [CertFar.Far28.spec_127, qVal]; linarith
            hr1_lo := by simp only [CertFar.Far28.spec_127, qVal]; linarith [norm_nonneg (T.rho 1)]
            hr1_hi := by simp only [CertFar.Far28.spec_127, qVal]; linarith
            hr2_hi := by simp only [CertFar.Far28.spec_127, qVal]; linarith
            hl1_nn := by simp only [CertFar.Far28.spec_127, qVal]; norm_num
            hh1_nn := by simp only [CertFar.Far28.spec_127, qVal]; norm_num
            hh2_nn := by simp only [CertFar.Far28.spec_127, qVal]; norm_num
          }

private lemma band_21_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (2 : ℝ) / 25 ≤ T.D4)
    (hdhi : T.D4 ≤ (4 : ℝ) / 25)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((7 : ℝ) / 250) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far13.leaf_128_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far13.spec_128, qVal]; norm_num
      hLS := by simpa only [CertFar.Far13.spec_128, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far13.spec_128, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far13.spec_128, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far13.spec_128, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far13.spec_128, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far13.spec_128, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far13.spec_128, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far13.spec_128, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far13.spec_128, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((9 : ℝ) / 200) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far27.leaf_129_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far27.spec_129, qVal]; norm_num
        hLS := by simpa only [CertFar.Far27.spec_129, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far27.spec_129, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far27.spec_129, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far27.spec_129, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far27.spec_129, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far27.spec_129, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far27.spec_129, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far27.spec_129, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far27.spec_129, qVal]; norm_num
      }
    ·
      rcases le_total ‖T.rho 1‖ ((13 : ℝ) / 200) with hr1_le_2 | hr1_ge_2
      ·
        exact CertFar.Far03.leaf_130_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far03.spec_130, qVal]; norm_num
          hLS := by simpa only [CertFar.Far03.spec_130, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far03.spec_130, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far03.spec_130, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far03.spec_130, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far03.spec_130, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far03.spec_130, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far03.spec_130, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far03.spec_130, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far03.spec_130, qVal]; norm_num
        }
      ·
        exact CertFar.Far24.leaf_131_impossible {
          huDen := by decide
          hdLoDen := by decide
          hdHiDen := by decide
          hl1Den := by decide
          hh1Den := by decide
          hh2Den := by decide
          hu_gt_half := by simp only [CertFar.Far24.spec_131, qVal]; norm_num
          hLS := by simpa only [CertFar.Far24.spec_131, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
          hD4_pos := hD4_pos
          hD4_lo := by simp only [CertFar.Far24.spec_131, qVal]; linarith
          hD4_hi := by simp only [CertFar.Far24.spec_131, qVal]; linarith
          hr1_lo := by simp only [CertFar.Far24.spec_131, qVal]; linarith [norm_nonneg (T.rho 1)]
          hr1_hi := by simp only [CertFar.Far24.spec_131, qVal]; linarith
          hr2_hi := by simp only [CertFar.Far24.spec_131, qVal]; linarith
          hl1_nn := by simp only [CertFar.Far24.spec_131, qVal]; norm_num
          hh1_nn := by simp only [CertFar.Far24.spec_131, qVal]; norm_num
          hh2_nn := by simp only [CertFar.Far24.spec_131, qVal]; norm_num
        }

private lemma band_22_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (4 : ℝ) / 25 ≤ T.D4)
    (hdhi : T.D4 ≤ (7 : ℝ) / 20)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 10) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far35.leaf_132_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far35.spec_132, qVal]; norm_num
      hLS := by simpa only [CertFar.Far35.spec_132, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far35.spec_132, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far35.spec_132, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far35.spec_132, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far35.spec_132, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far35.spec_132, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far35.spec_132, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far35.spec_132, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far35.spec_132, qVal]; norm_num
    }
  ·
    exact CertFar.Far29.leaf_133_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far29.spec_133, qVal]; norm_num
      hLS := by simpa only [CertFar.Far29.spec_133, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far29.spec_133, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far29.spec_133, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far29.spec_133, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far29.spec_133, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far29.spec_133, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far29.spec_133, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far29.spec_133, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far29.spec_133, qVal]; norm_num
    }

private lemma band_23_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (7 : ℝ) / 20 ≤ T.D4)
    (hdhi : T.D4 ≤ (13 : ℝ) / 20)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 10) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far11.leaf_134_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far11.spec_134, qVal]; norm_num
      hLS := by simpa only [CertFar.Far11.spec_134, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far11.spec_134, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far11.spec_134, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far11.spec_134, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far11.spec_134, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far11.spec_134, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far11.spec_134, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far11.spec_134, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far11.spec_134, qVal]; norm_num
    }
  ·
    exact CertFar.Far10.leaf_135_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far10.spec_135, qVal]; norm_num
      hLS := by simpa only [CertFar.Far10.spec_135, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far10.spec_135, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far10.spec_135, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far10.spec_135, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far10.spec_135, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far10.spec_135, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far10.spec_135, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far10.spec_135, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far10.spec_135, qVal]; norm_num
    }

private lemma band_24_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (13 : ℝ) / 20 ≤ T.D4)
    (hdhi : T.D4 ≤ (9 : ℝ) / 10)
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 10) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far29.leaf_136_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far29.spec_136, qVal]; norm_num
      hLS := by simpa only [CertFar.Far29.spec_136, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far29.spec_136, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far29.spec_136, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far29.spec_136, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far29.spec_136, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far29.spec_136, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far29.spec_136, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far29.spec_136, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far29.spec_136, qVal]; norm_num
    }
  ·
    exact CertFar.Far05.leaf_137_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far05.spec_137, qVal]; norm_num
      hLS := by simpa only [CertFar.Far05.spec_137, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far05.spec_137, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far05.spec_137, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far05.spec_137, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far05.spec_137, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far05.spec_137, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far05.spec_137, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far05.spec_137, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far05.spec_137, qVal]; norm_num
    }

private lemma band_25_impossible {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4)
    (hdlo : (9 : ℝ) / 10 ≤ T.D4)
    (hdhi : T.D4 ≤ (1 : ℝ))
    (hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000)
    (hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000) : False := by
  rcases le_total ‖T.rho 1‖ ((1 : ℝ) / 20) with hr1_le_0 | hr1_ge_0
  ·
    exact CertFar.Far33.leaf_138_impossible {
      huDen := by decide
      hdLoDen := by decide
      hdHiDen := by decide
      hl1Den := by decide
      hh1Den := by decide
      hh2Den := by decide
      hu_gt_half := by simp only [CertFar.Far33.spec_138, qVal]; norm_num
      hLS := by simpa only [CertFar.Far33.spec_138, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
      hD4_pos := hD4_pos
      hD4_lo := by simp only [CertFar.Far33.spec_138, qVal]; linarith
      hD4_hi := by simp only [CertFar.Far33.spec_138, qVal]; linarith
      hr1_lo := by simp only [CertFar.Far33.spec_138, qVal]; linarith [norm_nonneg (T.rho 1)]
      hr1_hi := by simp only [CertFar.Far33.spec_138, qVal]; linarith
      hr2_hi := by simp only [CertFar.Far33.spec_138, qVal]; linarith
      hl1_nn := by simp only [CertFar.Far33.spec_138, qVal]; norm_num
      hh1_nn := by simp only [CertFar.Far33.spec_138, qVal]; norm_num
      hh2_nn := by simp only [CertFar.Far33.spec_138, qVal]; norm_num
    }
  ·
    rcases le_total ‖T.rho 1‖ ((3 : ℝ) / 25) with hr1_le_1 | hr1_ge_1
    ·
      exact CertFar.Far15.leaf_139_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far15.spec_139, qVal]; norm_num
        hLS := by simpa only [CertFar.Far15.spec_139, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far15.spec_139, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far15.spec_139, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far15.spec_139, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far15.spec_139, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far15.spec_139, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far15.spec_139, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far15.spec_139, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far15.spec_139, qVal]; norm_num
      }
    ·
      exact CertFar.Far06.leaf_140_impossible {
        huDen := by decide
        hdLoDen := by decide
        hdHiDen := by decide
        hl1Den := by decide
        hh1Den := by decide
        hh2Den := by decide
        hu_gt_half := by simp only [CertFar.Far06.spec_140, qVal]; norm_num
        hLS := by simpa only [CertFar.Far06.spec_140, qVal, Int.cast_ofNat, Nat.cast_ofNat] using hLS
        hD4_pos := hD4_pos
        hD4_lo := by simp only [CertFar.Far06.spec_140, qVal]; linarith
        hD4_hi := by simp only [CertFar.Far06.spec_140, qVal]; linarith
        hr1_lo := by simp only [CertFar.Far06.spec_140, qVal]; linarith [norm_nonneg (T.rho 1)]
        hr1_hi := by simp only [CertFar.Far06.spec_140, qVal]; linarith
        hr2_hi := by simp only [CertFar.Far06.spec_140, qVal]; linarith
        hl1_nn := by simp only [CertFar.Far06.spec_140, qVal]; norm_num
        hh1_nn := by simp only [CertFar.Far06.spec_140, qVal]; norm_num
        hh2_nn := by simp only [CertFar.Far06.spec_140, qVal]; norm_num
      }

/-- No linearly stable macrostate at `μ = 699 / 1000` can have `1 / 2500000 ≤ D_4`. -/
theorem far_region_impossible_699 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((699 : ℝ) / 1000) T)
    (hdlo : (1 : ℝ) / 2500000 ≤ T.D4) : False := by
  have hD4_pos : 0 < T.D4 := by linarith
  have hD4_le1 : T.D4 ≤ 1 := T.D4_le_one
  have hu : (1 / 2 : ℝ) < (699 : ℝ) / 1000 := by norm_num
  have hr1 : ‖T.rho 1‖ ≤ (301 : ℝ) / 1000 := by
    have h := OrderBounds.norm_rho_one_le_one_sub_u hu T hLS hD4_pos
    linarith
  have hr2 : ‖T.rho 2‖ ≤ (7019 : ℝ) / 10000 := norm_rho2_le_h2c T hLS hD4_pos
  rcases le_total T.D4 ((3 : ℝ) / 5000) with hd_le_12 | hd_ge_12
  ·
    rcases le_total T.D4 ((1 : ℝ) / 62500) with hd_le_6 | hd_ge_6
    ·
      rcases le_total T.D4 ((3 : ℝ) / 1000000) with hd_le_3 | hd_ge_3
      ·
        rcases le_total T.D4 ((1 : ℝ) / 1000000) with hd_le_1 | hd_ge_1
        ·
          rcases le_total T.D4 ((3 : ℝ) / 5000000) with hd_le_0 | hd_ge_0
          ·
            exact band_0_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_1_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((17 : ℝ) / 10000000) with hd_le_2 | hd_ge_2
          ·
            exact band_2_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_3_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((9 : ℝ) / 1000000) with hd_le_5 | hd_ge_5
        ·
          rcases le_total T.D4 ((1 : ℝ) / 200000) with hd_le_4 | hd_ge_4
          ·
            exact band_4_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_5_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_6_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
    ·
      rcases le_total T.D4 ((1 : ℝ) / 10000) with hd_le_9 | hd_ge_9
      ·
        rcases le_total T.D4 ((11 : ℝ) / 200000) with hd_le_8 | hd_ge_8
        ·
          rcases le_total T.D4 ((3 : ℝ) / 100000) with hd_le_7 | hd_ge_7
          ·
            exact band_7_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_8_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_9_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((1 : ℝ) / 3125) with hd_le_11 | hd_ge_11
        ·
          rcases le_total T.D4 ((9 : ℝ) / 50000) with hd_le_10 | hd_ge_10
          ·
            exact band_10_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_11_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_12_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
  ·
    rcases le_total T.D4 ((1 : ℝ) / 25) with hd_le_19 | hd_ge_19
    ·
      rcases le_total T.D4 ((13 : ℝ) / 2000) with hd_le_16 | hd_ge_16
      ·
        rcases le_total T.D4 ((1 : ℝ) / 500) with hd_le_14 | hd_ge_14
        ·
          rcases le_total T.D4 ((11 : ℝ) / 10000) with hd_le_13 | hd_ge_13
          ·
            exact band_13_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_14_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          rcases le_total T.D4 ((9 : ℝ) / 2500) with hd_le_15 | hd_ge_15
          ·
            exact band_15_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_16_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((11 : ℝ) / 500) with hd_le_18 | hd_ge_18
        ·
          rcases le_total T.D4 ((3 : ℝ) / 250) with hd_le_17 | hd_ge_17
          ·
            exact band_17_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_18_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_19_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
    ·
      rcases le_total T.D4 ((7 : ℝ) / 20) with hd_le_22 | hd_ge_22
      ·
        rcases le_total T.D4 ((4 : ℝ) / 25) with hd_le_21 | hd_ge_21
        ·
          rcases le_total T.D4 ((2 : ℝ) / 25) with hd_le_20 | hd_ge_20
          ·
            exact band_20_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_21_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_22_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
      ·
        rcases le_total T.D4 ((9 : ℝ) / 10) with hd_le_24 | hd_ge_24
        ·
          rcases le_total T.D4 ((13 : ℝ) / 20) with hd_le_23 | hd_ge_23
          ·
            exact band_23_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
          ·
            exact band_24_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2
        ·
          exact band_25_impossible T hLS hD4_pos (by linarith) (by linarith) hr1 hr2

end KuramotoSync.FarCover
