import CriticalFK.P482Near

/-! **F2b of S48** (pages 71 to 73): a disk without macroscopic pinches has a frame with all boundary labels right. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open ST1 S03 S48

theorem UnpinchedFrame_of (h : CriticalFK.S48.CapSphere) : CriticalFK.S48.UnpinchedFrame := by
  intro y hy ε hε
  obtain ⟨δ, hδ, hL⟩ := label_near hy (show 0 < ε / 16 by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨min (1/8) (δ/2), lt_min (by norm_num) (by linarith), max 9 N, fun D hK hD J hJ => ?_⟩
  have hk9 : 9 ≤ D.1 := (le_max_left _ _).trans hK
  have hk : 0 < D.1 := by omega
  have hkR : (0:ℝ) < D.1 := by exact_mod_cast hk
  have hk9R : (9:ℝ) ≤ D.1 := by exact_mod_cast hk9
  have hkN : (N:ℝ) ≤ D.1 := by exact_mod_cast (le_max_right _ _).trans hK
  have hm : (S09.maximalPinch D.2 : ℝ) < min (1/8) (δ/2) * D.1 := not_le.1 hD
  have hm1 : (S09.maximalPinch D.2 : ℝ) < 1/8 * D.1 :=
    hm.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hkR.le)
  have hm2 : (S09.maximalPinch D.2 : ℝ) < δ/2 * D.1 :=
    hm.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hkR.le)
  have hl : 4 * (S09.maximalPinch D.2 : ℤ) + 4 < D.1 := by
    have : 4 * (S09.maximalPinch D.2 : ℝ) + 4 < D.1 := by linarith
    exact_mod_cast this
  have h2k : 2 / (D.1 : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hkR]
    have := (div_lt_iff₀ hδ).1 (hN.trans_le hkN)
    linarith
  obtain ⟨F, rfl, hd, h0, hQ⟩ := start_frame h hk hJ hy
  obtain ⟨M, c, hg⟩ := (Qr_slots F hk hd h0 hl).good
  obtain ⟨W, hW1, hW2, hW3⟩ := hg.unpinch (ρ := min (1/2) (ε/16)) (lt_min (by norm_num) (by linarith))
    ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨move F W hW2, rfl, fun i s t ht p hp => ?_⟩
  obtain ⟨-, rfl⟩ := (ringFlag_iff F.cap hk hJ).1 ht
  have hside : spot F.cap (fl F.cap hk i s) p ∈ capSide F.cap := by
    rw [← move_disc F W hW2 hW1 hd] at hp
    exact (move F W hW2).place.injective.mem_set_image.1 hp
  obtain ⟨x, hx, r, hr, e⟩ := side_strip F.cap hk hJ i s p hside
  have e1 := Qr_spec F hk hd h0 (((i : ℤ) + x) / D.1) r
  rw [cl_eq hr, ← e] at e1
  obtain ⟨θ, hθ, q, hq, e2⟩ := hW3 (((i : ℤ) + x) / D.1) r hr
  have e3 := move_place F W hW2 e1
  rw [e2, hQ] at e3
  refine (congrArg (fun z => dist z (OnePoint.some (y.label (i / D.1)) : ST3.Sphere)) e3).trans_lt ?_
  refine (dist_coe_le _ _).trans_lt ?_
  have h1 : dist ((q : ℂ) * y.label θ) (y.label θ) ≤ ε / 16 := by
    rw [dist_eq_norm, show (q : ℂ) * y.label θ - y.label θ = ((q - 1 : ℝ) : ℂ) * y.label θ by push_cast; ring,
      norm_mul, label_norm hy, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := min_le_right (1/2 : ℝ) (ε/16)
    constructor <;> linarith [hq.1, hq.2]
  have h2 : dist (y.label θ) (y.label (i / D.1)) < ε / 16 := by
    refine hL _ _ ?_
    have h3 : |((i : ℤ) + x) / D.1 - (i : ℝ) / D.1| ≤ 1 / D.1 := by
      rw [← sub_div, abs_div, abs_of_pos hkR]
      refine div_le_div_of_nonneg_right ?_ hkR.le
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg hx.1]; exact hx.2
    have h4 : |θ - (((i : ℤ) + x) / D.1 : ℝ)| ≤ ((S09.maximalPinch D.2 : ℝ) + 1) / D.1 := by
      rw [abs_sub_comm]
      have h6 := hθ
      simp only [Int.cast_natCast] at h6 ⊢
      exact h6
    have h5 : ((S09.maximalPinch D.2 : ℝ) + 1) / D.1 + 1 / D.1 < δ := by
      have h6 : (S09.maximalPinch D.2 : ℝ) / D.1 < δ / 2 := (div_lt_iff₀ hkR).2 hm2
      have h7 : ((S09.maximalPinch D.2 : ℝ) + 1) / D.1 + 1 / D.1 = (S09.maximalPinch D.2 : ℝ) / D.1 + 2 / D.1 := by ring
      linarith
    calc |θ - (i : ℝ) / D.1| ≤ |θ - (((i : ℤ) + x) / D.1 : ℝ)| + |((i : ℤ) + x) / D.1 - (i : ℝ) / D.1| :=
          abs_sub_le _ _ _
      _ < δ := by linarith
  have h3 := dist_triangle ((q : ℂ) * y.label θ) (y.label θ) (y.label (i / D.1))
  linarith

#print axioms UnpinchedFrame_of
end CriticalFK.P482
