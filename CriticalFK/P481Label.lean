import CriticalFK.P91Circle

/-! P481: the boundary labels of one length measure of mass 1 turn once around the circle. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P481
open CriticalFK.S04 P91

/-- A continuous clock of the labels. -/
theorem label_clock {ν : Measure ℂ} {x : ℂ} (H : CircleLength ν 1) (hx : x ∈ boundaryCircle) :
    ∃ l : ℝ → ℝ, Continuous l ∧ l 0 = 0 ∧ l 1 = 1 ∧ 0 < l (1/2) ∧ l (1/2) < 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, boundaryLabel ν x t = circleFrom x (l t) := by
  have h1 := zero_lt_one (α := ℝ)
  let c : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun u => ⟨cdf ν 1 x u, cdf_mem h1 H u.2⟩
  have hc : StrictMono c := fun a b hab => cdf_strict h1 H hx a.2 b.2 hab
  have hs : Function.Surjective c := fun t => by
    obtain ⟨u, hu, e⟩ := cdf_surj h1 H hx t.2
    exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  let e := hc.orderIsoOfSurjective c hs
  have he (u : Icc (0:ℝ) 1) : e.symm (c u) = u := e.symm_apply_apply u
  have h00 : c ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext cdf_zero
  have h11 : c ⟨1, by simp⟩ = ⟨1, by simp⟩ := Subtype.ext (cdf_one h1 H)
  let l : ℝ → ℝ := fun t => (e.symm (projIcc 0 1 zero_le_one t)).val
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t = (e.symm ⟨t, ht⟩).val := by
    simp only [l, projIcc_of_mem zero_le_one ht]
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have k0 : (e.symm ⟨0, by simp⟩).val = 0 := by rw [← h00, he]
  have k1 : (e.symm ⟨1, by simp⟩).val = 1 := by rw [← h11, he]
  refine ⟨l, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc), ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [hl 0 (by simp), k0]
  · rw [hl 1 (by simp), k1]
  · rw [hl (1/2) hh]
    have h2 : e.symm ⟨0, by simp⟩ < e.symm ⟨1/2, hh⟩ :=
      e.symm.strictMono (Subtype.mk_lt_mk.2 (by norm_num))
    exact k0.symm.trans_lt h2
  · rw [hl (1/2) hh]
    have h2 : e.symm ⟨1/2, hh⟩ < e.symm ⟨1, by simp⟩ :=
      e.symm.strictMono (Subtype.mk_lt_mk.2 (by norm_num))
    exact lt_of_lt_of_eq h2 k1
  · obtain ⟨u, rfl⟩ : ∃ u, u = e.symm ⟨t, ht⟩ := ⟨_, rfl⟩
    rw [hl t ht, ← label_cdf h1 H hx (e.symm ⟨t, ht⟩).2]
    congr 1
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)).symm

/-- The constants for the orientation: labels at distance at most `1/K` are near, and label 0 and label 1/2 are apart. -/
theorem label_constants {ν : Measure ℂ} {x : ℂ} (H : CircleLength ν 1) (hx : x ∈ boundaryCircle) :
    ∃ ε > 0, ε < 1/4 ∧ ∃ K : ℕ, 2 ≤ K ∧ (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s - t| ≤ 1 / K →
      ‖boundaryLabel ν x s - boundaryLabel ν x t‖ < ε) ∧ 4 * ε ≤ ‖boundaryLabel ν x 0 - boundaryLabel ν x (1/2)‖ := by
  obtain ⟨l, hl, l0, l1, l2, l3, h⟩ := label_clock H hx
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hd : 0 < ‖boundaryLabel ν x 0 - boundaryLabel ν x (1/2)‖ := by
    rw [norm_pos_iff, sub_ne_zero, h 0 hz, h _ hh, l0]
    intro e
    exact l2.ne (circleFrom_inj hx ⟨le_rfl, one_pos⟩ ⟨l2.le, l3⟩ e)
  set d := ‖boundaryLabel ν x 0 - boundaryLabel ν x (1/2)‖
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (((continuous_circleFrom x).comp hl).continuousOn (s := Icc (0:ℝ) 1))
  have he : 0 < min (1/8) (d/4) := lt_min (by norm_num) (by linarith)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu _ he
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  refine ⟨min (1/8) (d/4), he, (min_le_left _ _).trans_lt (by norm_num), K + 2, by omega, fun s hs t ht hst => ?_, ?_⟩
  · rw [h s hs, h t ht, ← dist_eq_norm]
    refine hu s hs t ht (hst.trans_lt (lt_of_le_of_lt ?_ hK))
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · linarith [min_le_right (1/8) (d/4)]

#print axioms label_constants
end CriticalFK.P481
