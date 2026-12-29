import CriticalFK.P291Totals

/-! Matching positions determine the entire length measure on the seam. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P468
open S41 P291 MoT.S13V

variable {p : Cut} {d : Side → CutData}
variable (hl : ∀ s, Lst p s (d s))
variable (hs : SeamMatched 2 (d .left) .right (d .right) .left)
include hl hs

theorem seam_cdf_off (s : Side) {t : ℝ} (ht : t ∈ Off s p.2) :
    tm (d s) s (Iic t) < ⊤ := by
  have hi : (p.raw 0).isSome := by rw [raw_zero]; rfl
  obtain ⟨m, x, hm, -, hx, he⟩ := (hl s).list.at hi
    (by rw [(raw_crv p hi).2]; exact ht)
  rw [← he, ← (hl s).pos_eq hm hx]
  cases s
  exacts [hs.1 m x hm hx, hs.2.1 m x hm hx]

theorem seam_cdf_both {t : ℝ} (ht : ∀ s, t ∈ Off s p.2) :
    tm (d .left) .left (Iic t) = tm (d .right) .right (Iic t) := by
  have hi : (p.raw 0).isSome := by rw [raw_zero]; rfl
  obtain ⟨m, x, hm, h1, hx, e1⟩ := (hl .left).list.at hi
    (by rw [(raw_crv p hi).2]; exact ht .left)
  obtain ⟨n, y, hn, h2, hy, e2⟩ := (hl .right).list.at hi
    (by rw [(raw_crv p hi).2]; exact ht .right)
  have he := (hs.2.2 m n x y hm hn hx hy).1 ⟨h1.trans h2.symm, e1.trans e2.symm⟩
  change chainPos 2 (d .left).out Side.left.opp m x =
    chainPos 2 (d .right).out Side.right.opp n y at he
  rw [(hl .left).pos_eq hm hx, (hl .right).pos_eq hn hy, e1, e2] at he
  exact he

theorem seam_cdf_fin (s : Side) {t : ℝ} (ht : t < 1) :
    tm (d s) s (Iic t) < ⊤ := by
  obtain ⟨v, hv, hv'⟩ := off_both (hl s).good (hl s).null
    (le_max_right t 0) (max_lt ht one_pos) le_rfl
  exact (measure_mono (Iic_subset_Iic.2 ((le_max_left _ _).trans hv.1.le))).trans_lt
    (seam_cdf_off hl hs s (hv' s))

theorem seam_cdf_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    tm (d .left) .left (Iic t) = tm (d .right) .right (Iic t) := by
  have hv : ∀ n : ℕ, ∃ v ∈ Ioo t (t + (1 - t) / (n + 1)), ∀ s, v ∈ Off s p.2 := fun n => by
    have hn : (0 : ℝ) < (1 - t) / (n + 1) := div_pos (by linarith) (by positivity)
    refine off_both (hl .left).good (hl .left).null h0 (by linarith) ?_
    have : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t :=
      div_le_self (by linarith) (by have := n.cast_nonneg (α := ℝ); linarith)
    linarith
  choose v hv1 hv2 using hv
  have hvlim : Tendsto v atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hv1 n).1.le) (fun n => (hv1 n).2.le)
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 - t)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds (x := t) |>.add this
  have hk (s : Side) : Tendsto (fun n => tm (d s) s (Iic (v n))) atTop
      (𝓝 (tm (d s) s (Iic t))) := by
    obtain ⟨w, hw⟩ := nonempty_Ioo.2 h1
    have ht := tendsto_measure_biInter_gt (μ := tm (d s) s) (s := Iic) (a := t)
      (fun _ _ => measurableSet_Iic.nullMeasurableSet)
      (fun _ _ _ h => Iic_subset_Iic.2 h) ⟨w, hw.1, (seam_cdf_fin hl hs s hw.2).ne⟩
    rw [show (⋂ a > t, Iic a) = Iic t from Subset.antisymm
      (fun x hx => le_of_forall_gt_imp_ge_of_dense fun a ha => mem_iInter₂.1 hx a ha)
      (fun x hx => mem_iInter₂.2 fun a ha => (show x ≤ t from hx).trans ha.le)] at ht
    exact ht.comp (tendsto_nhdsWithin_iff.2 ⟨hvlim, .of_forall fun n => (hv1 n).1⟩)
  exact tendsto_nhds_unique (hk .left) ((hk .right).congr fun n => (seam_cdf_both hl hs (hv2 n)).symm)

theorem seam_measure_eq : tm (d .left) .left = tm (d .right) .right := by
  have hz (s : Side) : tm (d s) s (Iic 0) = 0 :=
    measure_mono_null (show Iic (0 : ℝ) ⊆ (Ioo 0 1)ᶜ from
      fun t hx ht => (show t ≤ 0 from hx).not_gt ht.1) (hl s).tm_out
  have h1 : ∀ t < (1 : ℝ), tm (d .left) .left (Iic t) = tm (d .right) .right (Iic t) := by
    intro t ht
    rcases le_or_gt 0 t with h0 | h0
    · exact seam_cdf_eq hl hs h0 ht
    · rw [measure_mono_null (Iic_subset_Iic.2 h0.le) (hz .left),
        measure_mono_null (Iic_subset_Iic.2 h0.le) (hz .right)]
  have hT (n : ℕ) : (1 : ℝ) - 1 / ((n : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
  have h2 (n : ℕ) : (tm (d .left) .left).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) =
      (tm (d .right) .right).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) := by
    letI : IsFiniteMeasure ((tm (d .left) .left).restrict (Iic (1 - 1 / ((n : ℝ) + 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact seam_cdf_fin hl hs .left (hT n)⟩
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
    exact h1 _ ((min_le_right _ _).trans_lt (hT n))
  have h3 := Measure.restrict_iUnion_congr.2 h2
  have hsub : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1)) := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    exact mem_iUnion.2 ⟨n, show t ≤ 1 - 1 / ((n : ℝ) + 1) by linarith⟩
  have h4 (s : Side) : (tm (d s) s).restrict (⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1))) = tm (d s) s :=
    Measure.restrict_eq_self_of_ae_mem (measure_mono_null (compl_subset_compl.2 hsub) (hl s).tm_out)
  rwa [h4 .left, h4 .right] at h3

end CriticalFK.P468

#print axioms CriticalFK.P468.seam_measure_eq
