import CriticalFK.P47MassProperties

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

theorem moment_add_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ≥0∞} (hX : Measurable X) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Moment P s (fun ω => X ω + Y ω) ≤ Moment P s X + Moment P s Y := by
  exact (lintegral_mono fun ω => ENNReal.rpow_add_le_add_rpow _ _ hs.1.le hs.2.le).trans_eq
    (lintegral_add_left (hX.pow_const s) _)

theorem centralSlab_four_cover : centralSlab 2 ⊆
    ((cylinderSlab (-2) (-1) ∪ cylinderSlab (-1) 0) ∪ cylinderSlab 0 1) ∪
      cylinderSlab 1 2 := by
  intro z hz
  have hn : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hne : z ≠ 0 := norm_pos_iff.mp hn
  have hl : -2 ≤ Real.log ‖z‖ ∧ Real.log ‖z‖ ≤ 2 :=
    ⟨(Real.le_log_iff_exp_le hn).mpr hz.1, (Real.log_le_iff_le_exp hn).mpr hz.2⟩
  simp only [mem_union, cylinderSlab, mem_setOf_eq, mem_Icc]
  by_cases h1 : Real.log ‖z‖ ≤ -1
  · exact Or.inl (Or.inl (Or.inl ⟨hne, hl.1, h1⟩))
  by_cases h2 : Real.log ‖z‖ ≤ 0
  · exact Or.inl (Or.inl (Or.inr ⟨hne, le_of_not_ge h1, h2⟩))
  by_cases h3 : Real.log ‖z‖ ≤ 1
  · exact Or.inl (Or.inr ⟨hne, le_of_not_ge h2, h3⟩)
  · exact Or.inr ⟨hne, le_of_not_ge h3, hl.2⟩

theorem centralSlab_mass_le (μ : Measure ℂ) :
    μ (centralSlab 2) ≤ ((μ (cylinderSlab (-2) (-1)) + μ (cylinderSlab (-1) 0)) +
      μ (cylinderSlab 0 1)) + μ (cylinderSlab 1 2) :=
  (measure_mono centralSlab_four_cover).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))

theorem total_moment_bound {γ s C D : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (a : ℝ)
    (H : ∀ k : ℤ, Moment shapeLaw s (fun ω =>
      cylinderChaos γ (lateralField ω) (cylinderSlab k (k + 1))) ≤ ENNReal.ofReal C)
    (HT : Moment shapeLaw s (fun ω => shapeMeasure γ a ω (cylinderTail 2)) ≤
      ENNReal.ofReal D) :
    Moment shapeLaw s (fun ω => shapeMeasure γ a ω univ) ≤ ENNReal.ofReal (4 * C + D) := by
  let X : ℤ → ShapeSample → ℝ≥0∞ := fun k ω =>
    cylinderChaos γ (lateralField ω) (cylinderSlab k (k + 1))
  let T : ShapeSample → ℝ≥0∞ := fun ω => shapeMeasure γ a ω (cylinderTail 2)
  have hm (k : ℤ) : Measurable (X k) :=
    (P44.measurable_lateral_mass γ k (k + 1)).comp measurable_snd
  have hpt : ∀ᵐ ω ∂shapeLaw, shapeMeasure γ a ω univ ≤
      ((X (-2) ω + X (-1) ω) + X 0 ω) + X 1 ω + T ω := by
    filter_upwards [shape_le_lateral hγ a] with ω hw
    have hb := total_le_central_add_tail 2 (normalizedChaos_local hγ.2
      (chargedCylinder (ST2.QGamma γ) (cylinderShape a ω))).1
    have hcent := (hw (centralSlab 2)).trans (centralSlab_mass_le _)
    exact hb.trans (add_le_add (by convert hcent using 1 <;> norm_num [X] <;> rfl) le_rfl)
  have h01 := moment_add_le (P := shapeLaw) (hX := (hm (-2)).add (hm (-1)))
    (Y := X 0) hs
  have h012 := moment_add_le (P := shapeLaw) (hX := ((hm (-2)).add (hm (-1))).add (hm 0))
    (Y := X 1) hs
  have hall := moment_add_le (P := shapeLaw)
    (hX := (((hm (-2)).add (hm (-1))).add (hm 0)).add (hm 1)) (Y := T) hs
  have hfirst := moment_add_le (P := shapeLaw) (hX := hm (-2)) (Y := X (-1)) hs
  calc
    _ ≤ Moment shapeLaw s (fun ω => ((X (-2) ω + X (-1) ω) + X 0 ω) + X 1 ω + T ω) :=
      lintegral_mono_ae (hpt.mono fun _ h => ENNReal.rpow_le_rpow h hs.1.le)
    _ ≤ (((Moment shapeLaw s (X (-2)) + Moment shapeLaw s (X (-1))) +
        Moment shapeLaw s (X 0)) + Moment shapeLaw s (X 1)) + Moment shapeLaw s T :=
      hall.trans (add_le_add (h012.trans (add_le_add
        (h01.trans (add_le_add hfirst le_rfl)) le_rfl)) le_rfl)
    _ ≤ (((ENNReal.ofReal C + ENNReal.ofReal C) + ENNReal.ofReal C) + ENNReal.ofReal C) +
        ENNReal.ofReal D :=
      add_le_add (add_le_add (add_le_add (add_le_add (H _) (H _)) (H _)) (H _)) HT
    _ = _ := by
      rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_add (by positivity) hC,
        ← ENNReal.ofReal_add (by positivity) hC, ← ENNReal.ofReal_add (by positivity) hD]
      congr 1
      ring

theorem uniform_total_moment (hL : S01.L2_4) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      NearTwo (fun γ => Moment shapeLaw s (L_gamma γ) ≤ ENNReal.ofReal C) := by
  obtain ⟨γ₀, hγ₀, s, hs, C, hC, H⟩ := hL
  have hp : 0 < γ₀ := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans hγ₀.1
  obtain ⟨D, hD, htail⟩ := P44.subcritical_tail hp hs hC (fun γ hγ => (H γ hγ).2)
  let B := D * (2 : ℝ) ^ (-1 / 2 : ℝ)
  have hB : 0 < B := mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨s, hs, 4 * C + B, by positivity, max γ₀ (3 / 2),
    ⟨hγ₀.1.trans_le (le_max_left _ _), max_lt hγ₀.2 (by norm_num)⟩, ?_⟩
  intro γ hγ
  have hγ' : γ ∈ Ioo γ₀ 2 := ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  exact total_moment_bound ⟨hp.trans hγ'.1, hγ'.2⟩ hs hC.le hB.le (drift γ)
    (H γ hγ').2 (htail γ hγ' _
      (P44.drift_mem_unit ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩) 2 le_rfl)

end CriticalFK.P47
