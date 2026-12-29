import CriticalFK.P752Tail

/-! The completed lengths towards a prescribed label tend to zero at the end. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P752
open P471 S05 S44
open S07 hiding CriticalReadout_measurable

/-- Tail control, read on the disk and field sample space. -/
theorem sample_tail (htail : CornerTailControl) (hreadout : S44.CriticalReadout_measurable)
    (htransport : Q13_transport) {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ)
    {v : ℕ → ℝ} (hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1) (hv : Tendsto v atTop (𝓝 u))
    (hlaw : ∀ n, (cutLaw (s * v n, s * (1 - v n))).map
      (fun p => branchPath (cutReadout 2 p)) = cornerLaw (s * v n, s * (1 - v n)))
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((K 2 s).prod (levelLaw c))
      {w | branchPath (cutReadout 2 (labelSample c (v n) w)) ∈ cornerTailBad ε (δ n)})
      atTop (𝓝 0) := by
  have hquad : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → (s * x, s * (1 - x)) ∈ F04.positiveQuadrant :=
    fun hx => ⟨mul_pos hs hx.1, mul_pos hs (sub_pos.2 hx.2)⟩
  have hz : Tendsto (fun n => (s * v n, s * (1 - v n))) atTop (𝓝 (s * u, s * (1 - u))) :=
    (hv.const_mul s).prodMk_nhds ((hv.const_sub 1).const_mul s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (htail _ (hquad hu) _ (fun n => hquad (hvs n)) hz δ hδ hδ0 ε hε)
    (fun _ => zero_le) fun n => ?_
  have he : ((K 2 s).prod (levelLaw c)).map (fun w => branchPath (cutReadout 2
      (labelSample c (v n) w))) = cornerLaw (s * v n, s * (1 - v n)) := by
    have hr := (hreadout _ (hquad (hvs n))).2.1.comp_aemeasurable (hreadout _ (hquad (hvs n))).1
    rw [← fixed_sample_map htransport hs (hvs n) c] at hr
    rw [← hlaw n, ← fixed_sample_map htransport hs (hvs n) c]
    exact (AEMeasurable.map_map_of_aemeasurable hr
      (measurable_labelSample htransport c (v n)).aemeasurable).symm
  change _ ≤ cornerLaw (s * v n, s * (1 - v n)) (cornerTailBad ε (δ n))
  rw [← he]
  exact Measure.le_map_apply
    (fixed_readout_measurable hreadout htransport hs (hvs n) c) _

theorem Gap3_of : P471.Gap3 := by
  intro hsep htail hcrit hreadout htransport hdense hpath happroach s u hs hu c
  obtain ⟨v, hv, hgood, hw⟩ := hsep s u hs hu c
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hlim : Tendsto v atTop (𝓝 u) := hv'.2.2.2.2
  have := K_probability hs
  have : IsProbabilityMeasure (levelLaw c) := P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  let μ := (K 2 s).prod (levelLaw c)
  let b : ℕ → S05.D × Fld dWin → CornerPath := fun n w =>
    branchPath (cutReadout 2 (labelSample c (v n) w))
  let L : S05.D × Fld dWin → ℝ≥0 → ℝ × ℝ := fun w => completedLengths (labelSample c u w)
  let τ : S05.D × Fld dWin → ℝ≥0∞ := fun w =>
    duration 2 (labelSample c u w).1 (labelSample c u w).2
  let a : ℕ → ℝ := fun n => s * (v n - u)
  have ha0 : ∀ n, 0 < a n := fun n => mul_pos hs (sub_pos.2 (hgood n).1)
  have ha : Tendsto a atTop (𝓝 0) := by simpa using (hlim.sub_const u).const_mul s
  have ht : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) →
      Tendsto δ atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {w | b (m n) w ∈ cornerTailBad ε (δ n)}) atTop (𝓝 0) :=
    fun m hm δ hδ hδ0 ε hε => sample_tail htail hreadout htransport hs hu c
      (fun n => hvs (m n)) (hlim.comp hm) (fun n => (hgood (m n)).2.1) hδ hδ0 hε
  have hsmall : ∀ᵐ w ∂μ, ∀ η : ℝ, 0 < η → ∃ r : ℝ≥0, (r : ℝ≥0∞) < τ w ∧ ‖L w r‖ ≤ η := by
    refine ae_small_value (b := b) ha0 ha (hw.mono fun w hw n => ?_) ht
    obtain ⟨t, r, -, hr, -, hmin, hle⟩ := hw n
    exact ⟨t, r, hr, hmin, hle.trans_eq (by simp only [a, b]; ring)⟩
  have hstay := ae_stays_small (μ := μ) (b := b) (L := L) (τ := τ) ha0 ha
    ((fixed_local_shift hcrit hdense hpath happroach htransport hs hu hv
      (fun n => ⟨(hgood n).1, (hgood n).2.2.1.mono fun _ h => h.1⟩) c).mono
      fun w hw T hT => (hw T hT).mono fun n hn t ht => (hn t ht).trans
        (by ext <;> simp [L, a, sub_eq_add_neg])) ht
  filter_upwards [hsmall, hstay,
    fixed_lifetime_finite hreadout hpath happroach htransport hs hu c,
    fixed_clock_nonterminal hcrit hdense hpath happroach htransport hs hu c]
    with w h1 h2 h3 h4
  exact ⟨zero_le.trans_lt (h4 0), h3, tendsto_end h3.ne h1 h2⟩

#print axioms Gap3_of
end CriticalFK.P752
