import CriticalFK.P542Repair
import CriticalFK.P557Record

/-! P542: the budgets in raw units (p. 147) from U8.5-advance in the form of P557 (one array of extractions). The unit
is one constant for each level; by (8.1) it respects the quantiles at ALL offsets, because each size has one coupling
(`P557.StageFamily`) and quantiles are monotone in the level. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557

theorem quantile_mono {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {ε ε' : ℝ}
    (h0 : 0 < ε) (h : ε ≤ ε') (h1 : ε' < 1) (j : ℕ) :
    (rawPrototype x).quantile ε j ≤ (rawPrototype x).quantile ε' j := by
  obtain ⟨hP, hm, -⟩ := P515.D8_3_prototype_realized_of Ω x hx
  exact (P345.D8_3_quantile_of Ω _ (rawPrototype x).measurement (fun j => (hm j).1)
    (fun j => (hm j).2)).2.1 j ε ε' h0 h h1

/-- (8.1) uniformly: at every level the couplings at all large sizes have one positive lower bound. -/
theorem level_lower (he : I01.E8_1) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {L : ℝ → Measure ChartStage} (hs : IsSharedInput (I01.inputLaw x)) (hL : StageFamily x L) (hR : FamilyRecoupling) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℝ, ∀ s : ℕ ⊕ ℝ, P₀ ≤ stageScale x s → c ≤ stageQuantile (stageLaw x L s) ε := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, ∃ s : ℕ ⊕ ℝ, (k : ℝ) + 1 ≤ stageScale x s ∧
      stageQuantile (stageLaw x L s) ε < 1 / ((k : ℝ) + 1) := fun k =>
    hcon (1 / ((k : ℝ) + 1)) (by positivity) (k + 1)
  choose s hsc hq using hk
  have hlim : Tendsto (fun k => stageScale x (s k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (by linarith [hsc k] : (k : ℝ) ≤ _)) tendsto_natCast_atTop_atTop
  obtain ⟨Ω', m, y, r, hr, hy, hyi, hy'⟩ := family_limits hL hR (fun _ => s) (fun _ _ => 1)
    (fun _ j => ⟨lt_of_lt_of_le (by positivity) (hsc j), one_pos⟩) fun _ => hlim
  have hy0 : IsRawChartExtraction (y 0) := (hy 0).1
  obtain ⟨ε₀, hε₀, -, h2⟩ := he Ω' (y 0) hy0 (by rw [hyi 0]; exact hs)
  have h3 := h2 (min ε ε₀ / 2) (by positivity) (by linarith [min_le_right ε ε₀, lt_min h0 hε₀])
  have h4 : ∀ j, (rawPrototype (y 0)).quantile (min ε ε₀ / 2) j ≤ 1 / ((r j : ℝ) + 1) := fun j => by
    refine (quantile_mono hy0 (by positivity) (by linarith [min_le_left ε ε₀, lt_min h0 hε₀]) h1 j).trans ?_
    rw [quantile_eq hy0, ((hy' 0).2 j).2]
    exact (hq (r j)).le
  have h5 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((r j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hr.tendsto_atTop)
  have h6 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
    fun j => ENNReal.ofReal_le_ofReal (h4 j)
  exact h3.ne' h6.liminf_eq

theorem limits_one {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : ℝ} (hc : 0 < c)
    (hl : HasRawELLimits x (fun _ => c)) : HasRawELLimits x (fun _ => 1) := by
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2] with ω hω q k
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have h1 := ENNReal.Tendsto.mul_const (hω q k) (b := ENNReal.ofReal c) (Or.inr ENNReal.ofReal_ne_top)
  simp only [ENNReal.div_mul_cancel hc0 ENNReal.ofReal_ne_top] at h1
  simp only [ENNReal.ofReal_one, div_one]
  exact h1.liminf_eq.symm ▸ h1

/-- Change of a constant unit in a density budget. -/
theorem budget_unit {A : ℕ → Measure ST1.Sphere} {ψ : ℕ → C(ST1.Sphere, ℂ)} {D : ℕ → Set ST1.Sphere} {U : Set ℂ}
    {u c C a : ℝ} (hu : 0 < u) (hC : 0 < C) (h : DensityBudgetOn A ψ D (fun _ => u) U c C a) :
    DensityBudgetOn A ψ D (fun _ => 1) U c (max C (C / u)) a := by
  refine h.mono fun N ⟨g, hg⟩ => ⟨g, hg.mono fun j ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ?_, fun γ hγ hU => ?_⟩⟩
  · have hexp := Real.exp_pos (-a * N)
    have h5 : enlargement U (C * Real.exp (-a * N)) ⊆ enlargement U (max C (C / u) * Real.exp (-a * N)) :=
      iUnion₂_mono fun z _ => Metric.ball_subset_ball (by gcongr; exact le_max_left _ _)
    rw [ENNReal.ofReal_one, one_mul]
    have hu0 : ENNReal.ofReal u ≠ 0 := by simpa using hu
    calc S15.energy (A j) (g j) = (ENNReal.ofReal u)⁻¹ * (ENNReal.ofReal u * S15.energy (A j) (g j)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hu0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal u)⁻¹ * (ENNReal.ofReal C * volume (enlargement U (C * Real.exp (-a * N)))) := by gcongr
      _ = ENNReal.ofReal (C / u) * volume (enlargement U (C * Real.exp (-a * N))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hu, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hexp := Real.exp_pos (-a * N)
    have h6 : C * Real.exp (-a * N) ≤ max C (C / u) * Real.exp (-a * N) := by gcongr; exact le_max_left _ _
    obtain ⟨h7, h8⟩ := h4 γ hγ hU
    refine ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans h7, fun n t ht =>
      (ENNReal.ofReal_le_ofReal ?_).trans (h8 n t ht)⟩
    have := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) n)
    linarith

/-- **U8.5-raw_on** (repaired text) from U8.5-advance (P557's repaired text), (8.1) and one coupling for each size. -/
theorem U8_5_raw_on'_from (h1 : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
      IsSharedInput (I01.inputLaw x) → ∃ L, StageFamily x L) (hR : FamilyRecoupling) (ha : U8_5_advance_array) (he : I01.E8_1) : U8_5_raw_on' := by
  intro Ω _ x hx hs
  obtain ⟨L, hL⟩ := h1 Ω x hx hs
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 5)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n < 1 := fun n => by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose c hc P₀ hP₀ using fun n => level_lower he hs hL hR (hε n) (hε1 n)
  have hpos : ∀ j, 0 < x.primary.scale j := fun j => (hx.1.1.1.2.1 j).1
  have hlim : Tendsto x.primary.scale atTop atTop := hx.1.1.1.1
  have hsc : ∀ i, Tendsto (fun j => stageScale x (offsetStage x j i)) atTop atTop := fun i => by
    simp only [offsetStage_scale]; exact hlim.atTop_div_const (by positivity)
  obtain ⟨Ω', m, y, r, hr, hy, hyi, hy'⟩ := family_limits hL hR (fun e j => offsetStage x j e.unpair.2) (fun e _ => c e.unpair.1)
    (fun e j => ⟨by rw [offsetStage_scale]; exact div_pos (hpos j) (by positivity), hc _⟩) fun e => hsc _
  let z : ℕ → ℕ → RawSurfaceData Ω' := fun n i => y (Nat.pair n i)
  have hz : ∀ n i, IsRawChartExtraction (z n i) := fun n i => (hy (Nat.pair n i)).1
  have hz' : ∀ n i, HasRawELLimits (z n i) (fun _ => c n) ∧ ∀ j,
      (z n i).primary.scale j = stageScale x (offsetStage x (r j) i) ∧
      (z n i).primary.law.map (chartStage (z n i) j) = stageLaw x L (offsetStage x (r j) i) := fun n i => by
    have := hy' (Nat.pair n i)
    simp only [Nat.unpair_pair] at this
    exact this
  have harr : IsBarrierArray z ε (fun n _ => c n) := by
    refine ⟨hε, ?_, fun n i => ⟨fun j => ?_, (hz' n i).1, ?_, ?_⟩⟩
    · have e1 : (fun e : ℕ => z e.unpair.1 e.unpair.2) = y := funext fun e => by
        change y (Nat.pair e.unpair.1 e.unpair.2) = y e
        rw [Nat.pair_unpair]
      rw [e1]; exact hy
    · rw [((hz' n i).2 j).1, ((hz' n 0).2 j).1, offsetStage_scale, offsetStage_scale]; simp
    · filter_upwards [hr.tendsto_atTop.eventually ((hsc i).eventually_ge_atTop (P₀ n))] with j hj
      rw [quantile_eq (hz n i), ((hz' n i).2 j).2]
      exact hP₀ n _ hj
    · rw [show I01.inputLaw (z n i) = I01.inputLaw x from hyi _]; exact hs
  obtain ⟨ε₁, hε₁, hb⟩ := ha Ω' z ε _ harr
  obtain ⟨n, hn⟩ : ∃ n, ε n < ε₁ := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε₁
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h0 : ∀ j, offsetStage x (r j) 0 = .inl (r j) := fun j => by simp [offsetStage]
  refine ⟨Ω', m, z n 0, r, hr, hz n 0, ⟨funext fun j => ?_, fun j => ?_⟩, limits_one (hc n) (hz' n 0).1, fun R hR _ => ?_⟩
  · rw [((hz' n 0).2 j).1, h0]; rfl
  · have h7 := ((hz' n 0).2 j).2
    rw [h0] at h7; exact h7
  · obtain ⟨c', C, a, hc', hC, ha', hb⟩ := hb n hn R hR
    refine ⟨c', max C (C / c n), a, hc', lt_max_of_lt_left hC, ha', ?_⟩
    filter_upwards [hb] with ω hω U hU using budget_unit (hc n) hC (hω U hU)

end CriticalFK.P542
