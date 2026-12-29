import CriticalFK.P2133Spot
import CriticalFK.P2133Measure
import CriticalFK.P1835
import CriticalFK.P590Spot

/-! P2133: for large sizes, with probability near one, no disk of the explorations at finitely many addresses has a tree run of length δ P on its rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P2133
open S03 I01 S08 S48 P1664 P1856 P2051

/-- No disk of the explorations at the addresses in L has a tree run of length δ P. -/
def BushyAt (L : List S12.Address) (δ P : ℝ) (x : PalmSample) : Prop := ∀ a ∈ L, ∀ F, Arises x a F → F ∉ TreeRun ⌈δ * P⌉₊

/-- A power against an exponential. -/
theorem poly_exp {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0∞} (hC : C ≠ ∞) (K : ℝ) (d : ℕ) :
    Tendsto (fun P : ℝ => C * (ENNReal.ofReal (K * P ^ d) * rate ^ ⌈δ * P⌉₊)) atTop (𝓝 0) := by
  set b : ℝ := -Real.log (31 / 32) * δ with hb
  have h0 : Real.log (31 / 32) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hb0 : 0 < b := mul_pos (neg_pos.2 h0) hδ
  have h1 : Tendsto (fun P : ℝ => C * ENNReal.ofReal (K / b ^ d * ((b * P) ^ d * Real.exp (-(b * P))))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp (tendsto_id.const_mul_atTop hb0)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (h.const_mul (K / b ^ d))) (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun P => ?_
  have h2 : rate ^ ⌈δ * P⌉₊ ≤ ENNReal.ofReal (Real.exp (-(b * P))) := by
    rw [rate, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    calc Real.log (31 / 32) * ⌈δ * P⌉₊ ≤ Real.log (31 / 32) * (δ * P) := mul_le_mul_of_nonpos_left (Nat.le_ceil _) h0.le
      _ = -(b * P) := by rw [hb]; ring
  clear_value b
  calc _ ≤ C * (ENNReal.ofReal (K * P ^ d) * ENNReal.ofReal (Real.exp (-(b * P)))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]
        congr 2
        have hd : b ^ d ≠ 0 := (pow_pos hb0 d).ne'
        rw [mul_pow]
        generalize b ^ d = B at hd ⊢
        field_simp

/-- The union over the steps, for maps with at most M edges. -/
theorem union_bound (L : List S12.Address) (δ : ℝ) {P : ℝ} (hP : 0 < P) {M : ℕ} (hM : 1 ≤ M) :
    pairLaw P {x | x.1 + 1 ≤ M ∧ ¬ BushyAt L δ P x} ≤ L.toFinset.card * (128 * (M : ℝ≥0∞) ^ 2 * rate ^ ⌈δ * P⌉₊) := by
  set m := ⌈δ * P⌉₊ with hm
  let I : Finset (ℕ ⊕ ℕ) := (Finset.range (6 * M + 2)).disjSum (Finset.range (6 * M + 2))
  let E : S12.Address → ℕ ⊕ ℕ → Set PalmSample := fun a o =>
    {x | ∃ D, palmFound x (sideOf a) (rulesOf a) (fun _ => spotNo o) = some D ∧ D.filling.1 ≤ 8 * M ∧ D.filling ∈ TreeRun m}
  have hincl : {x | x.1 + 1 ≤ M ∧ ¬ BushyAt L δ P x} ⊆ ⋃ a ∈ L.toFinset, ⋃ o ∈ I, E a o := by
    rintro x ⟨hk, hx⟩
    have hx' : ¬ ∀ a ∈ L, ∀ F, Arises x a F → F ∉ TreeRun m := hx
    push Not at hx'
    obtain ⟨a, ha, F, hF, ht⟩ := hx'
    obtain ⟨o, ho, D, h4, h5, h6⟩ := arises_found hF ht
    refine mem_iUnion₂.2 ⟨a, List.mem_toFinset.2 ha, mem_iUnion₂.2 ⟨o, ?_, D, h4, by omega, h6⟩⟩
    rcases o with l | l
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_range.2 (by have := ho l (.inl rfl); omega))
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_range.2 (by have := ho l (.inr rfl); omega))
  refine (measure_mono hincl).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
    (measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => spot_tree hP _ _ _ (fun _ => spotNo_legal o) (8 * M) m)).trans ?_))
  rw [nsmul_eq_mul, nsmul_eq_mul, Finset.card_disjSum, Finset.card_range, ← mul_assoc ((_ : ℕ) : ℝ≥0∞) ((8 * M : ℕ) : ℝ≥0∞)]
  refine mul_le_mul_right (mul_le_mul_left ?_ _) _
  have h : (6 * M + 2 + (6 * M + 2)) * (8 * M) ≤ 128 * M ^ 2 := by nlinarith
  exact_mod_cast h

/-- **The free pair.** -/
theorem bushy_tendsto (L : List S12.Address) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun P : ℝ => pairLaw P {x | ¬ BushyAt L δ P x}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, h1⟩ := P1361.Gap1_of (η / 2) hη2
  filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 (poly_exp hδ (ENNReal.natCast_ne_top L.toFinset.card) (128 * (R + 1) ^ 2) 4) (η / 2) hη2,
    eventually_ge_atTop (Real.exp 1)] with P h2 h3 hP
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hP
  have hP0 : 0 < P := by linarith
  have hlog : 1 ≤ Real.log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  set M := ⌈R * P ^ 2⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hM2 : (M : ℝ) ≤ (R + 1) * P ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R * P ^ 2 by positivity)
    nlinarith
  have hincl : {x | ¬ BushyAt L δ P x} ⊆ {x | ¬ P1177.Localized R P x} ∪ {x | x.1 + 1 ≤ M ∧ ¬ BushyAt L δ P x} := by
    intro x hx
    by_cases hl : P1177.Localized R P x
    · refine Or.inr ⟨?_, hx⟩
      have h7 : ((x.1 + 1 : ℕ) : ℝ) ≤ R * P ^ 2 := hl.1.trans (div_le_self (by positivity) (one_le_pow₀ hlog))
      exact_mod_cast h7.trans (Nat.le_ceil _)
    · exact Or.inl hl
  calc _ ≤ _ := (measure_mono hincl).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add h2 (le_trans ((union_bound L δ hP0 hM1).trans ?_) h3)
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc 128 * (M : ℝ) ^ 2 ≤ 128 * ((R + 1) * P ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
    _ = η := ENNReal.add_halves η

/-- **The map of a fixed size.** -/
theorem bushy_exact (L : List S12.Address) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => exactPalmLaw n (unitScale n) {x | ¬ BushyAt L δ (unitScale n) x}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsize⟩ := P590.size_inv
  have hr := (poly_exp hδ (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top L.toFinset.card)) 128 6).comp P1835.unit_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) ?_
  filter_upwards [hsize, P1835.size_le] with n h1 h3
  obtain ⟨h0, ht, hi⟩ := h1
  have hP := unitScale_pos n
  dsimp only [Function.comp]
  set P := unitScale n
  rw [P594.exact_eq h0 ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  have h4 : {x | ¬ BushyAt L δ P x} ∩ P594.sizeSet n ⊆ {x | x.1 + 1 ≤ n + 1 ∧ ¬ BushyAt L δ P x} := by
    rintro x ⟨hx, hn⟩
    have hn : x.1 = n := hn
    exact ⟨by omega, hx⟩
  refine (mul_le_mul' hi ((measure_mono h4).trans (union_bound L δ hP (Nat.le_add_left 1 n)))).trans ?_
  have h5 : ((n + 1 : ℕ) : ℝ≥0∞) * (128 * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) ≤ ENNReal.ofReal (128 * P ^ 6) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc ((n : ℝ) + 1) * (128 * ((n : ℝ) + 1) ^ 2) = 128 * ((n : ℝ) + 1) ^ 3 := by ring
      _ ≤ 128 * (P ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  calc _ = C * L.toFinset.card * (((n + 1 : ℕ) : ℝ≥0∞) * (128 * ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) * rate ^ ⌈δ * P⌉₊) := by ring
    _ ≤ _ := by gcongr

/-- Both kinds of surface. -/
theorem bushy_case (C : Case) (L : List S12.Address) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => C.x.primary.law {ω | ¬ BushyAt L δ (C.x.primary.scale j) (C.x.primary.finite j ω)}) atTop (𝓝 0) := by
  have key : ∀ j, C.x.primary.law {ω | ¬ BushyAt L δ (C.x.primary.scale j) (C.x.primary.finite j ω)} ≤
      (C.x.primary.law.map (C.x.primary.finite j)) {x | ¬ BushyAt L δ (C.x.primary.scale j) x} := fun j =>
    Measure.le_map_apply (P704.finite_measurable C.blocks.1 j).aemeasurable {x | ¬ BushyAt L δ (C.x.primary.scale j) x}
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) key
  have hx : IsSurface C.kind C.x := C.blocks.1
  generalize C.kind = κ at hx
  cases κ with
  | free =>
    have h := hx.1.1.1
    simp_rw [fun j => (h.2.1 j).2.2]
    exact (bushy_tendsto L hδ).comp h.1
  | unit n =>
    have h := hx.1
    simp_rw [fun j => (h.2.2.1 j).2, h.2.1]
    exact (bushy_exact L hδ).comp h.1

/-- **The scenes of a case.** -/
theorem bushy_likely (C : Case) (L : List S12.Address) (bound : ℕ) {δ : ℝ} (hδ : 0 < δ) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∀ᶠ j in atTop, C.stage bound j {s | ¬ BushyAt L δ (C.scene j s).real.scale (C.scene j s).real.sample} ≤ θ := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let R : Set MosaicMarks := univ ×ˢ P551.rankBox (mosaicRequests C.c.key.requests).length bound
  have hR : mosaicMarkLaw R ≠ ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr (P551.rankBox_finite (mosaicRequests C.c.key.requests).length bound)
    exact (by simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox : mosaicMarkLaw R < ∞).ne
  have h1 := ENNReal.Tendsto.mul_const (bushy_case C L hδ) (Or.inr hR)
  rw [zero_mul] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 θ (pos_iff_ne_zero.2 hθ)] with j hj
  have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) := P1115.event_measurable C.x.primary C.c bound j (P704.finite_measurable C.blocks.1 j)
  refine le_trans ?_ hj
  unfold Case.stage
  rw [Measure.restrict_apply' hE, ← Measure.prod_prod]
  exact measure_mono fun z hz => ⟨hz.1, mem_univ _, hz.2.1.1.1, hz.2.1.2⟩

end CriticalFK.P2133
