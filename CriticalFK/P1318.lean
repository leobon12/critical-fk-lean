import CriticalFK.P1318Small
import CriticalFK.P1318Moment
import CriticalFK.P1246Plan

/-! P1318: the union mean has no mass on the gasket (`P1246.Gap3`). For one test and each level `j` a
cutoff is chosen from a countable list, measurably in the child record, so that the rest of the test
has mean and variance at most `4⁻ʲ` given that record. Exponential moments bound the tail of the
union mean of the rest; Borel-Cantelli; then a countable dense list of nonnegative tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1318
open S10 P801 P1018 P1065 P1246

/-- The scale at level `j`. -/
def eps (j : ℕ) : ℝ := 1 / ((2 : ℝ) ^ j) ^ 2
/-- The threshold at level `j`. -/
def thr (j : ℕ) : ℝ := j / (2 : ℝ) ^ j

theorem eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine h.congr fun j => ?_
  rw [eps, ← pow_mul, mul_comm, pow_mul, one_div_pow]; norm_num

theorem thr_tendsto : Tendsto thr atTop (𝓝 0) := by
  have h := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine h.congr fun j => ?_
  rw [thr, one_div_pow]; ring

theorem sum_ne_top : ∑' j : ℕ, 2 * ex (2 - j) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_
  have h : Summable fun j : ℕ => Real.exp (2 - j) := by
    refine (Real.summable_exp_neg_nat.mul_left (Real.exp 2)).congr fun j => ?_
    rw [← Real.exp_add, sub_eq_add_neg]
  exact h.tsum_ofReal_ne_top

/-- The child value is bounded. -/
theorem childValue_bound {S : WallSystem} {W : S10.Wall} {s : Side} {κ : ℕ → ℝ} {c : ℝ}
    (h : ∀ n X, S n = some X → DirectChild S W s X →
      κ n = c + 2 * heightGap ∨ κ n = c - 2 * heightGap) (z : ℂ) :
    |childValue S W s κ c z| ≤ |c| + |2 * heightGap| := by
  unfold childValue
  split_ifs with hz
  · obtain ⟨X, u, hX, -⟩ := Nat.find_spec hz
    rcases h _ X hX.1 hX.2.1 with e | e <;> rw [e]
    · exact abs_add_le _ _
    · exact abs_sub _ _
  · exact le_add_of_nonneg_right (abs_nonneg _)

/-- Bounds of a harmonic density pass to nonnegative tests. -/
theorem density_bounds {A : Window} {v : ℂ → ℝ} (hv : Harmonic (points A) v) {χ : PlaneTest}
    (h0 : ∀ z, 0 ≤ χ z) (hχ : tsupport χ ⊆ points A) (b : ℝ) :
    ((∀ z ∈ points A, v z ≤ b) → ∫ z, v z * χ z ≤ b * mass χ) ∧
    ((∀ z ∈ points A, b ≤ v z) → b * mass χ ≤ ∫ z, v z * χ z) := by
  have i1 : Integrable fun z => v z * χ z := by
    refine Continuous.integrable_of_hasCompactSupport ?_ χ.hasCompactSupport.mul_left
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact (HarmonicAt.analyticAt (hv z (hχ hz))).continuousAt.mul χ.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have i2 : Integrable fun z => b * χ z :=
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).const_mul b
  have e : b * mass χ = ∫ z, b * χ z := (integral_const_mul _ _).symm
  rw [e]
  refine ⟨fun h => integral_mono i1 i2 fun z => ?_, fun h => integral_mono i2 i1 fun z => ?_⟩ <;>
  · by_cases hz : z ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_right (h z (hχ hz)) (h0 z)
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, le_refl]

/-- The event that a cutoff is good is recorded. -/
theorem measurable_good {Ω : Type} [𝒞 : MeasurableSpace Ω] {U C : Ω → Window}
    {m : Ω → PlaneField} (hU : Measurable U) (hC : Measurable C) (hm : Measurable m)
    (φ ρ δ : PlaneTest) (p : Prop) (r : ℝ) :
    MeasurableSet ({ω | tsupport φ ⊆ points (U ω)} ∩ ({ω | tsupport ρ ⊆ points (C ω)} ∩
      ({_ω | p} ∩ ({ω | |m ω δ| ≤ r} ∩ {ω | greenCov (points (C ω)) δ δ ≤ r})))) := by
  have h1 := Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact
  have h2 := Lib.N2_3.measurableSet_subset_window ρ.hasCompactSupport.isCompact
  have h3 : Measurable fun ω => |m ω δ| :=
    continuous_abs.measurable.comp ((LQGMetric.measurable_distOn_apply δ).comp hm)
  exact (hU h1).inter ((hC h2).inter ((MeasurableSet.const p).inter
    ((measurableSet_le h3 measurable_const).inter
      (measurableSet_le (P1209.measurable_green hC δ) measurable_const))))

theorem measurable_disj {Ω : Type} [𝒞 : MeasurableSpace Ω] {f : ℕ → Set Ω}
    (h : ∀ n, MeasurableSet (f n)) (n : ℕ) : MeasurableSet (disjointed f n) :=
  MeasurableSet.disjointed h n

/-- **One test.** -/
theorem one_test {d : Overlap} {P : Measure d.Ω} {𝒰 : MeasurableSpace d.Ω}
    {g' : d.Ω → PlaneField} (hB : IsBase d P) (hle : d.child ≤ 𝒰)
    (HU : FullRecordOn (mΩ := d.mΩ) 𝒰 P ⊤ d.G d.K g' (fun ω => d.childOpen ω ⊓ d.V ω))
    {ρ : Idx → PlaneTest} (h01 : ∀ c z, 0 ≤ ρ c z ∧ ρ c z ≤ 1)
    (hρ : ∀ (O : Window) (K : Set ℂ), IsCompact K → K ⊆ points O →
      ∃ c, tsupport (ρ c) ⊆ points O ∧ ∀ z ∈ K, ρ c z = 1) (φ : PlaneTest) :
    ∀ᵐ ω ∂P, ω ∈ d.G → tsupport φ ⊆ points (d.U ω) → ∀ᶠ j in atTop, ∃ c,
      tsupport (ρ c) ⊆ points (d.childOpen ω) ∧ |mass (φ - mulT φ (ρ c))| ≤ eps j ∧
        |g' ω (φ - mulT φ (ρ c))| ≤ thr j := by
  have := hB.probability
  let δ : Idx → PlaneTest := fun c => φ - mulT φ (ρ c)
  have hδ : ∀ c, tsupport (δ c) ⊆ tsupport φ := fun c =>
    closure_mono fun z hz h => hz (by
      show φ z - φ z * ρ c z = 0
      rw [h, zero_mul, sub_zero])
  let A : ℕ → Idx → Set d.Ω := fun j c => {ω | tsupport φ ⊆ points (d.U ω)} ∩
    ({ω | tsupport (ρ c) ⊆ points (d.childOpen ω)} ∩ ({_ω | |mass (δ c)| ≤ eps j} ∩
      ({ω | |d.childMean ω (δ c)| ≤ eps j} ∩
        {ω | greenCov (points (d.childOpen ω)) (δ c) (δ c) ≤ eps j})))
  have hC := hB.full_child
  have HC : FullRecordOn (mΩ := d.mΩ) d.child P ⊤ univ d.K d.childMean d.childOpen :=
    (P1210.fullRecordOn_univ d.child (mΩ := d.mΩ)).1 hC
  have mU : Measurable[d.child] d.U :=
    (P206.measurable_sideWindow d.side).comp (hB.measurable_wall.mono hB.base_le le_rfl)
  have mC : Measurable[d.child] d.childOpen := FullRecord.om (mΩ := d.mΩ) hC
  have mm : Measurable[d.child] d.childMean := FullRecord.gm (mΩ := d.mΩ) hC
  have hlec : d.child ≤ d.mΩ := FullRecord.le (mΩ := d.mΩ) hC
  have mA : ∀ j c, MeasurableSet[d.child] (A j c) := fun j c =>
    measurable_good (𝒞 := d.child) mU mC mm φ (ρ c) (δ c) (|mass (δ c)| ≤ eps j) (eps j)
  obtain ⟨e, he⟩ := exists_surjective_nat Idx
  let E : ℕ → ℕ → Set d.Ω := fun j => disjointed fun n => A j (e n)
  have mE : ∀ j n, MeasurableSet[d.child] (E j n) := fun j n =>
    measurable_disj (𝒞 := d.child) (fun n => mA j (e n)) n
  have hEA : ∀ j n, E j n ⊆ A j (e n) := fun j n => disjointed_subset _ n
  have hW : ∀ᵐ ω ∂P, (d.wall ω).Valid ∧ d.childOpen ω ≤ sideWindow (d.wall ω) d.side := by
    filter_upwards [hB.valid, hB.layer] with ω h1 h2
    refine ⟨(h1.1.1 _ h1.2).1, ?_⟩
    rw [h2.1]
    exact P1210.childWindow_le _ _ _
  -- the bad events
  let Bad : ℕ → Set d.Ω := fun j => ⋃ n, E j n ∩ d.G ∩ {ω | thr j < |g' ω (δ (e n))|}
  have hBad : ∀ j, P (Bad j) ≤ 2 * ex (2 - j) := by
    intro j
    have h1 : ∀ n, P (E j n ∩ d.G ∩ {ω | thr j < |g' ω (δ (e n))|}) ≤
        2 * ex (2 - j) * P (E j n) := by
      intro n
      have h := tail (mΩ := d.mΩ) hle HC HU (mE j n) (δ (e n)) (W := d.wall) (s := d.side)
        (L := 2 ^ j) (one_le_pow₀ one_le_two) (by
          filter_upwards [hW] with ω h hω
          exact ⟨h.1, h.2, inf_le_left.trans h.2, (hδ _).trans (hEA j n hω).1⟩)
        (fun ω hω => (hEA j n hω).2.2.2) (thr j)
      have e1 : (2 : ℝ) ^ j * thr j = j := by unfold thr; field_simp
      rw [e1] at h
      refine le_trans (measure_mono (inter_subset_inter_right _ fun ω hω => ?_)) h
      exact le_of_lt (show thr j < |g' ω (δ (e n))| from hω)
    calc P (Bad j) ≤ ∑' n, P (E j n ∩ d.G ∩ {ω | thr j < |g' ω (δ (e n))|}) :=
          measure_iUnion_le _
      _ ≤ ∑' n, 2 * ex (2 - j) * P (E j n) := ENNReal.tsum_le_tsum h1
      _ = 2 * ex (2 - j) * P (⋃ n, E j n) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (disjoint_disjointed _)
            fun n => hlec _ (mE j n)]
      _ ≤ 2 * ex (2 - j) := mul_le_of_le_one_right zero_le prob_le_one
  have hBC := ae_eventually_notMem (μ := P) (s := Bad)
    (ne_top_of_le_ne_top sum_ne_top (ENNReal.tsum_le_tsum hBad))
  filter_upwards [hBC, hB.valid, hB.layer, hB.mean] with ω h1 h2 h3 h4 hG hφ
  filter_upwards [h1] with j hj
  have aU : LQGMetric.ZBAdmissible (d.U ω) := P206.side_admissible (h2.1.1 _ h2.2).1 d.side
  have hCU : d.childOpen ω ≤ d.U ω := by
    rw [h3.1]; exact P1210.childWindow_le _ _ _
  obtain ⟨c, c1, c2, c3, c4⟩ := rest_small h01 hρ (P1210.anch_of_le aU hCU) h3.2.1
    (childValue_bound (S := d.system ω) h3.2.2) (fun ψ hψ => (h4 ψ hψ).2) φ hφ (eps_pos j)
  obtain ⟨n₀, rfl⟩ := he c
  have hmem : ω ∈ ⋃ n, E j n := by
    have : (⋃ n, E j n) = ⋃ n, A j (e n) := iUnion_disjointed
    rw [this]
    exact mem_iUnion.2 ⟨n₀, hφ, c1, c2, c3, c4⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
  refine ⟨e n, (hEA j n hn).2.1, (hEA j n hn).2.2.1, not_lt.1 fun h => hj ?_⟩
  exact mem_iUnion.2 ⟨n, ⟨hn, hG⟩, h⟩

/-- **The target.** -/
theorem Gap3_of : CriticalFK.P1246.Gap3 := by
  intro d P ℛ g v 𝒰 g' v' H HU
  obtain ⟨ρ, h01, hρ⟩ := exists_cuts
  obtain ⟨f, hf0, hf⟩ := exists_tests
  obtain ⟨M, hM⟩ := exists_massField
  filter_upwards [HU.mean, ae_all_iff.2 fun i =>
    one_test H.isBase HU.child_le HU.full h01 hρ (f i)] with ω h1 h2 hG b φ h0 hφ
  obtain ⟨hv, hm⟩ := h1 hG
  -- the listed tests
  have key : ∀ i, tsupport (f i) ⊆ points (d.U ω ⊓ d.V ω) →
      ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), v' ω z ≤ b) → g' ω (f i) ≤ b * mass (f i)) ∧
      ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), b ≤ v' ω z) → b * mass (f i) ≤ g' ω (f i)) := by
    intro i hi
    have hlim : Tendsto (fun j => thr j + |b| * eps j) atTop (𝓝 0) := by
      simpa using thr_tendsto.add (eps_tendsto.const_mul |b|)
    have hj : ∀ᶠ j in atTop,
        ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), v' ω z ≤ b) →
          g' ω (f i) - b * mass (f i) ≤ thr j + |b| * eps j) ∧
        ((∀ z ∈ points (d.childOpen ω ⊓ d.V ω), b ≤ v' ω z) →
          b * mass (f i) - g' ω (f i) ≤ thr j + |b| * eps j) := by
      filter_upwards [h2 i hG (hi.trans fun _ h => h.1)] with j ⟨c, c1, c2, c3⟩
      have hs : tsupport (mulT (f i) (ρ c)) ⊆ points (d.childOpen ω ⊓ d.V ω) := fun z hz =>
        ⟨c1 (tsupport_mulT_right _ _ hz), (hi (tsupport_mulT_left _ _ hz)).2⟩
      obtain ⟨a1, a2⟩ := density_bounds hv (χ := mulT (f i) (ρ c))
        (fun z => mul_nonneg (hf0 i z) (h01 c z).1) hs b
      rw [← hm _ hs] at a1 a2
      have e1 : g' ω (f i - mulT (f i) (ρ c)) = g' ω (f i) - g' ω (mulT (f i) (ρ c)) :=
        map_sub _ _ _
      rw [e1] at c3
      rw [P1246.mass_sub] at c2
      have c4 : |b * (mass (f i) - mass (mulT (f i) (ρ c)))| ≤ |b| * eps j := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left c2 (abs_nonneg _)
      obtain ⟨p1, p2⟩ := abs_le.1 c3
      obtain ⟨p3, p4⟩ := abs_le.1 c4
      exact ⟨fun h => by linarith [a1 h], fun h => by linarith [a2 h]⟩
    exact ⟨fun h => sub_nonpos.1 (ge_of_tendsto hlim (hj.mono fun j hj => hj.1 h)),
      fun h => sub_nonpos.1 (ge_of_tendsto hlim (hj.mono fun j hj => hj.2 h))⟩
  obtain ⟨i, hi, hlim⟩ := hf (d.U ω ⊓ d.V ω) φ h0 hφ
  have hmass : Tendsto (fun n => b * mass (f (i n))) atTop (𝓝 (b * mass φ)) := by
    have := (hlim M).const_mul b
    simpa only [hM] using this
  exact ⟨fun h => le_of_tendsto_of_tendsto' (hlim (g' ω)) hmass fun n => (key _ (hi n)).1 h,
    fun h => le_of_tendsto_of_tendsto' hmass (hlim (g' ω)) fun n => (key _ (hi n)).2 h⟩

#print axioms Gap3_of

end CriticalFK.P1318
