import CriticalFK.P201Dir
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! P1205: smooth cutoffs inside a random window. They take countably many values, are chosen
measurably, and the uncovered area is summable. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal Manifold ContDiff
namespace CriticalFK.P1205
open S10

/-- Smooth cutoffs inside a random window: countably many values, chosen measurably, and so fast
that the uncovered area is summable. -/
structure IsCut (χ : ℕ → Window → PlaneTest) : Prop where
  sub : ∀ k D, tsupport (χ k D) ⊆ points D
  unit : ∀ k D z, 0 ≤ χ k D z ∧ χ k D z ≤ 1
  countable : ∀ k, (range (χ k)).Countable
  measurable : ∀ k f, MeasurableSet {D | χ k D = f}
  volume : ∀ k D, Bornology.IsBounded (points D) →
    volume (points D ∩ {z | χ k D z ≠ 1}) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)
  compact : ∀ D, Bornology.IsBounded (points D) → ∀ K : Set ℂ, IsCompact K → K ⊆ points D →
    ∀ᶠ k in atTop, ∀ z ∈ K, χ k D z = 1

/-- The compact set of a finite set of basis balls. -/
def Kc (s : Finset ℕ) : Set ℂ := ⋃ n ∈ s, closure (P201.bl n : Set ℂ)

theorem bl_bounded (n : ℕ) : Bornology.IsBounded (P201.bl n : Set ℂ) := by
  rw [← Nat.pair_unpair n, P201.bl_pair]
  exact Metric.isBounded_ball

theorem isCompact_Kc (s : Finset ℕ) : IsCompact (Kc s) :=
  s.isCompact_biUnion fun n _ => (bl_bounded n).isCompact_closure

/-- One smooth function for each compact set and each margin. -/
theorem exists_step (s : Finset ℕ) (m : ℕ) : ∃ f : PlaneTest,
    tsupport f ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s) ∧
    (∀ z ∈ Kc s, f z = 1) ∧ ∀ z, 0 ≤ f z ∧ f z ≤ 1 := by
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hC : IsCompact (Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s)) := (isCompact_Kc s).cthickening
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    (s := Kc s) (t := Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s)) (isCompact_Kc s).isClosed
    ((Metric.self_subset_thickening hm _).trans (interior_maximal
      (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening))
  have hs : tsupport f ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s) :=
    closure_minimal (fun z hz => by_contra fun h => hz (h2 z h)) hC.isClosed
  exact ⟨⟨f, f.contMDiff.contDiff, hC.of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ _ => trivial⟩, hs, fun z hz => h1.self_of_nhdsSet z hz, fun z => ⟨(h3 z).1, (h3 z).2⟩⟩

def step (s : Finset ℕ) (m : ℕ) : PlaneTest := Classical.choose (exists_step s m)

/-- The balls number `< n` whose closures lie in the window. -/
def balls (n : ℕ) (D : Window) : Finset ℕ :=
  (Finset.range n).filter fun i => closure (P201.bl i : Set ℂ) ⊆ points D

theorem Kc_balls_sub (n : ℕ) (D : Window) : Kc (balls n D) ⊆ points D :=
  iUnion₂_subset fun _ hi => (Finset.mem_filter.1 hi).2

theorem Kc_balls_mono (D : Window) : Monotone fun n => Kc (balls n D) := fun _ _ hnm =>
  iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (Finset.mem_filter.2
    ⟨Finset.mem_range.2 ((Finset.mem_range.1 (Finset.mem_filter.1 hi).1).trans_le hnm),
      (Finset.mem_filter.1 hi).2⟩) subset_rfl

/-- Every point has a basis ball whose closure lies in the window. -/
theorem exists_ball {D : Window} {z : ℂ} (hz : z ∈ points D) :
    ∃ i, z ∈ P201.bl i ∧ closure (P201.bl i : Set ℂ) ⊆ points D := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 D.isOpen z hz
  obtain ⟨i, hi, hs⟩ := P201.exists_bl (Metric.isOpen_ball (x := z) (ε := ε / 2))
    (Metric.mem_ball_self (by positivity))
  exact ⟨i, hi, (closure_mono hs).trans ((Metric.closure_ball_subset_closedBall).trans
    ((Metric.closedBall_subset_ball (by linarith)).trans h))⟩

theorem exists_compact_le {D : Window} {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ points D) :
    ∃ n, K ⊆ Kc (balls n D) := by
  choose! i hi hs using fun z (hz : z ∈ K) => exists_ball (hKD hz)
  obtain ⟨t, hc⟩ := hK.elim_nhds_subcover' (fun z _ => (P201.bl (i z) : Set ℂ))
    fun z hz => (P201.bl (i z)).isOpen.mem_nhds (hi z hz)
  refine ⟨t.sup (fun z => i z) + 1, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hc hz)
  exact mem_iUnion₂.2 ⟨i w, Finset.mem_filter.2 ⟨Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun z : K => i z) hw)), hs w w.2⟩, subset_closure hzw⟩

theorem measurable_balls (n : ℕ) : Measurable (balls n) := by
  apply measurable_to_countable'
  intro s
  have he : balls n ⁻¹' {s} = ⋂ i : ℕ,
      {D : Window | (i < n ∧ closure (P201.bl i : Set ℂ) ⊆ points D) ↔ i ∈ s} := by
    ext D
    simp only [balls, mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_range]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hi : MeasurableSet {D : Window | i < n ∧ closure (P201.bl i : Set ℂ) ⊆ points D} :=
    (MeasurableSet.const _).inter (MoT.S05M2.meas_sub (bl_bounded i).isCompact_closure)
  by_cases hs : i ∈ s
  · simpa only [hs, iff_true] using hi
  · simp only [hs, iff_false]
    exact hi.compl

theorem measurable_volume_diff (K : Set ℂ) :
    Measurable fun D : Window => volume (points D \ K) := by
  have he : (fun D : Window => volume (points D \ K)) =
      fun D => ⨆ n, volume (Kc (balls n D) \ K) := by
    funext D
    have hu : points D \ K = ⋃ n, Kc (balls n D) \ K := by
      rw [← iUnion_sdiff]
      congr 1
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun n => Kc_balls_sub n D)
      obtain ⟨n, hn⟩ := exists_compact_le isCompact_singleton (singleton_subset_iff.2 hz)
      exact mem_iUnion.2 ⟨n, hn rfl⟩
    rw [hu]
    exact Monotone.measure_iUnion fun n m h => sdiff_subset_sdiff_left (Kc_balls_mono D h)
  rw [he]
  exact Measurable.iSup fun n =>
    (measurable_of_countable fun s : Finset ℕ => volume (Kc s \ K)).comp (measurable_balls n)

/-- The stage: late enough, and the uncovered area is small. -/
def Late (k : ℕ) (D : Window) (n : ℕ) : Prop :=
  k ≤ n ∧ (volume (points D \ Kc (balls n D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k) ∨
    ∀ j, k ≤ j → ¬ volume (points D \ Kc (balls j D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k))

theorem exists_late (k : ℕ) (D : Window) : ∃ n, Late k D n := by
  by_cases h : ∃ j, k ≤ j ∧ volume (points D \ Kc (balls j D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)
  · obtain ⟨j, h1, h2⟩ := h
    exact ⟨j, h1, Or.inl h2⟩
  · exact ⟨k, le_rfl, Or.inr fun j hj h' => h ⟨j, hj, h'⟩⟩

def stage (k : ℕ) (D : Window) : ℕ := Nat.find (exists_late k D)

theorem measurableSet_small (k n : ℕ) : MeasurableSet
    {D : Window | volume (points D \ Kc (balls n D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)} := by
  have he : {D : Window | volume (points D \ Kc (balls n D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)} =
      ⋃ s : Finset ℕ, balls n ⁻¹' {s} ∩
        {D | volume (points D \ Kc s) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)} := by
    ext D
    simp
  rw [he]
  exact MeasurableSet.iUnion fun s => (measurable_balls n (measurableSet_singleton s)).inter
    (measurable_volume_diff _ measurableSet_Iic)

theorem measurable_stage (k : ℕ) : Measurable (stage k) := by
  refine measurable_find (exists_late k) fun n => ?_
  refine (MeasurableSet.const (k ≤ n)).inter ((measurableSet_small k n).union ?_)
  have he : {D : Window | ∀ j, k ≤ j →
      ¬ volume (points D \ Kc (balls j D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)} =
      ⋂ j : ℕ, {D | k ≤ j → ¬ volume (points D \ Kc (balls j D)) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) ^ k)} := by ext D; simp
  change MeasurableSet {D : Window | ∀ j, k ≤ j →
      ¬ volume (points D \ Kc (balls j D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k)}
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : k ≤ j
  · simp only [hj, true_implies]
    exact (measurableSet_small k j).compl
  · simp only [hj, false_implies, ofPred_true, MeasurableSet.univ]

theorem stage_small (k : ℕ) {D : Window} (hD : Bornology.IsBounded (points D)) :
    volume (points D \ Kc (balls (stage k D) D)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := by
  refine (Nat.find_spec (exists_late k D)).2.resolve_right fun h => ?_
  have ha : Antitone fun n => points D \ Kc (balls n D) := fun n m hnm =>
    sdiff_subset_sdiff_right (Kc_balls_mono D hnm)
  have ht : Tendsto (fun n => volume (points D \ Kc (balls n D))) atTop
      (𝓝 (volume (⋂ n, points D \ Kc (balls n D)))) := tendsto_measure_iInter_atTop (μ := (volume : Measure ℂ))
    (fun n => (D.isOpen.measurableSet.diff (isCompact_Kc (balls n D)).measurableSet).nullMeasurableSet)
    ha ⟨0, ((measure_mono sdiff_subset).trans_lt hD.measure_lt_top).ne⟩
  have he : ⋂ n, points D \ Kc (balls n D) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_compact_le isCompact_singleton
      (singleton_subset_iff.2 (mem_iInter.1 hz 0).1)
    exact (mem_iInter.1 hz n).2 (hn rfl)
  rw [he, measure_empty] at ht
  obtain ⟨n, h1, h2⟩ := ((ht.eventually (ge_mem_nhds
    (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (1 / 8) ^ k)))).and
      (eventually_ge_atTop k)).exists
  exact h n h2 h1

/-- The margin which fits in the window. -/
theorem exists_margin (s : Finset ℕ) (D : Window) : ∃ m : ℕ,
    Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s) ⊆ points D ∨ ¬ Kc s ⊆ points D := by
  by_cases h : Kc s ⊆ points D
  · obtain ⟨δ, hδ, hs⟩ := (isCompact_Kc s).exists_cthickening_subset_open D.isOpen h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, Or.inl ((Metric.cthickening_mono hm.le _).trans hs)⟩
  · exact ⟨0, Or.inr h⟩

def margin (s : Finset ℕ) (D : Window) : ℕ := Nat.find (exists_margin s D)

theorem measurable_margin (s : Finset ℕ) : Measurable (margin s) :=
  measurable_find (exists_margin s) fun _ =>
    (MoT.S05M2.meas_sub (isCompact_Kc s).cthickening).union
      (MoT.S05M2.meas_sub (isCompact_Kc s)).compl

/-- The code of the cutoff. -/
def code (k : ℕ) (D : Window) : Finset ℕ × ℕ :=
  (balls (stage k D) D, margin (balls (stage k D) D) D)

theorem measurable_code (k : ℕ) : Measurable (code k) := by
  apply measurable_to_countable'
  rintro ⟨s, m⟩
  have he : code k ⁻¹' {(s, m)} = (⋃ n, stage k ⁻¹' {n} ∩ balls n ⁻¹' {s}) ∩ margin s ⁻¹' {m} := by
    ext D
    simp only [code, mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨n, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [he]
  exact (MeasurableSet.iUnion fun n => (measurable_stage k (measurableSet_singleton n)).inter
    (measurable_balls n (measurableSet_singleton s))).inter
      (measurable_margin s (measurableSet_singleton m))

theorem step_spec (s : Finset ℕ) (m : ℕ) :
    tsupport (step s m) ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) (Kc s) ∧
    (∀ z ∈ Kc s, step s m z = 1) ∧ ∀ z, 0 ≤ step s m z ∧ step s m z ≤ 1 :=
  Classical.choose_spec (exists_step s m)

def cut (k : ℕ) (D : Window) : PlaneTest := step (code k D).1 (code k D).2

theorem cut_one {k : ℕ} {D : Window} {z : ℂ} (hz : z ∈ Kc (balls (stage k D) D)) : cut k D z = 1 :=
  (step_spec _ _).2.1 z hz

theorem cut_sub (k : ℕ) (D : Window) : tsupport (cut k D) ⊆ points D :=
  (step_spec _ _).1.trans ((Nat.find_spec (exists_margin (balls (stage k D) D) D)).resolve_right
    fun h => h (Kc_balls_sub _ D))

theorem cut_countable (k : ℕ) : (range (cut k)).Countable := by
  refine (countable_range fun p : Finset ℕ × ℕ => step p.1 p.2).mono ?_
  rintro f hf
  obtain ⟨D, rfl⟩ := mem_range.1 hf
  exact mem_range.2 (Exists.intro (code k D) rfl)

theorem cut_measurable (k : ℕ) (f : PlaneTest) : MeasurableSet {D | cut k D = f} := by
  have h : MeasurableSet {p : Finset ℕ × ℕ | step p.1 p.2 = f} := (Set.to_countable _).measurableSet
  have h2 := measurable_code k h
  exact h2

theorem cut_volume (k : ℕ) (D : Window) (hD : Bornology.IsBounded (points D)) :
    volume (points D ∩ {z | cut k D z ≠ 1}) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := by
  refine le_trans (measure_mono ?_) (stage_small k hD)
  intro z hz
  exact ⟨hz.1, fun h => hz.2 (cut_one h)⟩

theorem cut_unit (k : ℕ) (D : Window) (z : ℂ) : 0 ≤ cut k D z ∧ cut k D z ≤ 1 :=
  (step_spec (code k D).1 (code k D).2).2.2 z

theorem isCut_cut : IsCut cut where
  sub := cut_sub
  unit := cut_unit
  countable := cut_countable
  measurable := cut_measurable
  volume := cut_volume
  compact D _ K hK hKD := by
    obtain ⟨n, hn⟩ := exists_compact_le hK hKD
    filter_upwards [eventually_ge_atTop n] with k hk z hz
    exact cut_one (Kc_balls_mono D (hk.trans (Nat.find_spec (exists_late k D)).1) (hn hz))

end CriticalFK.P1205
