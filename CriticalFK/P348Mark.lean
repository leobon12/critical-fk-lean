import CriticalFK.P348Class
import CriticalFK.S15DefsTrials
import Mathlib.Probability.ProductMeasure

/-! P348: a small prototype failure makes the conditional failure mass small off a small set, uniformly in the tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open S10 S15

variable {U : Window} {V : Type*} [MeasurableSpace V]

/-- The mass of the failing slots, for a given local pair. -/
def failMass (t : ShellTests U V) (i : ℤ) (f : LocalPair U) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (t.catalogue.count f), phaseLaw {u | t.draw i j f u ∉ t.event i}

/-- Some active slot fails. -/
def failSet (t : ShellTests U V) (i : ℤ) : Set (LocalPair U × (ℕ → ℝ)) :=
  {p | ∃ j < t.catalogue.count p.1, t.draw i j p.1 (p.2 j) ∉ t.event i}

/-- The law of the seeds of one shell. -/
abbrev slotLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => phaseLaw

theorem sum_count (c : LocalPair U → ℕ) (F : ℕ → LocalPair U → ℝ≥0∞) (f : LocalPair U) :
    ∑ j ∈ Finset.range (c f), F j f = ∑' j, {f | j < c f}.indicator (F j) f := by
  rw [tsum_eq_sum (s := Finset.range (c f))]
  · exact Finset.sum_congr rfl fun j hj => (indicator_of_mem (show f ∈ {f | j < c f} from Finset.mem_range.1 hj) _).symm
  · exact fun j hj => indicator_of_notMem (show f ∉ {f | j < c f} from fun h => hj (Finset.mem_range.2 h)) _

theorem measurable_sum_count {c : LocalPair U → ℕ} (hc : Measurable c) {F : ℕ → LocalPair U → ℝ≥0∞} (hF : ∀ j, Measurable (F j)) :
    Measurable fun f => ∑ j ∈ Finset.range (c f), F j f := by
  simp only [sum_count]
  exact Measurable.ennreal_tsum fun j => (hF j).indicator (hc (measurableSet_Ioi (a := j)))

variable {t : ShellTests U V}

theorem measurable_fail (ht : t.Borel) (i : ℤ) (j : ℕ) :
    MeasurableSet {p : LocalPair U × ℝ | t.draw i j p.1 p.2 ∉ t.event i} := ht.2.1 i j (ht.2.2 i).compl

theorem measurable_slot (ht : t.Borel) (i : ℤ) (j : ℕ) : Measurable fun f => phaseLaw {u | t.draw i j f u ∉ t.event i} :=
  measurable_measure_prodMk_left (measurable_fail ht i j)

theorem measurable_failMass (ht : t.Borel) (i : ℤ) : Measurable (failMass t i) :=
  measurable_sum_count ht.1.1 (measurable_slot ht i)

theorem measurable_failSet (ht : t.Borel) (i : ℤ) : MeasurableSet (failSet t i) := by
  have e : failSet t i = ⋃ j : ℕ, {p : LocalPair U × (ℕ → ℝ) | j < t.catalogue.count p.1} ∩
      (fun p : LocalPair U × (ℕ → ℝ) => (p.1, p.2 j)) ⁻¹' {p | t.draw i j p.1 p.2 ∉ t.event i} := by
    ext p; simp [failSet]
  rw [e]
  refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ ?_
  · exact (ht.1.1.comp measurable_fst) (measurableSet_Ioi (a := j))
  · exact (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (measurable_fail ht i j)

/-- Given the local pair, a slot fails with probability at most the failing mass. -/
theorem slot_le (ht : t.Borel) (i : ℤ) (f : LocalPair U) : slotLaw {s | (f, s) ∈ failSet t i} ≤ failMass t i f := by
  have e : {s : ℕ → ℝ | (f, s) ∈ failSet t i} = ⋃ j ∈ Finset.range (t.catalogue.count f),
      (fun s : ℕ → ℝ => s j) ⁻¹' {u | t.draw i j f u ∉ t.event i} := by
    ext s; simp [failSet]
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  have hm : MeasurableSet {u : ℝ | t.draw i j f u ∉ t.event i} := (measurable_const.prodMk measurable_id) (measurable_fail ht i j)
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => phaseLaw) j).measure_preimage hm.nullMeasurableSet
  exact h

/-- **Uniform smallness of the failing mass.** -/
theorem mark {R : ℝ} {c : S14.AtomCatalogue (LocalPair U) ℕ} {draw : ℤ → ℕ → LocalPair U → ℝ → V} (hc : c.IsMeasurable)
    (hd : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2)) (hv : ∀ᵐ f ∂prototypePairLaw U R, c.ValidAt f)
    {ε δ : ℝ≥0∞} (hε : ε ≠ 0) (hεt : ε ≠ ⊤) (hδ : δ ≠ 0) : ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ E : ℤ → Set V, (∀ i, MeasurableSet (E i)) →
      ∀ i, (ShellTests.mk c draw E).prototypeFailure R i ≤ ENNReal.ofReal q₀ →
        prototypePairLaw U R {f | ε ≤ failMass ⟨c, draw, E⟩ i f} ≤ δ := by
  have hP : IsProbabilityMeasure (exteriorGauge R) := P342.exterior_prob R
  have hfin : IsFiniteMeasure (prototypePairLaw U R) := by unfold prototypePairLaw; infer_instance
  -- truncation
  let T : ℕ → Set (LocalPair U) := fun k => {f | ∃ j < c.count f, c.weight f j < ((k : ℝ≥0∞) + 1)⁻¹}
  have mT : ∀ k, MeasurableSet (T k) := fun k => by
    have e : T k = ⋃ j : ℕ, {f | j < c.count f} ∩ {f | c.weight f j < ((k : ℝ≥0∞) + 1)⁻¹} := by ext f; simp [T]
    rw [e]
    exact MeasurableSet.iUnion fun j => (hc.1 (measurableSet_Ioi (a := j))).inter ((hc.2.2 j) measurableSet_Iio)
  have hanti : Antitone T := fun k l hkl f ⟨j, hj, h⟩ => ⟨j, hj, h.trans_le (ENNReal.inv_le_inv.2 (by gcongr))⟩
  have hinter : prototypePairLaw U R (⋂ k, T k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hv] with f hf hfT
    rw [mem_iInter] at hfT
    have hsm : ∀ j < c.count f, ∃ k : ℕ, ∀ l ≥ k, ((l : ℝ≥0∞) + 1)⁻¹ ≤ c.weight f j := fun j hj => by
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hf.2.1 j hj).ne'
      refine ⟨k, fun l hl => (ENNReal.inv_le_inv.2 ?_).trans hk.le⟩
      exact (Nat.cast_le.2 hl).trans le_self_add
    choose! k hk using hsm
    obtain ⟨j, hj, h⟩ := hfT ((Finset.range (c.count f)).sup k)
    exact absurd h (not_lt.2 (hk j hj _ (Finset.le_sup (Finset.mem_range.2 hj))))
  have hlim := tendsto_measure_iInter_atTop (μ := prototypePairLaw U R) (fun k => (mT k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hδ))).exists
  let x : ℝ≥0∞ := min (ε * ((k : ℝ≥0∞) + 1)⁻¹ * (δ / 2)) 1
  have hk0 : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have hy : ε * ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := mul_ne_zero hε (ENNReal.inv_ne_zero.2 hk0)
  have hyt : ε * ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hεt (ENNReal.inv_ne_top.2 (by positivity))
  have hx0 : 0 < x := lt_min (pos_iff_ne_zero.2 (mul_ne_zero hy (ENNReal.half_pos hδ).ne')) one_pos
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hxr : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
  refine ⟨min (1 / 2) x.toReal, lt_min (by norm_num) hxr, (min_le_left _ _).trans_lt (by norm_num), fun E hE i hq => ?_⟩
  set t : ShellTests U V := ⟨c, draw, E⟩ with ht
  have hB : t.Borel := ⟨hc, hd, hE⟩
  let Φ : LocalPair U → ℝ≥0∞ := fun f => ∑ j ∈ Finset.range (c.count f), c.weight f j * phaseLaw {u | draw i j f u ∉ E i}
  have mΦ : Measurable Φ := measurable_sum_count hc.1 fun j => (hc.2.2 j).mul (measurable_slot hB i j)
  have hΦ : ∫⁻ f, Φ f ∂prototypePairLaw U R ≤ x := by
    refine hq.trans ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_)
    rw [ENNReal.ofReal_toReal hxt]
  have hsub : {f | ε ≤ failMass t i f} ⊆ T k ∪ {f | ε * ((k : ℝ≥0∞) + 1)⁻¹ ≤ Φ f} := fun f hf => by
    by_cases hT : f ∈ T k
    · exact Or.inl hT
    right
    have hw : ∀ j < c.count f, ((k : ℝ≥0∞) + 1)⁻¹ ≤ c.weight f j := fun j hj => not_lt.1 fun h => hT ⟨j, hj, h⟩
    calc ε * ((k : ℝ≥0∞) + 1)⁻¹ ≤ failMass t i f * ((k : ℝ≥0∞) + 1)⁻¹ := mul_le_mul_left hf _
      _ = ∑ j ∈ Finset.range (c.count f), ((k : ℝ≥0∞) + 1)⁻¹ * phaseLaw {u | draw i j f u ∉ E i} := by
          rw [mul_comm, failMass, Finset.mul_sum]
      _ ≤ Φ f := Finset.sum_le_sum fun j hj => mul_le_mul_left (hw j (Finset.mem_range.1 hj)) _
  have hmk : prototypePairLaw U R {f | ε * ((k : ℝ≥0∞) + 1)⁻¹ ≤ Φ f} ≤ δ / 2 := by
    refine (meas_ge_le_lintegral_div mΦ.aemeasurable hy hyt).trans ?_
    refine ENNReal.div_le_of_le_mul ((hΦ.trans (min_le_left _ _)).trans_eq (mul_comm _ _))
  calc _ ≤ prototypePairLaw U R (T k ∪ {f | ε * ((k : ℝ≥0∞) + 1)⁻¹ ≤ Φ f}) := measure_mono hsub
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hk.le hmk)
    _ = δ := ENNReal.add_halves δ

end CriticalFK.P348
