import CriticalFK.P2164Twin
import CriticalFK.P2164
import CriticalFK.P2165

/-! P2126: charts for which few new labels fit are rare, with a bound which does not depend on the number of labels: two charts on one map whose tapes differ
at free labels only have the same free labels (`P2164.twin_turn`), and each fits to the other one. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2126
open I01 P564 P1192 P2164
open P1302 (setTape)

variable {c : FiniteChartCode} {S : Finset (S12.Address × ℕ)} {P : ℝ} {bound : ℕ} {m : MosaicMarks} {ε : ℝ}

/-- Keys of the pools of the labels in S. -/
def pools (S : Finset (S12.Address × ℕ)) (x : PalmSample) : S → List ℕ := fun e => poolAt x e.1.1

/-- Seeds with these keys. -/
def seedsOf (K : S → List ℕ) : Set SeedKey := {q | ∃ e : S, q = (2,K e,e.1.2)}

theorem seedsOf_pools (x : PalmSample) : seedsOf (pools S x) = labelKeys S x := rfl

theorem pools_measurable' (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : Measurable (pools S) :=
  measurable_fibres _ (index_measurable c) fun x y h => funext fun e => pool_index h (hS _ e.2)

/-- The charts for which few new labels fit. -/
def Thin (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (bound : ℕ) (P ε : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | (boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2) ∧ (∀ e ∈ S, P2126.Born z.1 e.1) ∧ pool S (Fits c S z.1 P z.2) < ENNReal.ofReal ε}

theorem thin_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : MeasurableSet (Thin c S bound P ε) := by
  have := seed_prob
  exact (measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and (P1115.realized_measurable c P))).inter
    ((measurableSet_setOfPred.2 ((born_measurable hS).comp measurable_fst)).inter
      (measurableSet_lt (measurable_measure_prodMk_left (fits_measurable hS P)) measurable_const))

/-- **One new draw.** -/
theorem thin_draw (hs : Started c) (hF : ∀ e ∈ S, Free c e) (x : PalmSample) :
    ∑' K : S → List ℕ, seedsLaw {v | (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε ∧ pools S (swap (seedsOf K) x v) = K} ≤ ENNReal.ofReal ε := by
  have := seed_prob
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  by_cases h : ∃ (K : S → List ℕ) (v : Seeds), (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε ∧ pools S (swap (seedsOf K) x v) = K
  swap
  · push Not at h
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun K => ?_) zero_le
    rw [show {v | (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε ∧ pools S (swap (seedsOf K) x v) = K} = ∅ from
      eq_empty_of_forall_notMem fun v hv => h K v hv.1 hv.2, measure_empty]
  obtain ⟨K₀,v₀,h1,h2⟩ := h
  set x₀ := swap (seedsOf K₀) x v₀ with hx₀
  have R : Ready c S P m x₀ := ⟨⟨h1.1.2,hs⟩,hF,h1.2.1⟩
  have e0 : labelKeys S x₀ = seedsOf K₀ := by rw [← seedsOf_pools, h2]
  have twin : ∀ K v, (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε → pools S (swap (seedsOf K) x v) = K →
      K = K₀ ∧ (fun e : S => mix (seedsOf K) (P562.palmTape x) v (labelKey x₀ e.1)) ∈ Fits c S x₀ P m := by
    intro K v k1 k2
    set u := mix (seedsOf K) (P562.palmTape x) v with hu
    have R' : Ready c S P m (setTape x₀ u) := ⟨⟨k1.1.2,hs⟩,hF,k1.2.1⟩
    have e1 : labelKeys S (setTape x₀ u) = seedsOf K := by
      rw [← seedsOf_pools]; exact congrArg seedsOf k2
    have hq : ∀ q, q ∉ labelKeys S x₀ → q ∉ labelKeys S (setTape x₀ u) → u q = x₀.2.1.2 q := fun q q1 q2 => by
      rw [e0] at q1; rw [e1] at q2
      have a1 : u q = P562.palmTape x q := ite_eq_right q2
      have a2 : x₀.2.1.2 q = P562.palmTape x q := ite_eq_right q1
      rw [a1, a2]
    refine ⟨?_,twin_fits R R' hq⟩
    have T := twin_turn R R' hq
    refine k2.symm.trans (Eq.trans (funext fun e => ?_) h2)
    change poolAt (setTape x₀ u) e.1.1 = poolAt x₀ e.1.1
    unfold poolAt; rw [caller_eq T (chart_callers R.base (R.free _ e.2).1)]; rfl
  rw [tsum_eq_single K₀ fun K hK => ?_]
  · refine le_trans (measure_mono (t := (fun v => (draws S x₀ v).1) ⁻¹' Fits c S x₀ P m) fun v hv => ?_) ?_
    · have e5 : (fun e : S => mix (seedsOf K₀) (P562.palmTape x) v (labelKey x₀ e.1)) = (draws S x₀ v).1 := funext fun e => by
        have : labelKey x₀ e.1 ∈ seedsOf K₀ := e0 ▸ ⟨e,rfl⟩
        exact ite_eq_left this
      rw [mem_preimage, ← e5]
      exact (twin K₀ v hv.1 hv.2).2
    · have hA := fits_set hS x₀ P m
      have e2 : seedsLaw ((fun v => (draws S x₀ v).1) ⁻¹' Fits c S x₀ P m) = pool S (Fits c S x₀ P m) := by
        have := Measure.map_apply (μ := seedsLaw) (draws_measurable (S := S) x₀) (hA.prod (.univ : MeasurableSet (univ : Set ℝ)))
        rw [draws_law R, Measure.prod_prod, measure_univ, mul_one] at this
        rw [this]; congr 1; ext v; simp
      rw [e2]; exact h1.2.2.le
  · rw [show {v | (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε ∧ pools S (swap (seedsOf K) x v) = K} = ∅ from
      eq_empty_of_forall_notMem fun v hv => hK (twin K v hv.1 hv.2).1, measure_empty]

theorem thin_le (hs : Started c) (hF : ∀ e ∈ S, Free c e) {ν : Measure PalmSample} [IsProbabilityMeasure ν] (hν : P2164.Even ν)
    (ρ : Measure MosaicMarks) [IsProbabilityMeasure ρ] : (ν.prod ρ) (Thin c S bound P ε) ≤ ENNReal.ofReal ε := by
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  have := P657.seeds_probability
  have hE := thin_measurable (P := P) (bound := bound) (ε := ε) hS
  rw [Measure.prod_apply_symm hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ε) fun m => ?_).trans (by simp)
  have hm : MeasurableSet ((fun x => (x,m)) ⁻¹' Thin c S bound P ε) := hE.preimage (by fun_prop)
  have hK : ∀ K, MeasurableSet {x | pools S x = K} := fun K => pools_measurable' hS (measurableSet_singleton K)
  have hA := fun K => hm.inter (hK K)
  have e : (fun x => (x,m)) ⁻¹' Thin c S bound P ε = ⋃ K, ((fun x => (x,m)) ⁻¹' Thin c S bound P ε ∩ {x | pools S x = K}) := by ext x; simp
  rw [e, measure_iUnion (fun K K' h => disjoint_left.2 fun x h1 h2 => h (h1.2.symm.trans h2.2)) hA]
  have step : ∀ K, ν ((fun x => (x,m)) ⁻¹' Thin c S bound P ε ∩ {x | pools S x = K}) =
      ∫⁻ x, seedsLaw {v | (swap (seedsOf K) x v,m) ∈ Thin c S bound P ε ∧ pools S (swap (seedsOf K) x v) = K} ∂ν := by
    intro K
    rw [← lintegral_indicator_one (hA K), ← hν (seedsOf K) _ (measurable_one.indicator (hA K))]
    refine lintegral_congr fun x => ?_
    have hr : MeasurableSet {v | swap (seedsOf K) x v ∈ (fun x => (x,m)) ⁻¹' Thin c S bound P ε ∩ {x | pools S x = K}} :=
      ((swap_measurable _).comp measurable_prodMk_left) (hA K)
    exact lintegral_indicator_one hr
  simp only [step]
  rw [← lintegral_tsum fun K => ?_]
  · exact (lintegral_mono fun x => thin_draw hs hF x).trans (by simp)
  · exact (measurable_measure_prodMk_left ((swap_measurable (seedsOf K)) (hA K))).aemeasurable

/-- **Charts for which few new labels fit are rare**, one bound for all finite sets of labels. -/
theorem thin_rare {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (h : IsBlockExtraction p F L)
    (hs : Started c) (bound : ℕ) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (S : Finset (S12.Address × ℕ)) (ε : ℝ), (∀ e ∈ S, Free c e) →
      finiteChartMeasure p c bound j {z | (∀ e ∈ S, P2126.Born (p.finite j z.1) e.1) ∧ pool S (Fits c S (p.finite j z.1) (p.scale j) z.2) < ENNReal.ofReal ε} ≤
        C * ENNReal.ofReal ε := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P657.seeds_probability
  have hB := P551.rankBox_finite (mosaicRequests c.key.requests).length bound
  refine ⟨hB.toFinset.card,ENNReal.natCast_lt_top _,?_⟩
  intro j S ε hF
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  have hm : Measurable (p.finite j) := (h.1.1.2.1 j).2.1
  have hlaw : P2164.Even (p.law.map (p.finite j)) := by rw [(h.1.1.2.1 j).2.2]; exact even_pair _
  have : IsProbabilityMeasure (p.law.map (p.finite j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) := (hm.comp measurable_fst).prodMk measurable_snd
  have hT := thin_measurable (P := p.scale j) (bound := bound) (ε := ε) hS
  let A : Set (Ω × MosaicMarks) := (fun z => (p.finite j z.1,z.2)) ⁻¹' Thin c S bound (p.scale j) ε
  have hA : MeasurableSet A := hf hT
  have one : ∀ l, (p.law.prod (P1688.marksWith l)) A ≤ if l ∈ hB.toFinset then ENNReal.ofReal ε else 0 := by
    intro l
    split_ifs with hl
    · have e : (p.law.prod (P1688.marksWith l)).map (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) =
          (p.law.map (p.finite j)).prod (P1688.marksWith l) := by
        have := (Measure.map_prod_map p.law (P1688.marksWith l) hm measurable_id).symm
        rwa [Measure.map_id] at this
      rw [← Measure.map_apply hf hT, e]
      exact thin_le hs hF hlaw _
    · have e : ∀ᵐ m ∂P1688.marksWith l, m.2 = l := by
        refine (ae_map_iff (by fun_prop) (measurable_snd (measurableSet_singleton l))).2 (.of_forall fun u => rfl)
      refine le_of_eq (measure_mono_null (t := univ ×ˢ {m : MosaicMarks | ¬ m.2 = l}) (fun z hz => ⟨mem_univ _,fun h2 => hl ?_⟩) ?_)
      · rw [Finite.mem_toFinset, ← h2]; exact ⟨hz.1.1.1.1,hz.1.1.2⟩
      · rw [Measure.prod_prod, ae_iff.1 e, mul_zero]
  have hsum : mosaicMarkLaw = Measure.sum P1688.marksWith := by
    rw [mosaicMarkLaw, Measure.count, Measure.prod_sum_right]
    exact congrArg Measure.sum (funext fun l => Measure.prod_dirac l)
  have hE := P1115.event_measurable p c bound j hm
  calc finiteChartMeasure p c bound j _ ≤ (p.law.prod mosaicMarkLaw) A := by
        rw [finiteChartMeasure, Measure.restrict_apply' hE]
        exact measure_mono fun z hz => ⟨hz.2,hz.1⟩
    _ = ∑' l, (p.law.prod (P1688.marksWith l)) A := by rw [hsum, Measure.prod_sum_right, Measure.sum_apply _ hA]
    _ ≤ ∑' l, if l ∈ hB.toFinset then ENNReal.ofReal ε else 0 := ENNReal.tsum_le_tsum one
    _ = _ := by
        rw [tsum_eq_sum (s := hB.toFinset) fun l hl => ite_eq_right hl, Finset.sum_congr rfl fun l hl => ite_eq_left hl, Finset.sum_const, nsmul_eq_mul]

end CriticalFK.P2126
#print axioms CriticalFK.P2126.thin_rare
