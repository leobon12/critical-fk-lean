import CriticalFK.P2165Keep
import CriticalFK.P2165Borel
import CriticalFK.P2126Plan
import CriticalFK.P1688Law
import CriticalFK.P1115

/-! P2165: few free seeds are rare (`P2126.Gap2`). The seed of a label which the key does not contain is free, and the free set does not
read this seed; so if its mass is below ε, the seed hits it with probability below ε. Sum over the finitely many lists of ranks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2165
open I01 P2126 P1192 P564

/-- The key of the seed of label number k of the pool born at a. -/
def seedKey (a : S12.Address) (k : ℕ) (x : PalmSample) : SeedKey := (2,((mosaicCaller x a).map (·.poolKey)).getD [],k)

theorem seedKey_eq {x : PalmSample} {a : S12.Address} {k : ℕ} {e} (he : mosaicCaller x a = some e) : seedKey a k x = (2,e.poolKey,k) := by
  unfold seedKey; rw [he]; rfl

/-- The rare event on the space of the samples. -/
def Rare (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (a : S12.Address) (k : ℕ) (ε : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | (boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2) ∧ P2126.Born z.1 a ∧ seedLaw (freeSeeds c z.1 a k) < ENNReal.ofReal ε}

variable {c : FiniteChartCode} {bound : ℕ} {P : ℝ} {a : S12.Address} {k : ℕ} {ε : ℝ}

theorem rare_measurable : MeasurableSet (Rare c bound P a k ε) :=
  (measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and (P1115.realized_measurable c P))).inter
    ((measurableSet_setOfPred.2 ((born_measurable a).comp measurable_fst)).inter
      (measurableSet_lt ((free_measurable c a k).comp measurable_fst) measurable_const))

theorem rare_le (hS : Started c) (hk : Free c (a,k)) {ν : Measure PalmSample} [IsProbabilityMeasure ν] (hν : P1688.Fair ν)
    (ρ : Measure MosaicMarks) [IsProbabilityMeasure ρ] : (ν.prod ρ) (Rare c bound P a k ε) ≤ ENNReal.ofReal ε := by
  refine P1688.hit_le hν rare_measurable (q := seedKey a k) (key_measurable a k) ?_ ρ ?_
  · rintro ⟨x,m⟩ ⟨⟨-,hx⟩,⟨e,he,hf,-⟩,-⟩ r
    dsimp only at he hx ⊢
    rw [seedKey_eq he]
    exact seedKey_eq (x := P1688.redraw (2,e.poolKey,k) x r) (birth_same hx hk.1 he hf)
  · intro x m κ _
    rcases eq_empty_or_nonempty {r | (P1688.redraw κ x r,m) ∈ Rare c bound P a k ε ∧ seedKey a k (P1688.redraw κ x r) = κ} with h0 | ⟨r0,h1,h2⟩
    · rw [h0, measure_empty]; exact zero_le
    obtain ⟨⟨-,hx⟩,⟨e,he,hf,-⟩,hε⟩ := h1
    dsimp only at hx he hf hε
    rw [seedKey_eq he] at h2
    refine (measure_mono fun r hr => ?_).trans hε.le
    obtain ⟨⟨⟨-,hy⟩,-⟩,-⟩ := hr
    dsimp only at hy
    have e1 : P1688.redraw κ x r = P1688.redraw (2,e.poolKey,k) (P1688.redraw κ x r0) r := by
      rw [h2]
      have : Function.update (Function.update (P562.palmTape x) κ r0) κ r = Function.update (P562.palmTape x) κ r := by simp
      change _ = P1302.setTape x (Function.update (Function.update (P562.palmTape x) κ r0) κ r)
      rw [this]; rfl
    rw [e1] at hy
    have h3 := seed_free (k := k) hy hk.1 (birth_same hx hk.1 he hf) hf
    rw [free_same hx hk.1 he hf hk.2 hy hS] at h3
    have h4 : (P1688.redraw (2,e.poolKey,k) (P1688.redraw κ x r0) r).2.1.2 (2,e.poolKey,k) = r := Function.update_self ..
    rwa [h4] at h3

/-- **Few free seeds are rare.** -/
theorem Gap2_of : CriticalFK.P2126.Gap2 := by
  intro Ω _ p F L h c _ hS bound
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P657.seeds_probability
  have hB := P551.rankBox_finite (mosaicRequests c.key.requests).length bound
  refine ⟨hB.toFinset.card,ENNReal.natCast_lt_top _,?_⟩
  rintro j ⟨a,k⟩ ε hk -
  have hm : Measurable (p.finite j) := (h.1.1.2.1 j).2.1
  have hlaw : P1688.Fair (p.law.map (p.finite j)) := by rw [(h.1.1.2.1 j).2.2]; exact P1688.fair_pair _
  have : IsProbabilityMeasure (p.law.map (p.finite j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) := (hm.comp measurable_fst).prodMk measurable_snd
  let A : Set (Ω × MosaicMarks) := (fun z => (p.finite j z.1,z.2)) ⁻¹' Rare c bound (p.scale j) a k ε
  have hA : MeasurableSet A := hf rare_measurable
  have one : ∀ l, (p.law.prod (P1688.marksWith l)) A ≤ if l ∈ hB.toFinset then ENNReal.ofReal ε else 0 := by
    intro l
    split_ifs with hl
    · have e : (p.law.prod (P1688.marksWith l)).map (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) =
          (p.law.map (p.finite j)).prod (P1688.marksWith l) := by
        have := (Measure.map_prod_map p.law (P1688.marksWith l) hm measurable_id).symm
        rwa [Measure.map_id] at this
      rw [← Measure.map_apply hf rare_measurable, e]
      exact rare_le hS hk hlaw _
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

end CriticalFK.P2165
#print axioms CriticalFK.P2165.Gap2_of
