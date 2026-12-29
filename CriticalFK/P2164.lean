import CriticalFK.P2164Cell
import CriticalFK.P2126World
import CriticalFK.P2126Apart

/-! P2164: the corrected text of `P2126.Gap1`: the exact law of new labels and of the central coin given one key,
at every size. The chart event is cut into countably many cells; on each cell the test is averaged over the new seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P2164
open I01 P564 P1192 P2126

variable {c : FiniteChartCode} {S : Finset (S12.Address × ℕ)} {P : ℝ} {bound : ℕ} {κ : RawChartKey c}

/-- The marked maps with the key κ. -/
def Keyed (c : FiniteChartCode) (P : ℝ) (bound : ℕ) (κ : RawChartKey c) : Set (PalmSample × MosaicMarks) :=
  {z | (boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2) ∧ rawChartKey c z.1 P z.2 = κ}

theorem keyed_measurable : MeasurableSet (Keyed c P bound κ) :=
  measurableSet_setOfPred.2 ((((P1115.bounded_measurable c bound).comp measurable_snd).and (P1115.realized_measurable c P)).and
    (measurableSet_setOfPred.1 (rawChartKey_measurable c P (measurableSet_singleton κ))))

theorem born_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : Measurable fun x : PalmSample => ∀ e ∈ S, P2126.Born x e.1 := by
  refine measurable_fibres _ (index_measurable c) fun x y h => ?_
  exact propext (forall₂_congr fun e he => iff_of_eq (born_index h (hS e he)))

theorem bit_measurable (c : FiniteChartCode) : Measurable fun x : PalmSample => x.2.2.2 = false := by
  refine measurable_fibres _ (index_measurable c) fun x y h => ?_
  exact index_cases (Q := fun x y => (x.2.2.2 = false) = (y.2.2.2 = false)) (fun _ _ _ _ _ _ => rfl) h

/-- The part of the event which is cut into cells. -/
def Good (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (P : ℝ) (bound : ℕ) (κ : RawChartKey c) : Set (PalmSample × MosaicMarks) :=
  Keyed c P bound κ ∩ {z | (∀ e ∈ S, P2126.Born z.1 e.1) ∧ z.1.2.2.2 = false}

theorem cell_eq (hs : Started c) (hF : ∀ e ∈ S, Free c e) (i : Idx c) :
    Cell c S P bound κ i = Good c S P bound κ ∩ {z | index c z.1 = i} := by
  ext z
  constructor
  · rintro ⟨⟨h1, R, h2, h3⟩, h4⟩
    exact ⟨⟨⟨⟨h1, R.base.1⟩, h2⟩, R.born, h3⟩, h4⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩
    exact ⟨⟨h1, ⟨⟨h2, hs⟩, hF, h4⟩, h3, h5⟩, h6⟩

theorem good_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : MeasurableSet (Good c S P bound κ) :=
  keyed_measurable.inter (measurableSet_setOfPred.2 (((born_measurable hS).comp measurable_fst).and ((bit_measurable c).comp measurable_fst)))

/-- The test on one marked map. -/
def test (S : Finset (S12.Address × ℕ)) (f : (S → ℝ) × Bool → ℝ) (x : PalmSample) : ℝ :=
  f (fun e => poolLabel x e.1.1 e.1.2,centralCoin x)

theorem test_measurable {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f) : Measurable (test S f) := by
  refine hf.comp (Measurable.prodMk (measurable_pi_iff.2 fun e => ?_) central_measurable)
  exact (measurable_pi_apply e.1.2).comp ((measurable_pi_apply e.1.1).comp pools_measurable)

theorem test_fst {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f) : Measurable fun z : PalmSample × MosaicMarks => test S f z.1 :=
  (test_measurable hf).comp measurable_fst

section
variable [IsProbabilityMeasure (pairLaw P)] (hs : Started c) (hF : ∀ e ∈ S, Free c e) {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f)
  (hb : ∀ y, |f y| ≤ 1) (hfin : ((pairLaw P).prod mosaicMarkLaw) (Keyed c P bound κ) ≠ ∞)
include hs hF hf hb hfin

theorem cell_average (i : Idx c) : ∫ z in Cell c S P bound κ i, test S f z.1 ∂(pairLaw P).prod mosaicMarkLaw =
    ∫ z in Cell c S P bound κ i, freeMean c S f z.1 P z.2 ∂(pairLaw P).prod mosaicMarkLaw := by
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  have := P657.seeds_probability
  have hE : MeasurableSet (Cell c S P bound κ i) := by
    rw [cell_eq hs hF]
    exact (good_measurable hS).inter ((index_measurable c).comp measurable_fst (measurableSet_singleton i))
  rcases (Cell c S P bound κ i).eq_empty_or_nonempty with h | ⟨z0, h0⟩
  · rw [h]; simp
  have hfin' : ((pairLaw P).prod mosaicMarkLaw) (Cell c S P bound κ i) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin (measure_mono ?_)
    rw [cell_eq hs hF]
    exact inter_subset_left.trans inter_subset_left
  rw [average (F := fun z => test S f z.1) (even_marks (even_pair P) mosaicMarkLaw (drawnKeys S z0.1)) (fun z v w => Prod.ext (swap_swap _ _ _ _) rfl) hE hfin'
    (test_fst hf) fun z => hb _]
  refine setIntegral_congr_fun hE fun z hz => ?_
  have e : drawnKeys S z0.1 = drawnKeys S z.1 := keys_index hS (h0.2.trans hz.2.symm)
  dsimp only
  rw [e]
  exact cell_mean hz hf

theorem good_average : ∫ z in Good c S P bound κ, test S f z.1 ∂(pairLaw P).prod mosaicMarkLaw =
    ∫ z in Good c S P bound κ, freeMean c S f z.1 P z.2 ∂(pairLaw P).prod mosaicMarkLaw := by
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  have hi : ∀ i, MeasurableSet (Good c S P bound κ ∩ {z | index c z.1 = i}) := fun i =>
    (good_measurable hS).inter ((index_measurable c).comp measurable_fst (measurableSet_singleton i))
  have e : Good c S P bound κ = ⋃ i, Good c S P bound κ ∩ {z | index c z.1 = i} := by ext z; simp
  have hd : Pairwise fun i j => Disjoint (Good c S P bound κ ∩ {z | index c z.1 = i}) (Good c S P bound κ ∩ {z | index c z.1 = j}) :=
    fun i j hij => disjoint_left.2 fun z h h' => hij (h.2.symm.trans h'.2)
  have hg : ((pairLaw P).prod mosaicMarkLaw) (Good c S P bound κ) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have int : ∀ G : PalmSample × MosaicMarks → ℝ, Measurable G → (∀ z, |G z| ≤ 1) → IntegrableOn G (Good c S P bound κ) ((pairLaw P).prod mosaicMarkLaw) :=
    fun G hG h1 => Measure.integrableOn_of_bounded hg hG.aestronglyMeasurable (M := 1) (.of_forall h1)
  have i1 := int _ (test_fst hf) fun z => hb _
  have i2 := int _ (mean_measurable hS hf P) fun z => mean_le hS hb _ _ _
  rw [e] at i1 i2 ⊢
  rw [integral_iUnion hi hd i1, integral_iUnion hi hd i2]
  exact tsum_congr fun i => by rw [← cell_eq hs hF]; exact cell_average hs hF hf hb hfin i

theorem keyed_average : |∫ z in Keyed c P bound κ, test S f z.1 ∂(pairLaw P).prod mosaicMarkLaw -
    ∫ z in Keyed c P bound κ, freeMean c S f z.1 P z.2 ∂(pairLaw P).prod mosaicMarkLaw| ≤
      2 * (((pairLaw P).prod mosaicMarkLaw) (Keyed c P bound κ ∩ {z | ¬ ∀ e ∈ S, P2126.Born z.1 e.1})).toReal := by
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  set μ := (pairLaw P).prod mosaicMarkLaw with hμ
  have int : ∀ G : PalmSample × MosaicMarks → ℝ, Measurable G → (∀ z, |G z| ≤ 1) → IntegrableOn G (Keyed c P bound κ) μ :=
    fun G hG h1 => Measure.integrableOn_of_bounded hfin hG.aestronglyMeasurable (M := 1) (.of_forall h1)
  have i1 := int _ (test_fst hf) fun z => hb _
  have i2 := int _ (mean_measurable hS hf P) fun z => mean_le hS hb _ _ _
  have hsub : Good c S P bound κ ⊆ Keyed c P bound κ := inter_subset_left
  have hg := good_measurable (P := P) (bound := bound) (κ := κ) hS
  have h0 := good_average hs hF hf hb hfin
  have s1 := setIntegral_sdiff hg i1 hsub
  have s2 := setIntegral_sdiff hg i2 hsub
  have hbad : μ (Keyed c P bound κ \ Good c S P bound κ) ≤ μ (Keyed c P bound κ ∩ {z | ¬ ∀ e ∈ S, P2126.Born z.1 e.1}) := by
    have hbit : ∀ᵐ z ∂μ, z.1.2.2.2 = false := Measure.quasiMeasurePreserving_fst.ae (P1596.bit_ae P)
    refine measure_mono_ae ?_
    filter_upwards [hbit] with z hz h
    exact ⟨h.1, fun h' => h.2 ⟨h.1, h', hz⟩⟩
  have hfin2 : μ (Keyed c P bound κ ∩ {z | ¬ ∀ e ∈ S, P2126.Born z.1 e.1}) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hfin3 := ne_top_of_le_ne_top hfin2 hbad
  have h1 : ∫ z in Keyed c P bound κ, test S f z.1 ∂μ - ∫ z in Keyed c P bound κ, freeMean c S f z.1 P z.2 ∂μ =
      ∫ z in Keyed c P bound κ \ Good c S P bound κ, (test S f z.1 - freeMean c S f z.1 P z.2) ∂μ := by
    rw [integral_sub (i1.mono_set sdiff_subset) (i2.mono_set sdiff_subset)]
    linarith
  rw [h1]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Keyed c P bound κ \ Good c S P bound κ)
    (f := fun z => test S f z.1 - freeMean c S f z.1 P z.2) (C := 2) hfin3.lt_top fun z _ => by
      have a1 := abs_le.1 (hb (fun e => poolLabel z.1 e.1.1 e.1.2,centralCoin z.1))
      have a2 := abs_le.1 (mean_le hS hb z.1 P z.2)
      rw [Real.norm_eq_abs, abs_le]
      unfold test
      constructor <;> linarith
  exact h2.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin2 hbad) zero_le_two)

end

/-- **The corrected text of `P2126.Gap1`.** -/
theorem Gap1_repaired : Gap1 := by
  intro Ω _ p F L h c hc hs bound j κ S hF f hf hb
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (hF e he).1
  have hm : Measurable (p.finite j) := (h.1.1.2.1 j).2.1
  have p0 : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have p1 : IsProbabilityMeasure (pairLaw (p.scale j)) := by
    rw [← (h.1.1.2.1 j).2.2]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨mean_measurable hS hf _, ?_⟩
  set ν := p.law.prod mosaicMarkLaw with hν
  set T : Ω × MosaicMarks → PalmSample × MosaicMarks := fun z => (p.finite j z.1,z.2) with hT
  have hTm : Measurable T := (hm.comp measurable_fst).prodMk measurable_snd
  have hmap : ν.map T = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← (h.1.1.2.1 j).2.2]
    have := Measure.map_prod_map p.law mosaicMarkLaw hm measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  have hK : MeasurableSet {z | finiteKey p c j z = κ} := (rawChartKey_measurable c (p.scale j)).comp hTm (measurableSet_singleton κ)
  have hset : {z | finiteKey p c j z = κ} ∩ finiteChartEvent p c bound j = T ⁻¹' Keyed c (p.scale j) bound κ := by
    ext z; exact and_comm
  have hlaw : (finiteChartMeasure p c bound j).restrict {z | finiteKey p c j z = κ} = ν.restrict (T ⁻¹' Keyed c (p.scale j) bound κ) := by
    rw [finiteChartMeasure, Measure.restrict_restrict hK, hset]
  have hfin : ((pairLaw (p.scale j)).prod mosaicMarkLaw) (Keyed c (p.scale j) bound κ) ≠ ∞ := by
    have := finite_law h c bound j
    rw [← hmap, Measure.map_apply hTm keyed_measurable, ← Measure.restrict_apply_univ, ← hlaw]
    exact measure_ne_top _ _
  set w := ((finiteChartMeasure p c bound j) {z | finiteKey p c j z = κ})⁻¹ with hw
  have hg : givenKey p c bound j κ = w • ν.restrict (T ⁻¹' Keyed c (p.scale j) bound κ) := by
    unfold givenKey ProbabilityTheory.cond; rw [hlaw]
  have move : ∀ G : PalmSample × MosaicMarks → ℝ, Measurable G →
      ∫ z, G (T z) ∂givenKey p c bound j κ = w.toReal * ∫ z in Keyed c (p.scale j) bound κ, G z ∂(pairLaw (p.scale j)).prod mosaicMarkLaw := fun G hG => by
    rw [hg, integral_smul_measure, smul_eq_mul, ← hmap, setIntegral_map keyed_measurable hG.aestronglyMeasurable hTm.aemeasurable]
  have m1 := move _ (test_fst hf)
  have m2 := move _ (mean_measurable hS hf (p.scale j))
  have hB : MeasurableSet {z : PalmSample × MosaicMarks | ¬ ∀ e ∈ S, P2126.Born z.1 e.1} :=
    measurableSet_setOfPred.2 ((born_measurable hS).comp measurable_fst).not
  have m3 : givenKey p c bound j κ {z | ¬ ∀ e ∈ S, P2126.Born (p.finite j z.1) e.1} =
      w * ((pairLaw (p.scale j)).prod mosaicMarkLaw) (Keyed c (p.scale j) bound κ ∩ {z | ¬ ∀ e ∈ S, P2126.Born z.1 e.1}) := by
    rw [hg, Measure.smul_apply, smul_eq_mul, ← hmap, Measure.map_apply hTm (keyed_measurable.inter hB), preimage_inter, inter_comm,
      ← Measure.restrict_apply (hTm hB)]
    rfl
  have key := keyed_average hs hF hf hb hfin
  change |∫ z, test S f (T z).1 ∂givenKey p c bound j κ - ∫ z, freeMean c S f (T z).1 (p.scale j) (T z).2 ∂givenKey p c bound j κ| ≤ _
  rw [show (∫ z, test S f (T z).1 ∂givenKey p c bound j κ) = _ from m1, show (∫ z, freeMean c S f (T z).1 (p.scale j) (T z).2 ∂givenKey p c bound j κ) = _ from m2,
    m3, ENNReal.toReal_mul, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left key ENNReal.toReal_nonneg

#print axioms Gap1_repaired
end CriticalFK.P2164
