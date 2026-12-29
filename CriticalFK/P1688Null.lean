import CriticalFK.P1688Obst
import CriticalFK.P1630Defs

/-! P1688: almost surely no mark stays near one of the places which it has to avoid, at all large sizes and on all small scales (`quiet`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1688
open I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The laws of the finite samples are fair. -/
theorem Extr_fair (hp : P1630.Extr p) (j : ℕ) : Fair (p.law.map (p.finite j)) := by
  rcases hp with hp | ⟨n, hp, -⟩
  · rw [(hp.1.2.1 j).2.2]; exact fair_pair _
  · rw [(hp.2.2.1 j).2]; exact fair_exact _ _

/-- The mark `(b,i)` stays near its obstacles. -/
def Stays (p : PrimaryData Ω) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) (δ : ℝ) : Set (Ω × MosaicMarks) :=
  {z | ∀ k : ℕ, ∀ᶠ j in atTop, (p.finite j z.1, z.2) ∈ Near (p.scale j) h b I i N (δ * p.scale j) (p.scale j / (k + 1))}

theorem stays_null (hp : P1630.Extr p) (hs : Tendsto p.scale atTop atTop) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (p.law.prod mosaicMarkLaw) (Stays p h b I i N δ) = 0 := by
  have := hp.prob
  refine null_marks fun l => ?_
  refine never (p.law.prod (marksWith l)) (H := fun k j => (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) ⁻¹'
    Near (p.scale j) h b I i N (δ * p.scale j) (p.scale j / (k + 1))) (C := 2 * N / δ) (δ := fun j => N / δ / p.scale j)
    (tendsto_const_nhds.div_atTop hs) fun k => ?_
  filter_upwards [hs.eventually_gt_atTop 0] with j hj
  have hm := hp.meas j
  have : IsProbabilityMeasure (p.law.map (p.finite j)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1, z.2) := (hm.comp measurable_fst).prodMk measurable_snd
  have e : (p.law.prod (marksWith l)).map (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) = (p.law.map (p.finite j)).prod (marksWith l) := by
    have := (Measure.map_prod_map p.law (marksWith l) hm measurable_id).symm
    rwa [Measure.map_id] at this
  have hw : 0 ≤ p.scale j / ((k:ℝ) + 1) := by positivity
  rw [← Measure.map_apply hf (near_measurable _ _ _ _ _ _ _ _), e]
  refine (near_le (Extr_fair hp j) (marksWith l) (p.scale j) h b I i N (mul_pos hδ hj) hw).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- **Almost surely no mark stays near its obstacles.** -/
theorem quiet (hp : P1630.Extr p) (hs : Tendsto p.scale atTop atTop) (h : ℕ) : ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
    ∀ (b : S12.Address) (I : Finset ℕ) (i N k : ℕ), z ∉ Stays p h b I i N (1 / ((k:ℝ) + 1)) := by
  refine ae_all_iff.2 fun b => ae_all_iff.2 fun I => ae_all_iff.2 fun i => ae_all_iff.2 fun N => ae_all_iff.2 fun k => ?_
  exact measure_eq_zero_iff_ae_notMem.1 (stays_null hp hs h b I i N (by positivity))

end CriticalFK.P1688
