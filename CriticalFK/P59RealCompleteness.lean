import CriticalFK.P59Completeness
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P59
lemma exists_limit_of_cauchy_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ → Ω → ℝ}
    (hm : ∀ T, Measurable (X T))
    (hc : TendstoInMeasure P (fun p : ℝ × ℝ => fun h => X p.1 h - X p.2 h)
      (atTop ×ˢ atTop) (fun _ => 0)) :
    ∃ L, Measurable L ∧ TendstoInMeasure P X atTop L := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcn : TendstoInMeasure P
      (fun p : ℕ × ℕ => fun h => X (p.1 : ℝ) h - X (p.2 : ℝ) h)
      (atTop ×ˢ atTop) (fun _ => 0) := hc.comp (ns := fun p : ℕ × ℕ => ((p.1 : ℝ), (p.2 : ℝ)))
        ((hn.comp (tendsto_fst : Tendsto (@Prod.fst ℕ ℕ) (atTop ×ˢ atTop) atTop)).prodMk
          (hn.comp (tendsto_snd : Tendsto (@Prod.snd ℕ ℕ) (atTop ×ˢ atTop) atTop)))
  obtain ⟨L, hLm, hL⟩ := exists_limit_of_cauchy_inMeasure
    (X := fun n => X (n : ℝ)) (fun n => hm (n : ℝ)) hcn
  refine ⟨L, hLm, ?_⟩
  apply inMeasure_of_product (X := X) (Y := L) (l := (atTop : Filter ℝ))
    (Z := fun n : ℕ => X (n : ℝ)) (k := (atTop : Filter ℕ)) ?_ hL
  exact hc.comp (ns := fun p : ℝ × ℕ => (p.1, (p.2 : ℝ)))
    ((tendsto_fst : Tendsto (@Prod.fst ℝ ℕ) (atTop ×ˢ atTop) atTop).prodMk
      (hn.comp (tendsto_snd : Tendsto (@Prod.snd ℝ ℕ) (atTop ×ˢ atTop) atTop)))

end CriticalFK.P59
