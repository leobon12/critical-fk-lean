import CriticalFK.S15StatementsConclusions

/-! The scalar transverse contradiction and supported local probability transfer. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace CriticalFK.P329

/-- Fixed finite constants times a vanishing sequence cannot bound both factors
of an eventual product equal to one. -/
theorem U8_5_transverse_product_of : S15.U8_5_transverse_product := by
  intro b u v C₁ C₂ _ _ hb hprod hbound
  have ht₁ : Tendsto (fun j => ENNReal.ofReal (C₁ * b j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hb.const_mul C₁)
  have ht₂ : Tendsto (fun j => ENNReal.ofReal (C₂ * b j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hb.const_mul C₂)
  have hsmall₁ : ∀ᶠ j in atTop, ENNReal.ofReal (C₁ * b j) < 1 :=
    ht₁.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hsmall₂ : ∀ᶠ j in atTop, ENNReal.ofReal (C₂ * b j) < 1 :=
    ht₂.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  obtain ⟨j, hj, hbj, h₁j, h₂j⟩ :=
    (hprod.and (hbound.and (hsmall₁.and hsmall₂))).exists
  have hu : u j < 1 := lt_of_le_of_lt hbj.1 h₁j
  have hv : v j < 1 := lt_of_le_of_lt hbj.2 h₂j
  have hlt : u j * v j < 1 := calc
    u j * v j ≤ u j := mul_le_of_le_one_right zero_le hv.le
    _ < 1 := hu
  exact (ne_of_lt hlt) hj

/-- A measurable local event of probability one transfers along absolute
continuity of the joint field/readout laws. -/
theorem U8_5_volume_local_of : S15.U8_5_volume_local := by
  intro A B L V _ _ _ _ P Q _ _ field exactField read exactRead
    hf hef hr her hac E hE hP
  have hp : ∀ᵐ a ∂P, (field a, read a) ∈ E :=
    (mem_ae_iff_prob_eq_one (hE.preimage (hf.prodMk hr))).2 hP
  have hmap : ∀ᵐ z ∂P.map (fun a => (field a, read a)), z ∈ E :=
    (ae_map_iff (hf.prodMk hr).aemeasurable hE).2 hp
  exact (mem_ae_iff_prob_eq_one (hE.preimage (hef.prodMk her))).1
    (ae_of_ae_map (hef.prodMk her).aemeasurable (hac.ae_le hmap))

end CriticalFK.P329

#print axioms CriticalFK.P329.U8_5_transverse_product_of
#print axioms CriticalFK.P329.U8_5_volume_local_of
