import CriticalFK.P870Inside
import CriticalFK.P618Same
import CriticalFK.P706Plan

/-! P870: a fixed point lies almost surely inside a loop of an affine invariant collection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical ENNReal

namespace CriticalFK.P870
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- Both points are uncovered. -/
def Two (z w : ℂ) : Set LoopCollection := {Γ | Out Γ z ∧ Out Γ w}

theorem measurableSet_two (z w : ℂ) : MeasurableSet (Two z w) :=
  ((measurable_id.prodMk measurable_const) measurableSet_out).inter
    ((measurable_id.prodMk measurable_const) measurableSet_out)

theorem two_affine {ν : ProbabilityMeasure LoopCollection} (hinv : P706.MobiusInvariant ν)
    {a : ℂ} (ha : a ≠ 0) (b z w : ℂ) :
    (ν : Measure LoopCollection) (Two (a * z + b) (a * w + b)) =
      (ν : Measure LoopCollection) (Two z w) := by
  have h := hinv a b 0 1 (by simpa using ha) (P38.affineSphere a b ha) (fun w _ => by simp)
  have h' : (ν : Measure LoopCollection).map (ST3.mapCollection (P38.affineSphere a b ha)) =
    (ν : Measure LoopCollection) := congrArg (fun P : ProbabilityMeasure LoopCollection =>
      (P : Measure LoopCollection)) h
  conv_lhs => rw [← h']
  rw [Measure.map_apply (ST3.mapCollection_continuous _).measurable (measurableSet_two _ _)]
  congr 1
  ext Γ
  exact and_congr (out_map (P38.affineSphere_infty a b ha) Γ (P38.affineSphere_some a b ha z))
    (out_map (P38.affineSphere_infty a b ha) Γ (P38.affineSphere_some a b ha w))

theorem lintegral_two (ν : Measure LoopCollection) [IsProbabilityMeasure ν] (v : ℂ) :
    ∫⁻ Γ, volume ({z | Out Γ z ∧ Out Γ (z + v)} ∩ closedBall (0 : ℂ) 1) ∂ν =
      ∫⁻ z in closedBall (0 : ℂ) 1, ν (Two z (z + v)) := by
  have hS : MeasurableSet {p : LoopCollection × ℂ | Out p.1 p.2 ∧ Out p.1 (p.2 + v)} :=
    measurableSet_out.inter
      ((measurable_fst.prodMk (measurable_snd.add_const v)) measurableSet_out)
  have h1 := Measure.prod_apply (μ := ν) (ν := volume.restrict (closedBall (0 : ℂ) 1)) hS
  rw [Measure.prod_apply_symm hS] at h1
  refine Eq.trans (lintegral_congr fun Γ => ?_) h1.symm
  rw [Measure.restrict_apply (measurable_prodMk_left hS)]
  rfl

theorem shift_out (Γ : LoopCollection) {h : ℕ → ℂ} (hh : Tendsto h atTop (𝓝 0)) :
    volume ({z | Out Γ z ∧ Out Γ (z + 0)} ∩ closedBall (0 : ℂ) 1) ≤
      liminf (fun n => volume ({z | Out Γ z ∧ Out Γ (z + h n)} ∩ closedBall (0 : ℂ) 1)) atTop := by
  have hK : IsCompact ({z | Out Γ z} ∩ closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).inter_left (isClosed_out Γ)
  simp only [add_zero, and_self]
  refine (P618.compact_shift hK hh).trans
    (liminf_le_liminf (Eventually.of_forall fun n => measure_mono ?_))
  rintro z ⟨h1, h2⟩
  exact ⟨⟨h1.1, h2.1⟩, h1.2⟩

/-- If 0 is uncovered, so is any other given point. -/
theorem out_of_out {ν : ProbabilityMeasure LoopCollection} (hinv : P706.MobiusInvariant ν)
    {w : ℂ} (hw : w ≠ 0) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), Out Γ 0 → Out Γ w := by
  set μ := (ν : Measure LoopCollection) with hμ
  have hv0 : volume (closedBall (0 : ℂ) 1) ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hv1 : volume (closedBall (0 : ℂ) 1) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hh : Tendsto h atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ∀ n, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (by positivity)
  have e0 : ∀ z : ℂ, μ (Two z (z + 0)) = μ (Two 0 0) := fun z => by
    simpa using two_affine hinv one_ne_zero z 0 0
  have e1 : ∀ z v : ℂ, v ≠ 0 → μ (Two z (z + v)) = μ (Two 0 w) := fun z v hv => by
    have := two_affine hinv (div_ne_zero hv hw) z 0 w
    rwa [mul_zero, zero_add, div_mul_cancel₀ _ hw, add_comm v z] at this
  have i0 := lintegral_two μ 0
  simp only [e0, setLIntegral_const] at i0
  have i1 := fun n => lintegral_two μ (h n)
  simp only [fun z n => e1 z (h n) (hne n), setLIntegral_const] at i1
  have hm : ∀ v : ℂ, Measurable fun Γ : LoopCollection =>
      volume ({z | Out Γ z ∧ Out Γ (z + v)} ∩ closedBall (0 : ℂ) 1) := fun v => by
    have hS : MeasurableSet {p : LoopCollection × ℂ |
        (Out p.1 p.2 ∧ Out p.1 (p.2 + v)) ∧ p.2 ∈ closedBall (0 : ℂ) 1} :=
      (measurableSet_out.inter
        ((measurable_fst.prodMk (measurable_snd.add_const v)) measurableSet_out)).inter
        (measurable_snd isClosed_closedBall.measurableSet)
    exact measurable_measure_prodMk_left hS
  have hle : μ (Two 0 0) * volume (closedBall (0 : ℂ) 1) ≤
      μ (Two 0 w) * volume (closedBall (0 : ℂ) 1) := by
    rw [← i0]
    refine (lintegral_mono fun Γ => shift_out Γ hh).trans
      ((lintegral_liminf_le fun n => hm (h n)).trans ?_)
    simp only [i1]
    exact (liminf_const _).le
  have hpq := (ENNReal.mul_le_mul_iff_left hv0 hv1).1 hle
  have hd : μ (Two 0 0 \ Two 0 w) = 0 := by
    have hsub : Two 0 w ⊆ Two 0 0 := fun Γ hΓ => ⟨hΓ.1, hΓ.1⟩
    rw [measure_sdiff hsub (measurableSet_two 0 w).nullMeasurableSet
      (measure_ne_top _ _), tsub_eq_zero_iff_le]
    exact hpq
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hd] with Γ hΓ h0
  by_contra hw'
  exact hΓ ⟨⟨h0, h0⟩, fun h => hw' h.2⟩

theorem Gap3_of : CriticalFK.P706.Gap3 := by
  intro ν hs hn hp hinv
  have hd : ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ n : ℕ,
      Out Γ 0 → Out Γ (TopologicalSpace.denseSeq ℂ n) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : TopologicalSpace.denseSeq ℂ n = 0
    · rw [h]; exact Eventually.of_forall fun _ => id
    · exact out_of_out hinv h
  filter_upwards [hs, hn, hp, hd] with Γ hs hn hp hd
  have h0 : ¬ Out Γ 0 := by
    intro h0
    have hall : ∀ z, Out Γ z := fun z =>
      (isClosed_out Γ).closure_subset_iff.2 (range_subset_iff.2 fun n => hd n h0)
        (TopologicalSpace.denseRange_denseSeq ℂ z)
    obtain ⟨i⟩ := hn
    obtain ⟨z, hz⟩ := loopInterior_nonempty (hs.1 i) (hp i)
    exact hall z i hz
  simp only [Out, not_forall, not_not] at h0
  obtain ⟨i, hi⟩ := h0
  have ho : IsOpen ((OnePoint.some : ℂ → ST3.Sphere) ⁻¹'
      connectedComponentIn (occurrenceLoop i).traceᶜ (OnePoint.some 0)) :=
    (P170.trace_isClosed _).isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hm : (0 : ℂ) ∈ (OnePoint.some : ℂ → ST3.Sphere) ⁻¹'
      connectedComponentIn (occurrenceLoop i).traceᶜ (OnePoint.some 0) :=
    mem_connectedComponentIn fun h => hi (Or.inl h)
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hm)
  exact ⟨δ, hδ, i, pole_notMem_closure (hp i) hi, image_subset_iff.2 hb⟩

#print axioms Gap3_of
end CriticalFK.P870
