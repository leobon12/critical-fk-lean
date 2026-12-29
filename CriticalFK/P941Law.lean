import CriticalFK.P616Defs
import CriticalFK.P941Fibre
import CriticalFK.P615ChartMeas
import CriticalFK.P612CutUnique
import CriticalFK.P613Count
import CriticalFK.P793Cut

/-! P941, part 1: the integral of a function of (outside, inside) over a cut law is the integral over the surfaces of the sum over the loops around 0 of the
mean over the roots. All functions of the surface are measurable, although the cut itself is found by `∃`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance : PolishSpace Loop := ST3.loop_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

variable {W : Window} {ρ : Sph}

def Kind (W : Window) (ρ : Sph) : Prop := (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole)
theorem Kind.win (h : Kind W ρ) : W = pWin ∨ W = deletedPlane := h.elim (fun h => .inl h.1) fun h => .inr h.1

abbrev Base (W : Window) := (Fld W × LoopCollection) × Loop
/-- A valid record. -/
def Valid (ρ : Sph) (r : Rec W) : Prop := LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core
/-- The root at the fraction `t` of the length. -/
def rootAt (r : Rec W) (t : ℝ) : ℂ := r.chart (label 2 r.core.1 t)

theorem Valid.chart {r : Rec W} (h : Valid ρ r) : RingChart 0 (inside r.1.2) (flat r.1.2.trace) r.2.1 r.chart :=
  Classical.epsilon_spec (h.inner.imp fun _ h => h.1)

theorem rootAt_cont {r : Rec W} (h : Valid ρ r) : Continuous (rootAt r) := by
  have hs := ENNReal.toReal_pos h.finite.1.1.ne' h.finite.1.2.1.ne
  have h1 : (1 : ℂ) ∈ S04.boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp
  exact (h.chart.cont.mono subset_union_right).comp_continuous (P91.label_cont hs h.finite.2 h1) fun t => P91.label_mem _ h1 t

/-- Mean over the roots. -/
def mean (G : Base W × ℂ → ℝ≥0∞) (r : Rec W) : ℝ≥0∞ := ∫⁻ t in Ico (0 : ℝ) 1, G (r.1, rootAt r t)

theorem base_sigma {M : Measure (Fld W)} {ν : Measure LoopCollection} [SigmaFinite M] [IsProbabilityMeasure ν] {N : Set (LoopCollection × Loop)}
    (hN : Measurable (counting N)) : SigmaFinite ((M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x)) := by
  set μ := (M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x)
  have mk := P793.measurable_base (W := W) hN
  let A : ℕ × ℕ × ℕ → Set (Base W) := fun k =>
    {y | y.1.1 ∈ spanningSets M k.1 ∧ counting N y.1.2 (P170.cell k.2.1) ≤ k.2.2 ∧ y.2 ∈ P170.cell k.2.1}
  let Z : Set (Base W) := {y | y.2 ∉ ⋃ n, P170.cell n}
  have mA : ∀ k, MeasurableSet (A k) := fun k => ((measurable_fst.fst (measurableSet_spanningSets M k.1))).inter
    ((measurableSet_le (((Measure.measurable_coe (P170.measurableSet_cell _)).comp hN).comp measurable_fst.snd) measurable_const).inter
      (measurable_snd (P170.measurableSet_cell _)))
  have mZ : MeasurableSet Z := (measurable_snd (MeasurableSet.iUnion P170.measurableSet_cell)).compl
  have hle : ∀ Γ : LoopCollection, counting N Γ ≤ P13.counting Γ := fun Γ => Measure.restrict_le_self
  refine Measure.sigmaFinite_of_countable (S := insert Z (range A)) ((countable_range A).insert Z) ?_ ?_
  · rintro s (rfl | ⟨k, rfl⟩)
    · rw [show μ Z = 0 from ?_]; · exact ENNReal.zero_lt_top
      rw [Measure.bind_apply mZ mk.aemeasurable]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [Measure.map_apply measurable_prodMk_left mZ]
      have h0 := congrArg (fun m : Measure Loop => m (⋃ n, P170.cell n)ᶜ) (P170.counting_cells x.2)
      have mc := (MeasurableSet.iUnion P170.measurableSet_cell).compl
      simp only [Measure.sum_apply _ mc, Measure.restrict_apply mc] at h0
      refine Measure.absolutelyContinuous_of_le (hle x.2) ?_
      refine h0.symm.trans (ENNReal.tsum_eq_zero.2 fun n => ?_)
      rw [show (⋃ n, P170.cell n)ᶜ ∩ P170.cell n = ∅ from ?_, measure_empty]
      exact eq_empty_of_forall_notMem fun z hz => hz.1 (mem_iUnion.2 ⟨n, hz.2⟩)
    · rw [Measure.bind_apply (mA k) mk.aemeasurable]
      have hb : ∀ x : Fld W × LoopCollection, (counting N x.2).map (Prod.mk x) (A k) ≤
          (spanningSets M k.1 ×ˢ (univ : Set LoopCollection)).indicator (fun _ => (k.2.2 : ℝ≥0∞)) x := fun x => by
        rw [Measure.map_apply measurable_prodMk_left (mA k)]
        by_cases h1 : x.1 ∈ spanningSets M k.1
        · rw [indicator_of_mem (by exact ⟨h1, trivial⟩)]
          by_cases h2 : counting N x.2 (P170.cell k.2.1) ≤ k.2.2
          · exact (measure_mono fun L hL => hL.2.2).trans h2
          · rw [show Prod.mk x ⁻¹' A k = ∅ from eq_empty_of_forall_notMem fun L hL => h2 hL.2.1, measure_empty]; exact zero_le
        · rw [show Prod.mk x ⁻¹' A k = ∅ from eq_empty_of_forall_notMem fun L hL => h1 hL.1, measure_empty]; exact zero_le
      refine (lintegral_mono hb).trans_lt ?_
      rw [lintegral_indicator_const ((measurableSet_spanningSets M k.1).prod MeasurableSet.univ), Measure.prod_prod, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_spanningSets_lt_top M k.1)
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ Z
    · exact mem_sUnion.2 ⟨Z, mem_insert _ _, hy⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 hy)
      have hf : counting N y.1.2 (P170.cell n) < ⊤ := (hle y.1.2 _).trans_lt (P170.counting_cell_finite y.1.2 n)
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hf.ne
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets M).symm ▸ mem_univ y.1.1 : y.1.1 ∈ ⋃ i, spanningSets M i)
      exact mem_sUnion.2 ⟨A (k, n, m), mem_insert_of_mem _ (mem_range_self _), hk, hm.le, hn⟩

section law
variable {M : Measure (Fld W)} {ν : Measure LoopCollection} [SigmaFinite M] [IsProbabilityMeasure ν] {J : Measure (Rec W)}

theorem cut_sigma {N : Set (LoopCollection × Loop)} (H : CutLaw W ρ M ν N J) : SigmaFinite J := by
  have := base_sigma (M := M) (ν := ν) H.count
  rw [← H.base] at this
  exact SigmaFinite.of_map J measurable_fst.aemeasurable this

/-- What holds for almost every counted loop holds for all loops around 0 of almost every surface. -/
theorem base_ae (hN : Measurable (counting around)) {P : Base W → Prop}
    (h : ∀ᵐ b ∂(M.prod ν).bind fun x => (counting around x.2).map (Prod.mk x), P b) :
    ∀ᵐ x ∂M.prod ν, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → P (x, occurrenceLoop i) := by
  obtain ⟨Z, hZ, mZ, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mk := P793.measurable_base (W := W) hN
  have mz : Measurable fun x : Fld W × LoopCollection => ((counting around x.2).map (Prod.mk x)) Z := (Measure.measurable_coe mZ).comp mk
  rw [Measure.bind_apply mZ mk.aemeasurable, lintegral_eq_zero_iff mz] at h0
  filter_upwards [h0] with x hx i hi
  by_contra hn
  have h1 : (counting around x.2) (Prod.mk x ⁻¹' Z) = 0 := by
    rw [← Measure.map_apply measurable_prodMk_left mZ]; exact hx
  have ms : MeasurableSet (Prod.mk x ⁻¹' Z) := measurable_prodMk_left mZ
  have mA : MeasurableSet {L : Loop | (x.2, L) ∈ S49.around} := measurable_prodMk_left P613.measurableSet_around
  rw [counting, Measure.restrict_apply ms, S08.loopCounting,
    Measure.sum_apply _ (ms.inter mA), ENNReal.tsum_eq_zero] at h1
  have h2 := h1 i
  rw [Measure.dirac_apply' _ (ms.inter mA), indicator_of_mem] at h2
  · exact one_ne_zero h2
  · exact ⟨hZ hn, hi⟩

theorem all_loops (H : CutLaw W ρ M ν around J) {Q : Rec W → Prop} (hQ : ∀ᵐ r ∂J, Q r) :
    ∀ᵐ x ∂M.prod ν, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) → ∃ r : Rec W, r.1 = (x, occurrenceLoop i) ∧ Q r := by
  have := cut_sigma H
  refine base_ae (M := M) (ν := ν) (P := fun b => ∃ r : Rec W, r.1 = b ∧ Q r) H.count ?_
  rw [← H.base]
  exact ae_image measurable_fst hQ

end law
end CriticalFK.P941
