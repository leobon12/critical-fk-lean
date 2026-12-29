import CriticalFK.P1949Places
import CriticalFK.P596Law
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import CriticalFK.P1295Limit

/-! P1949: the limit law on positive size, as an equality of measures: source times view (`fair_law`), hence the law of the costs given the source and
the view is a kernel of the view alone (`cost_law`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

abbrev Block := BlockParameter × BlockPayload
def srcX (x : Block) : ℝ := srcN (payloadTree x.2 0 0 [])
def labX (x : Block) : Ring := labN (payloadTree x.2 0 0 [])
def restX (x : Block) : Read := (x.1,bareT (payloadTree x.2 0 0),costsOf x.2)
def bigX (x : Block) : ℝ := min (x.1.1 0) (durN (payloadTree x.2 0 0 []))
/-- Positive size, and the first exploration has a positive duration. -/
def Pos : Set Block := {x | 0 < bigX x}

theorem tree0_continuous : Continuous fun x : Block => payloadTree x.2 0 0 := by unfold payloadTree; fun_prop
theorem srcX_continuous : Continuous srcX := srcN_continuous.comp ((continuous_apply _).comp tree0_continuous)
theorem labX_continuous : Continuous labX := labN_continuous.comp ((continuous_apply _).comp tree0_continuous)
theorem costs_continuous : Continuous fun x : Block => costsOf x.2 := by unfold costsOf; fun_prop
theorem restX_continuous : Continuous restX :=
  continuous_fst.prodMk ((bareT_continuous.comp tree0_continuous).prodMk costs_continuous)
theorem size_continuous : Continuous fun x : Block => x.1.1 0 := by fun_prop
theorem bigX_continuous : Continuous bigX := size_continuous.min (durN_continuous.comp ((continuous_apply _).comp tree0_continuous))
theorem pos_measurable : MeasurableSet Pos := measurableSet_lt measurable_const bigX_continuous.measurable

section Ext
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]

theorem ext_two {μ ν : Measure (X × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ), ∫ p, f p.1 * g p.2 ∂μ = ∫ p, f p.1 * g p.2 ∂ν) : μ = ν :=
  Measure.ext_of_integral_mul_boundedContinuousFunction h
end Ext

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])
variable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))
variable {ρ : Measure Block} [IsFiniteMeasure ρ] {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)

/-- Remove the cutoff. -/
theorem uncut {t : Block → ℝ} (ht : Continuous t) {f : Block → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (h0 : ∀ ε > 0, ∫ x, f x * cut ε (t x) ∂ρ = 0) : ∫ x in {x | 0 < t x}, f x ∂ρ = 0 := by
  have h1 : Tendsto (fun n : ℕ => ∫ x, f x * cut (1 / ((n:ℝ) + 1)) (t x) ∂ρ) atTop (𝓝 (∫ x, {x | 0 < t x}.indicator f x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (hf.mul ((cut_continuous _).measurable.comp ht.measurable)).aestronglyMeasurable
    · have h1 : |cut (1 / ((n:ℝ) + 1)) (t x)| ≤ 1 := by rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le _ _
      simpa using prod_le (hC x) h1
    · have := (cut_limit (t x)).const_mul (f x)
      convert! this using 2
      by_cases hx : 0 < t x
      · rw [indicator_of_mem (show x ∈ {x | 0 < t x} from hx), ite_eq_left hx, mul_one]
      · rw [indicator_of_notMem (show x ∉ {x | 0 < t x} from hx), ite_eq_right hx, mul_zero]
  rw [← integral_indicator (measurableSet_lt measurable_const ht.measurable)]
  refine tendsto_nhds_unique h1 ?_
  simp only [h0 _ (show (0:ℝ) < 1 / (((_:ℕ):ℝ) + 1) by positivity)]
  exact tendsto_const_nhds

include h hm hP hw in
/-- **Source times view.** -/
theorem fair_law (hΨ : Rootless Ψ) : (ρ.restrict Pos).map (fun x => ((srcX x,labX x),restX x)) =
    (seedLaw.prod (ρ.restrict Pos)).map (fun q => ((q.1,labX q.2),restX q.2)) := by
  have m1 : Measurable fun x : Block => ((srcX x,labX x),restX x) :=
    (srcX_continuous.measurable.prodMk labX_continuous.measurable).prodMk restX_continuous.measurable
  have m2 : Measurable fun q : ℝ × Block => ((q.1,labX q.2),restX q.2) :=
    (measurable_fst.prodMk (labX_continuous.measurable.comp measurable_snd)).prodMk (restX_continuous.measurable.comp measurable_snd)
  refine ext_two fun F g => ?_
  have mt : Measurable fun p : (ℝ × Ring) × Read => F p.1 * g p.2 := by fun_prop
  have bd : ∀ p : (ℝ × Ring) × Read, |F p.1 * g p.2| ≤ ‖F‖ * ‖g‖ := fun p => prod_le (F.norm_coe_le_norm _) (g.norm_coe_le_norm _)
  have mt1 : Measurable fun x : Block => F (srcX x,labX x) * g (restX x) := mt.comp m1
  have mt2 : Measurable fun q : ℝ × Block => F (q.1,labX q.2) * g (restX q.2) := mt.comp m2
  rw [integral_map m1.aemeasurable mt.aestronglyMeasurable, integral_map m2.aemeasurable mt.aestronglyMeasurable,
    integral_prod_symm _ (Integrable.of_bound mt2.aestronglyMeasurable (‖F‖ * ‖g‖) (ae_of_all _ fun q => bd ((_,_),_)))]
  dsimp only
  simp only [integral_mul_const]
  have m3 : Measurable fun x : Block => (∫ v, F (v,labX x) ∂seedLaw) * g (restX x) :=
    ((ring_integral_continuous F).measurable.comp labX_continuous.measurable).mul (g.continuous.measurable.comp restX_continuous.measurable)
  have b3 : ∀ x : Block, |(∫ v, F (v,labX x) ∂seedLaw) * g (restX x)| ≤ ‖F‖ * ‖g‖ := fun x =>
    prod_le (ring_integral_le F _) (g.norm_coe_le_norm _)
  rw [← sub_eq_zero, ← integral_sub (Integrable.of_bound mt1.aestronglyMeasurable (‖F‖ * ‖g‖) (ae_of_all _ fun q => bd ((_,_),_)))
    (Integrable.of_bound m3.aestronglyMeasurable _ (ae_of_all _ b3))]
  refine uncut bigX_continuous (mt1.sub m3) (C := ‖F‖ * ‖g‖ + ‖F‖ * ‖g‖) (fun x => (abs_sub _ _).trans (add_le_add (bd ((_,_),_)) (b3 _))) fun ε hε => ?_
  rw [← fair_limit h hm hP hw hΨ F g hε]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (F (srcX x,labX x) * g (restX x) - (∫ v, F (v,labX x) ∂seedLaw) * g (restX x)) * cut ε (bigX x) =
    (F (srcX x,labX x) - ∫ v, F (v,labX x) ∂seedLaw) * (g (restX x) * cut ε (bigX x))
  ring

include h hm hP hw in
/-- The places are those of independent uniform points. -/
theorem places_law : (ρ.restrict {x | 0 < x.1.1 0}).map labX = (ρ.restrict {x | 0 < x.1.1 0}) univ • placeLaw := by
  have : IsFiniteMeasure ((ρ.restrict {x | 0 < x.1.1 0}) univ • placeLaw) := Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun K => ?_
  have mK := K.continuous.measurable
  have mL := labX_continuous.measurable
  have mKL : Measurable fun x : Block => K (labX x) := mK.comp mL
  rw [integral_map mL.aemeasurable mK.aestronglyMeasurable, integral_smul_measure]
  have h1 := uncut (ρ := ρ) size_continuous (f := fun x => K (labX x) - ∫ L, K L ∂placeLaw) (mKL.sub_const _) (C := ‖K‖ + |∫ L, K L ∂placeLaw|)
    (fun x => (abs_sub _ _).trans (add_le_add (K.norm_coe_le_norm _) le_rfl)) fun ε hε => places_limit h hm hP hw K hε
  rw [integral_sub (Integrable.of_bound mKL.aestronglyMeasurable ‖K‖ (ae_of_all _ fun x => K.norm_coe_le_norm _)) (integrable_const _),
    integral_const, sub_eq_zero] at h1
  exact h1

/-- What the law of the costs may read: parameter, places from the source, the rest of the tree. -/
abbrev Seen := BlockParameter × Ring × S12.PrimaryInput
def seenX (x : Block) : Seen := (x.1,labX x,bareT (payloadTree x.2 0 0))
theorem seenX_continuous : Continuous seenX :=
  continuous_fst.prodMk (labX_continuous.prodMk (bareT_continuous.comp tree0_continuous))

/-- The law of the costs given what is seen. -/
def costKernel (ρ : Measure Block) [IsFiniteMeasure ρ] : Kernel Seen (ℕ → ℝ≥0∞) :=
  condDistrib (fun x : Block => costsOf x.2) seenX (ρ.restrict Pos)
instance : IsMarkovKernel (costKernel ρ) := by unfold costKernel; infer_instance

include h hm hP hw in
/-- **The costs do not see the source.** -/
theorem cost_law (hΨ : Rootless Ψ) : (ρ.restrict Pos).map (fun x => ((seenX x,srcX x),costsOf x.2)) =
    (ρ.restrict Pos).map (fun x => (seenX x,srcX x)) ⊗ₘ (costKernel ρ).comap Prod.fst measurable_fst := by
  let e : (ℝ × Ring) × Read → (Seen × ℝ) × (ℕ → ℝ≥0∞) := fun p => (((p.2.1,p.1.2,p.2.2.1),p.1.1),p.2.2.2)
  have me : Measurable e := by fun_prop
  have m1 : Measurable fun x : Block => ((srcX x,labX x),restX x) :=
    (srcX_continuous.measurable.prodMk labX_continuous.measurable).prodMk restX_continuous.measurable
  have m2 : Measurable fun q : ℝ × Block => ((q.1,labX q.2),restX q.2) :=
    (measurable_fst.prodMk (labX_continuous.measurable.comp measurable_snd)).prodMk (restX_continuous.measurable.comp measurable_snd)
  have h1 := congrArg (Measure.map e) (fair_law h hm hP hw hΨ)
  rw [Measure.map_map me m1, Measure.map_map me m2] at h1
  have h2 := P596.marks_neutral (ρ.restrict Pos) seedLaw (f := seenX) (v := fun x : Block => costsOf x.2)
    seenX_continuous.measurable.aemeasurable costs_continuous.measurable.aemeasurable
  have h3 : (seedLaw.prod (ρ.restrict Pos)).map (e ∘ fun q => ((q.1,labX q.2),restX q.2)) =
      ((ρ.restrict Pos).prod seedLaw).map fun z => ((seenX z.1,z.2),costsOf z.1.2) := by
    rw [← Measure.prod_swap, Measure.map_map (me.comp m2) measurable_swap]
    rfl
  have h4 : (ρ.restrict Pos).map (fun x => ((seenX x,srcX x),costsOf x.2)) =
      (((ρ.restrict Pos).map seenX).prod seedLaw) ⊗ₘ (costKernel ρ).comap Prod.fst measurable_fst := (h1.trans h3).trans h2
  have h5 := congrArg Measure.fst h4
  rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst
    ((seenX_continuous.measurable.prodMk srcX_continuous.measurable).prodMk costs_continuous.measurable)] at h5
  have h5 : (ρ.restrict Pos).map (fun x => (seenX x,srcX x)) = ((ρ.restrict Pos).map seenX).prod seedLaw := h5
  rw [h4, h5]

end CriticalFK.P1949
