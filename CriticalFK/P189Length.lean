import CriticalFK.P189Proper
import CriticalFK.P189Borel
import CriticalFK.P170Count
import CriticalFK.S08StatementsPalm
import CriticalFK.P49ThreeMarks

/-! P189, `S09.IntrinsicLengthCorrect`: the intrinsic length of a loop is the length of every proper
actual cut, one Borel function of the sphere and the loop reads it, and it is positive. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P189
open S08 S09

/-- An almost sure property for almost every kernel holds for the mixture, if the exceptional set is
contained in a Borel set of zero mass. -/
theorem ae_bind {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {f : α → Measure β} (hf : AEMeasurable f m)
    {p : β → Prop} {N : Set β} (hN : MeasurableSet N) (hp : ∀ b ∉ N, p b) (h : ∀ᵐ a ∂m, f a N = 0) :
    ∀ᵐ b ∂m.bind f, p b := by
  refine measure_mono_null (fun b hb => ?_) (?_ : m.bind f N = 0)
  · by_contra hc; exact hb (hp b hc)
  · rw [Measure.bind_apply hN hf, lintegral_congr_ae h, lintegral_zero]

instance side_probability : IsProbabilityMeasure fairSide := ⟨by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

/-- The kernel which draws three area points. -/
theorem sampling_measurable : Measurable (fun x : ST2.State × ST3.LoopCollection =>
    (ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).map (fun p => (x, p))) := by
  let κ : Kernel (ST2.State × ST3.LoopCollection) ST2.Sphere := ⟨fun x => x.1.2, P49.state_area_measurable.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (x.1.2 : Measure ST2.Sphere))⟩
  let τ := (κ ×ₖ (κ ×ₖ κ)).map (fun p => ![p.1, p.2.1, p.2.2])
  have hm := ((Kernel.deterministic (id : ST2.State × ST3.LoopCollection → _) measurable_id) ×ₖ τ).measurable
  convert hm using 1
  funext x
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.map_apply _ P11.measurable_triple,
    Kernel.prod_apply, Kernel.prod_apply]
  rfl

/-- The kernel which counts the loops of a sampled sphere. -/
theorem marking_measurable : Measurable (fun y : SphereSample => ((loopCounting y.1.2).prod fairSide).map (fun p => (y, p))) := by
  let κ : Kernel SphereSample (ST3.Loop × Bool) :=
    (P170.countingKernel.comap (fun y : SphereSample => y.1.2) (measurable_snd.comp measurable_fst)) ×ₖ Kernel.const _ fairSide
  have hm := ((Kernel.deterministic (id : SphereSample → _) measurable_id) ×ₖ κ).measurable
  convert hm using 1
  funext y
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]
  rfl

/-- Almost every loop for the counting measure is every loop of the collection. -/
theorem ae_counting {Γ : ST3.LoopCollection} {p : ST3.Loop → Prop} :
    (∀ᵐ η ∂loopCounting Γ, p η) ↔ ∀ i : ST3.Occurrence Γ, p (ST3.occurrenceLoop i) := by
  have := ST3.occurrence_countable Γ
  have : PolishSpace ST3.Loop := ST3.loop_polish
  unfold loopCounting
  rw [Measure.ae_sum_iff]
  exact forall_congr' fun i => by rw [ae_dirac_eq]; exact Iff.rfl

/-- State and loop of a decorated marked sphere. -/
def forget (x : DecoratedPalmPoint) : ST2.State × ST3.Loop := (x.1, x.2.2.1)

theorem measurable_forget : Measurable forget :=
  measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- `S09.sphereSamplingLaw` for any law of the sphere and of the loops. -/
def samplingOf (P : Measure ST2.State) (ν : Measure ST3.LoopCollection) : Measure SphereSample :=
  (P.prod ν).bind (fun x => (ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)).map (fun p => (x, p)))

/-- `S09.sphereMarkedLaw` for any law of the sphere and of the loops. -/
def markedOf (P : Measure ST2.State) (ν : Measure ST3.LoopCollection) : Measure SphereMarked :=
  (samplingOf P ν).bind (fun y => ((loopCounting y.1.2).prod fairSide).map (fun p => (y, p)))

/-- An almost sure property of the marked loop holds for all loops at once. -/
theorem all_loops {P : Measure ST2.State} {ν : Measure ST3.LoopCollection} {G : ST2.State × ST3.Loop → Prop}
    (h : ∀ᵐ x ∂decoratedLoopPalm P ν, G (forget x)) :
    ∀ᵐ y ∂samplingOf P ν, ∀ i : ST3.Occurrence y.1.2, G (y.1.1, ST3.occurrenceLoop i) := by
  unfold decoratedLoopPalm at h
  have h1 : ∀ᵐ x ∂(P.prod ν),
      ∀ i : ST3.Occurrence x.2, G (x.1, ST3.occurrenceLoop i) := by
    filter_upwards [Measure.ae_ae_of_ae_bind P170.decorated_measurable.aemeasurable h] with x hx
    have m : Measurable (fun y : ST3.Loop × Bool => (x.1, x.2, y.1, y.2)) := by fun_prop
    have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map m.aemeasurable hx)
    refine (ae_counting (p := fun η => G (x.1, η))).1 (h2.mono fun η hη => ?_)
    obtain ⟨b, hb⟩ := hη.exists
    exact hb
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  unfold samplingOf
  refine ae_bind sampling_measurable.aemeasurable (N := Prod.fst ⁻¹' N) (measurable_fst hNm) (fun y hy => ?_) ?_
  · by_contra hc; exact hy (hN hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hx hp)

/-- The four clauses for any laws of the sphere, the loops and the disk loops with the cut identity. -/
theorem length_core {P : Measure ST2.State} {ν νd : Measure ST3.LoopCollection} [IsProbabilityMeasure νd]
    (h1 : CutIdentity 2 criticalPalmConstant P ν νd) (h2 : CriticalFK.S04.U4_3_intrinsic_version) :
    (∃ L : ST2.State × ST3.Loop → ℝ, Measurable L ∧
      (∀ᵐ y ∂samplingOf P ν, ∀ i : ST3.Occurrence y.1.2,
        intrinsicLength y.1.1 (ST3.occurrenceLoop i) = L (y.1.1, ST3.occurrenceLoop i)) ∧
      ∀ᵐ y ∂markedOf P ν, intrinsicLength y.1.1.1 y.2.1 = L (y.1.1.1, y.2.1)) ∧
    (∀ s η side p e, ActualPair 2 (s, η, side) p e → ProperPair p → intrinsicLength s η = p.1.1) ∧
    (∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, ProperPair p) ∧
    ∀ᵐ y ∂samplingOf P ν, ∀ i : ST3.Occurrence y.1.2, 0 < intrinsicLength y.1.1 (ST3.occurrenceLoop i) := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := h1
  obtain ⟨sq, q2⟩ := pair_facts h2
  have j2' : J.map (fun r => (r.2.1, r.2.2.2)) = (quantumPairLaw 2 criticalPalmConstant).prod (Measure.pi fun _ : Bool => νd) := j2
  have sJ : SigmaFinite J := SigmaFinite.of_map _ j5 (by rw [j2']; infer_instance)
  have proper : ∀ᵐ r ∂J, ProperPair r.2.1 := by
    refine ae_of_ae_map (p := fun q : QuantumPair × (Bool → ST3.LoopCollection) => ProperPair q.1) j5 ?_
    rw [j2']; exact Measure.quasiMeasurePreserving_fst.ae q2
  have := record_standard
  have := state_standard
  have : PolishSpace ST3.Loop := ST3.loop_polish
  obtain ⟨L, mL, hL⟩ := borel_version J (g := fun r : CutRecord => forget r.1) (measurable_forget.comp measurable_fst)
    (m := fun r : CutRecord => r.2.1.1.1) (by fun_prop) (F := fun x => intrinsicLength x.1 x.2) (by
      filter_upwards [j3, proper] with r hr hp
      exact ⟨intrinsicLength_eq h2 _ _ _ _ _ hr.1 hp, hr.1.1⟩)
  have e : J.map (fun r : CutRecord => forget r.1) = (decoratedLoopPalm P ν).map forget := by
    rw [← show J.map Prod.fst = decoratedLoopPalm P ν from j1, Measure.map_map measurable_forget measurable_fst]; rfl
  rw [e] at hL
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hL)
  have good : ∀ x ∉ N, intrinsicLength x.1 x.2 = L x ∧ 0 < intrinsicLength x.1 x.2 := fun x hx => by
    by_contra hc; exact hx (hN hc)
  have all := all_loops (G := fun x => x ∉ N) (ae_of_ae_map measurable_forget.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0))
  refine ⟨⟨L, mL, all.mono fun y hy i => (good _ (hy i)).1, ?_⟩, intrinsicLength_eq h2, q2, all.mono fun y hy i => (good _ (hy i)).2⟩
  have mN : MeasurableSet {y : SphereMarked | (y.1.1.1, y.2.1) ∈ N} := (by fun_prop : Measurable fun y : SphereMarked => (y.1.1.1, y.2.1)) hNm
  unfold markedOf
  refine ae_bind marking_measurable.aemeasurable mN (fun y hy => (good _ hy).1) ?_
  filter_upwards [all] with y hy
  rw [Measure.map_apply measurable_prodMk_left mN]
  have h5 : ∀ᵐ p ∂((loopCounting y.1.2).prod fairSide), (y.1.1, p.1) ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_counting (p := fun η => (y.1.1, η) ∉ N)).2 hy)
  exact measure_eq_zero_iff_ae_notMem.2 h5

/-- **The intrinsic length is correct**: `S09.IntrinsicLengthCorrect`. Only the first clause of P5.9
(the cut identity) is used. -/
theorem IntrinsicLengthCorrect_of (h1 : CriticalFK.S08.P5_9)
    (h2 : CriticalFK.S04.U4_3_intrinsic_version) : CriticalFK.S09.IntrinsicLengthCorrect :=
  length_core h1.1 h2

end CriticalFK.P189
