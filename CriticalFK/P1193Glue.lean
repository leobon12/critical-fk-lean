import CriticalFK.P1193Defs
import CriticalFK.P166Projective
import CriticalFK.I01StandardPaths

/-! P1193: from the limit laws of finitely many nodes to one limit law of the whole tree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open I01 P564

theorem prob_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} (hμ : IsProbabilityMeasure μ)
    {f : X → Y} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, preimage_univ]; exact measure_univ⟩

theorem entryLaw_probability (P : ℝ) (n : ℕ) (m : EntryMode) : IsProbabilityMeasure (entryLaw P n m) := by
  have := freshDisk_probability (some n)
  have h : Measurable fun v : S08.Filling × Seeds => entryTree P v.1 v.2 m :=
    (entryTree_measurable P).comp (measurable_id.prodMk measurable_const)
  exact prob_map this h

/-- Bounded continuous tests determine a finite law. -/
theorem law_ext {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (hE : Good E) {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ f : E →ᵇ ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  obtain ⟨_, _, _⟩ := hE
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure h

theorem good_slot : Good (Unit ⊕ S12.PrimaryNode) := (good_of Unit).sum good_node

/-- The first `k` addresses. -/
def adr (k : ℕ) (i : Fin k) : S12.Address := (Denumerable.eqv S12.Address).symm i

theorem look_measurable (I : Finset S12.Address) : Measurable (look I) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- One law for all depths. `μ` is any sequence of laws whose finite readings converge depth by depth. -/
theorem all_depths {μ : ℕ → Measure S12.PrimaryInput}
    (h : ∀ d, ∃ ν : Measure S12.PrimaryInput, IsProbabilityMeasure ν ∧ ∀ I : Finset S12.Address, (∀ a ∈ I, a.length < d) →
      ∀ f : (I → Unit ⊕ S12.PrimaryNode) →ᵇ ℝ,
        Tendsto (fun j => ∫ t, f (look I t) ∂μ j) atTop (𝓝 (∫ t, f (look I t) ∂ν))) :
    ∃ ν : Measure S12.PrimaryInput, IsProbabilityMeasure ν ∧ ∀ (I : Finset S12.Address)
      (f : (I → Unit ⊕ S12.PrimaryNode) →ᵇ ℝ),
        Tendsto (fun j => ∫ t, f (look I t) ∂μ j) atTop (𝓝 (∫ t, f (look I t) ∂ν)) := by
  let E := Unit ⊕ S12.PrimaryNode
  choose ν hν hlim using h
  let D : ℕ → ℕ := fun k => (Finset.univ.sup fun i : Fin k => (adr k i).length) + 1
  have hD : ∀ k (i : Fin k), (adr k i).length < D k := fun k i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin k => (adr k i).length) (Finset.mem_univ i))
  let rd : (k : ℕ) → S12.PrimaryInput → Fin k → E := fun k t i => t (adr k i)
  have hrd : ∀ k, Measurable (rd k) := fun k => measurable_pi_iff.2 fun i => measurable_pi_apply _
  -- the readings of the first `k` addresses converge
  have key : ∀ k d, (∀ i : Fin k, (adr k i).length < d) → ∀ f : (Fin k → E) →ᵇ ℝ,
      Tendsto (fun j => ∫ t, f (rd k t) ∂μ j) atTop (𝓝 (∫ t, f (rd k t) ∂ν d)) := by
    intro k d hd f
    let I : Finset S12.Address := Finset.univ.image (adr k)
    let g : (I → E) → Fin k → E := fun x i => x ⟨adr k i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hg : Continuous g := continuous_pi fun i => continuous_apply _
    refine hlim d I (fun a ha => ?_) (f.compContinuous ⟨g, hg⟩)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hd i
  let q : (k : ℕ) → Measure (Fin k → E) := fun k => (ν (D k)).map (rd k)
  have hq : ∀ k, IsProbabilityMeasure (q k) := fun k => by
    exact prob_map (hν (D k)) (hrd k)
  obtain ⟨_, _, _⟩ := good_slot
  have hc : ∀ k, (q (k + 1)).map (fun x (i : Fin k) => x i.castSucc) = q k := by
    intro k
    have := hν (D k); have := hν (D (k + 1))
    have hr : Continuous fun (x : Fin (k + 1) → E) (i : Fin k) => x i.castSucc := continuous_pi fun i => continuous_apply _
    have hcomp : (fun (x : Fin (k + 1) → E) (i : Fin k) => x i.castSucc) ∘ rd (k + 1) = rd k := rfl
    have e1 : (q (k + 1)).map (fun x (i : Fin k) => x i.castSucc) = (ν (D (k + 1))).map (rd k) := by
      rw [Measure.map_map hr.measurable (hrd _), hcomp]
    rw [e1]
    have := prob_map (hν (D (k + 1))) (hrd k)
    have := hq k
    refine law_ext good_slot.pi fun f => ?_
    rw [integral_map (hrd k).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map (hrd k).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact tendsto_nhds_unique (key k _ (fun i => hD (k + 1) i.castSucc) f) (key k _ (hD k) f)
  obtain ⟨Q, hQ, hQm⟩ := P166.exists_projective q hq hc
  let back : (ℕ → E) → S12.PrimaryInput := fun x a => x (Denumerable.eqv S12.Address a)
  have hb : Measurable back := measurable_pi_iff.2 fun a => measurable_pi_apply _
  refine ⟨Q.map back, prob_map hQ hb, fun I f => ?_⟩
  -- all addresses of `I` are among the first `k`
  obtain ⟨k, hk⟩ : ∃ k, ∀ a ∈ I, Denumerable.eqv S12.Address a < k :=
    ⟨I.sup (Denumerable.eqv S12.Address) + 1, fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)⟩
  let g : (Fin k → E) → I → E := fun x a => x ⟨Denumerable.eqv S12.Address a, hk a a.2⟩
  have hg : Continuous g := continuous_pi fun i => continuous_apply _
  have h1 := key k (D k) (hD k) (f.compContinuous ⟨g, hg⟩)
  have e1 : ∀ t, g (rd k t) = look I t := fun t => funext fun a => by
    simp only [g, rd, look, adr, Equiv.symm_apply_apply]
  have e2 : ∫ t, f (look I t) ∂Q.map back = ∫ t, f (g (rd k t)) ∂ν (D k) := by
    have a1 : Measurable fun t : S12.PrimaryInput => f (look I t) := f.continuous.measurable.comp (look_measurable I)
    have a2 : Measurable fun x : Fin k → E => f (g x) := f.continuous.measurable.comp hg.measurable
    have hp : Measurable fun (x : ℕ → E) (i : Fin k) => x i := measurable_pi_iff.2 fun i => measurable_pi_apply _
    rw [integral_map hb.aemeasurable a1.aestronglyMeasurable]
    have a3 := integral_map (μ := ν (D k)) (hrd k).aemeasurable a2.aestronglyMeasurable
    have a4 := integral_map (μ := Q) hp.aemeasurable a2.aestronglyMeasurable
    rw [hQm k] at a4
    rw [← a3]
    exact a4.symm
  rw [e2]
  simp only [← e1]
  exact h1

end CriticalFK.P1193
