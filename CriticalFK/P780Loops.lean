import CriticalFK.P780Action
import CriticalFK.P606Names
import CriticalFK.P614LoopChart

/-! P780: the loops of the whole-plane collection miss 0 and ∞. The existence of a cut of the
two-ended sphere already forbids loops through ∞ which miss 0; Möbius invariance does the rest. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P780
open S49 ST3

/-- With the conventions of S08 a loop through ∞ which misses 0 is a loop around 0. -/
theorem surrounds_of_pole {L : Loop} (hp : pole ∈ L.trace) (h0 : pt 0 ∉ L.trace) :
    S08.surroundsZero L := by
  rintro (h | h)
  · exact h0 h
  · have e : connectedComponentIn L.traceᶜ (OnePoint.infty : ST3.Sphere) = ∅ :=
      connectedComponentIn_eq_empty (fun h => h hp)
    rw [e] at h
    exact h

theorem valid_pole {r : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) : pole ∉ r.1.2.trace := by
  intro hp
  obtain ⟨z, -, he⟩ := H.sub hp
  exact OnePoint.coe_ne_infty z he

/-- Counted loops around 0 avoid ∞, for almost every sample. -/
theorem counted_avoid {J : Measure (Rec deletedPlane)} (H : SphereCut J) :
    ∀ᵐ x ∂twoEnded.prod S49.whole, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) →
      pole ∉ (occurrenceLoop i).trace := by
  have hm : MeasurableSet {L : Loop | pole ∉ L.trace} :=
    (P170.measurableSet_trace.preimage
      (measurable_id.prodMk (measurable_const (a := (pole : ST3.Sphere))))).compl
  have h1 : ∀ᵐ q ∂J.map Prod.fst, pole ∉ q.2.trace :=
    (ae_map_iff measurable_fst.aemeasurable (hm.preimage measurable_snd)).2
      (H.valid.mono fun r hr => valid_pole hr)
  rw [H.base] at h1
  filter_upwards [Measure.ae_ae_of_ae_bind (P793.measurable_base (W := deletedPlane) H.count).aemeasurable h1]
    with x hx i hi
  by_contra hc
  have h2 : counting S49.around x.2 {L | pole ∉ L.trace}ᶜ = 0 := by
    have h3 : (counting S49.around x.2).map (Prod.mk x) {q | pole ∉ q.2.trace}ᶜ = 0 := hx
    have hs : MeasurableSet {q : (CField × LoopCollection) × Loop | pole ∉ q.2.trace}ᶜ :=
      (hm.preimage measurable_snd).compl
    rwa [Measure.map_apply measurable_prodMk_left hs] at h3
  rw [P613.counting_apply P613.measurableSet_around _ hm.compl, ENNReal.tsum_eq_zero] at h2
  have h4 := h2 i
  rw [ite_eq_left ⟨hi, not_not.2 hc⟩] at h4
  exact one_ne_zero h4

/-- The inversion of the sphere. -/
abbrev ih : ST3.Sphere ≃ₜ ST3.Sphere := Lib.SphereTopology.invertHomeo

theorem ih_zero : ih (pt 0) = pole := by
  change invert (pt 0) = pole
  simp [pole, invert, pt]

theorem whole_inversion (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) :
    S49.whole.map (mapCollection ih) = S49.whole := by
  have he := hM wholeP hN.2.1 0 1 1 0 (by norm_num) ih (by
    intro w hw
    have hw' : w ≠ 0 := by simpa using hw
    change invert (pt w) = pt ((0 * w + 1) / (1 * w + 0))
    simpa using Lib.SphereTopology.invert_pt_of_ne hw')
  exact congrArg (fun P : ProbabilityMeasure LoopCollection => (P : Measure LoopCollection)) he

theorem pole_zero {J : Measure (Rec deletedPlane)} (H : SphereCut J) (h0 : twoEnded ≠ 0) :
    ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, pole ∈ (occurrenceLoop i).trace →
      pt 0 ∈ (occurrenceLoop i).trace := by
  have h := counted_avoid H
  have : (ae twoEnded).NeBot := ae_neBot.2 h0
  obtain ⟨k, hk⟩ := (Measure.ae_ae_of_ae_prod h).exists
  filter_upwards [hk] with Γ hΓ i hi
  by_contra hz
  exact hΓ i (surrounds_of_pole hi hz) hi

theorem ae_moved {f : ST3.Sphere ≃ₜ ST3.Sphere} (hf : S49.whole.map (mapCollection f) = S49.whole)
    {p : Loop → Prop} (h : ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, p (occurrenceLoop i)) :
    ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, p ((occurrenceLoop i).map f) := by
  have ht := ae_of_ae_map (mapCollection_continuous f).measurable.aemeasurable (hf.symm ▸ h)
  filter_upwards [ht] with Γ hΓ i
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  have := hΓ (e i)
  rwa [he] at this

theorem miss_pole (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames)
    {J : Measure (Rec deletedPlane)} (H : SphereCut J) (h0 : twoEnded ≠ 0) :
    ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace := by
  have key : ∀ n : ℕ, ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, pole ∈ (occurrenceLoop i).trace →
      pt (TopologicalSpace.denseSeq ℂ n) ∈ (occurrenceLoop i).trace := by
    intro n
    set z := TopologicalSpace.denseSeq ℂ n
    have h := ae_moved (whole_affine hM hN 1 (-z) one_ne_zero)
      (p := fun L => pole ∈ L.trace → pt 0 ∈ L.trace) (pole_zero H h0)
    filter_upwards [h] with Γ hΓ i hi
    have h1 := hΓ i
    rw [P38.loop_map_trace] at h1
    have h2 := h1 ⟨pole, hi, P38.affineSphere_infty _ _ _⟩
    have h3 : P38.affineSphere 1 (-z) one_ne_zero (pt z) = pt 0 := by
      change P38.affineSphere 1 (-z) one_ne_zero (OnePoint.some z) = _
      rw [P38.affineSphere_some, one_mul, add_neg_cancel]; rfl
    rw [← h3] at h2
    exact (P38.affineSphere 1 (-z) one_ne_zero).injective.mem_set_image.1 h2
  filter_upwards [ae_all_iff.2 key, (hW.2 _ hN.2.1).2.1] with Γ h1 h2 i hi
  obtain ⟨n, hn⟩ := P614.loop_omits_dense_point (h2.1 i)
  exact hn (h1 n i hi)

/-- **Simple disjoint loops which miss both marks.** -/
theorem loops_good (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames)
    {J : Measure (Rec deletedPlane)} (H : SphereCut J) (h0 : twoEnded ≠ 0) :
    ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' {0}ᶜ := by
  have h1 := miss_pole hW hM hN H h0
  have h2 := ae_moved (f := ih) (whole_inversion hM hN)
    (p := fun L => pole ∉ L.trace) h1
  filter_upwards [h1, h2, (hW.2 _ hN.2.1).2.1] with Γ a b c
  refine ⟨c, fun i x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact (a i hx).elim
  | coe z =>
    refine ⟨z, fun hz => b i ?_, rfl⟩
    rw [P38.loop_map_trace, ← ih_zero]
    rw [mem_singleton_iff] at hz
    subst hz
    exact ⟨_, hx, rfl⟩

end CriticalFK.P780
