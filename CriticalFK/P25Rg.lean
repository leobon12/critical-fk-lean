import CriticalFK.P25Isl

/-! P25, existence: the random open set of the final cells with its values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- A random open set of the half-plane with two values, whose Gaussian characters have the mean of
the character of the field. -/
structure Rgn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ) (D : Ω → Set ℂ)
    (m : Ω → ℂ → ℝ) : Prop where
  op : ∀ ω, IsOpen (D ω)
  sub : ∀ ω, D ω ⊆ H
  comp : ∀ K, IsCompact K → MeasurableSet {ω | K ⊆ D ω}
  mm : Measurable fun q : Ω × ℂ => m q.1 q.2
  bd : ∃ B, ∀ ω z, |m ω z| ≤ B
  two : ∀ ω, ∀ z ∈ D ω, m ω z = -a ∨ m ω z = b
  lc : ∀ ω, ContinuousOn (m ω) (D ω)
  full : ∀ᵐ ω ∂P, volume (H \ D ω) = 0
  ni : ∀ᵐ ω ∂P, NI H (D ω)
  mgc : ∀ Φ : HTest, Measurable fun ω => gc (D ω) (m ω) Φ
  id : ∀ Φ : HTest, ∫ ω, gc (D ω) (m ω) Φ ∂P = gc H (fun _ => 0) Φ

namespace Tr
variable {T : Tr} {B : ℝ}

/-- The value at the point of the boundary cells. -/
def vf (T : Tr) (A : Set Nd) (ω : Om) (z : ℂ) : ℝ :=
  ∑' ν, (T.cl A ω ν).indicator (fun _ => (T.vl ν).1) z

theorem cl_eq {A : Set Nd} {ω : Om} {ν : Nd} (h : T.bd A ω ν) : T.cl A ω ν = V (T.ch ν ω) :=
  ite_eq_left h

theorem Ok.vf_eq (h : T.Ok B) {A : Set Nd} {ω : Om} {z : ℂ} {ν : Nd} (hν : z ∈ T.cl A ω ν) :
    T.vf A ω z = (T.vl ν).1 := by
  unfold vf
  rw [tsum_eq_single ν fun ν' hne => indicator_of_notMem (fun hz =>
    disjoint_left.1 ((h.cl_props A ω).2.2.1 hne) hz hν) _, indicator_of_mem hν]

theorem vf_zero {A : Set Nd} {ω : Om} {z : ℂ} (hz : ∀ ν, z ∉ T.cl A ω ν) : T.vf A ω z = 0 :=
  (tsum_congr fun ν => indicator_of_notMem (hz ν) _).trans tsum_zero

theorem Ok.mem_cl (h : T.Ok B) {A : Set Nd} {ω : Om} {z : ℂ} (hz : z ∈ T.rg A ω) :
    ∃ ν, T.bd A ω ν ∧ z ∈ T.cl A ω ν := by
  simp only [rg, mem_iUnion] at hz
  obtain ⟨ν, hν, hz⟩ := hz
  exact ⟨ν, hν, by rw [cl_eq hν]; exact hz⟩

theorem Ok.vf_le (h : T.Ok B) (A : Set Nd) (ω : Om) (z : ℂ) : |T.vf A ω z| ≤ B := by
  by_cases hz : ∃ ν, z ∈ T.cl A ω ν
  · obtain ⟨ν, hν⟩ := hz
    rw [h.vf_eq hν]; exact (h ν).bx.1
  · push Not at hz
    rw [vf_zero hz, abs_zero]; exact h.B_nonneg

theorem Ok.mvf (h : T.Ok B) (A : Set Nd) : Measurable fun q : Om × ℂ => T.vf A q.1 q.2 := by
  refine Measurable.tsum fun ν => ?_
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ T.cl A q.1 ν} := by
    have e : {q : Om × ℂ | q.2 ∈ T.cl A q.1 ν} = {q | tl A ν ∧ ν ∉ A} ∩ (Prod.fst ⁻¹' T.ex ν ∩
        {q : Om × ℂ | q.2 ∈ localCoord (T.ch ν q.1) '' H}) := by
      ext q
      by_cases hq : T.bd A q.1 ν
      · simp only [mem_ofPred_eq, cl_eq hq, mem_inter_iff, mem_preimage, V]
        exact ⟨fun hz => ⟨hq.1, hq.2, hz⟩, fun hz => hz.2.2⟩
      · have e2 : T.cl A q.1 ν = ∅ := ite_eq_right hq
        simp only [mem_ofPred_eq, e2, mem_empty_iff_false, false_iff]
        exact fun hz => hq ⟨hz.1, hz.2.1⟩
    rw [e]
    exact (MeasurableSet.const _).inter ((measurable_fst (h.mex ν)).inter
      (meas_image (h.gd ν) (h.mch ν) QuantumZipper.isOpen_H.measurableSet subset_rfl))
  have e : (fun q : Om × ℂ => (T.cl A q.1 ν).indicator (fun _ => (T.vl ν).1) q.2) =
      {q : Om × ℂ | q.2 ∈ T.cl A q.1 ν}.indicator fun _ => (T.vl ν).1 := by
    funext q; rfl
  rw [e]
  exact measurable_const.indicator hm

theorem Ok.vf_cont (h : T.Ok B) (A : Set Nd) (ω : Om) : ContinuousOn (T.vf A ω) (T.rg A ω) := by
  intro z hz
  obtain ⟨ν, -, hν⟩ := h.mem_cl hz
  have h1 : T.vf A ω =ᶠ[𝓝 z] fun _ => (T.vl ν).1 := by
    filter_upwards [((h.cl_props A ω).1 ν).mem_nhds hν] with w hw using h.vf_eq hw
  exact (continuousAt_const.congr h1.symm).continuousWithinAt

/-- The exponents of the cells add up. -/
theorem Ok.sum_eq (h : T.Ok B) {A : Set Nd} {ω : Om}
    (hA : ∀ ν, T.bd A ω ν → (T.vl ν).2 = (T.vl ν).1) (Φ : HTest) :
    Complex.exp (∑' ν, T.term Φ A ω ν) = gc (T.rg A ω) (T.vf A ω) Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.cl_props A ω
  have hi : IntegrableOn (fun z => T.vf A ω z * Φ z) (⋃ ν, T.cl A ω ν) := by
    refine Integrable.integrableOn ?_
    refine (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).bdd_mul (c := B)
      ((h.mvf A).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact h.vf_le A ω z
  have s1 := mean_hasSum h1 h3 hi
  have s2 := green_hasSum h1 h2 h3 Φ
  rw [h4] at s1 s2
  have s3 := ((Complex.hasSum_ofReal.2 s1).mul_left Complex.I).sub
    (Complex.hasSum_ofReal.2 (s2.mul_left (1 / 2)))
  have e : T.term Φ A ω = fun ν => Complex.I * ((∫ z in T.cl A ω ν, T.vf A ω z * Φ z : ℝ) : ℂ) -
      ((1 / 2 * zeroGFFTestCov (T.cl A ω ν) Φ Φ : ℝ) : ℂ) := by
    funext ν
    by_cases hν : T.bd A ω ν
    · have e1 : T.term Φ A ω ν = ee (T.ch ν ω) (T.vl ν) Φ := by
        unfold term E; rw [ite_eq_left hν.1, ite_eq_left hν.2]
      rw [e1, cl_eq hν]
      unfold ee
      congr 3
      refine setIntegral_congr_fun (h.gd ν ω).V_open.measurableSet fun z hz => ?_
      show two (T.vl ν).1 (T.vl ν).2 _ * Φ z = T.vf A ω z * Φ z
      rw [h.vf_eq (show z ∈ T.cl A ω ν by rw [cl_eq hν]; exact hz), hA ν hν, two_same]
    · have e1 : T.term Φ A ω ν = 0 := by
        unfold term E
        by_cases h5 : tl A ν ∧ ν ∉ A
        · rw [ite_eq_left h5, ite_eq_right fun h6 => hν ⟨h5, h6⟩]
        · rw [ite_eq_right h5]
      have e2 : T.cl A ω ν = ∅ := ite_eq_right hν
      rw [e1, e2, green_empty]; simp
  rw [e, s3.tsum_eq]; rfl

end Tr

/-- **The random set of a typed tree.** -/
theorem Typed.rgn {T : Tr} {p : Pm} {τ : Nd → Ty} {B : ℝ} (hT : Typed T p τ) (h : T.Ok B)
    (h0 : T.x0 = (0, 0)) (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) :
    Rgn T.P p.a p.b (T.rg (Typed.Nf p τ)) (T.vf (Typed.Nf p τ)) := by
  have hleaf : ∀ {ω ν}, T.bd (Typed.Nf p τ) ω ν → ν ≠ [] ∧ p.Leaf (τ ν) := fun hν => not_not.1 hν.1.2
  have hvl : ∀ {ω ν}, T.bd (Typed.Nf p τ) ω ν → T.vl ν = ((τ ν).x, (τ ν).x) := fun {ω ν} hν => by
    obtain ⟨h1, h2, -⟩ := hleaf hν
    rw [hT.vl ν h1]
    have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
      obtain rfl : k = .P := h
      rfl
    exact key _ h2
  have hsum := fun ω Φ => h.sum_eq (A := Typed.Nf p τ) (ω := ω) (fun ν hν => by rw [hvl hν]) Φ
  refine ⟨h.rg_open _, h.rg_sub _, fun K hK => ?_, h.mvf _, ⟨B, h.vf_le _⟩, fun ω z hz => ?_,
    h.vf_cont _, hT.full h, ?_, fun Φ => ?_, fun Φ => ?_⟩
  · exact meas_compact (F := T.ch) (fun ν => h.gd ν) (fun ν => h.mch ν)
      (A := fun ν => {ω | T.bd (Typed.Nf p τ) ω ν}) (fun ν => (MeasurableSet.const _).inter (h.mex ν)) hK
  · obtain ⟨ν, hν, hz⟩ := h.mem_cl hz
    rw [h.vf_eq hz, hvl hν]
    exact (hleaf hν).2.2
  · have hpr := fun ν => (h ν).prob
    have h1 : ∀ᵐ ω ∂T.P, ∀ ν, NI H ((T.S ν).reg (ω ν)) := ae_all_iff.2 fun ν =>
      (measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) ν).quasiMeasurePreserving.ae (hN ν)
    filter_upwards [hT.full h, h1] with ω h2 h3 using h.ni h2 h3
  · simp only [← hsum]
    exact Complex.measurable_exp.comp (Measurable.tsum fun ν => h.mterm Φ _ ν)
  · simp only [← hsum]
    rw [hT.id h Φ, exp_ee, h0, V_id]
    congr 1
    funext z; exact two_same 0 _

end CriticalFK.P25
