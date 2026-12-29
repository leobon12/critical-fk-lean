import CriticalFK.P474DriverInverse
import CriticalFK.P106Side

/-! Joint forward maps and the universally measurable left-bank test. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT QuantumZipper
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

theorem driverForward_meas {X : Type} [MeasurableSpace X]
    {B : ℝ≥0 → X → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ x, Continuous fun t => B t x)
    {T : X → ℝ≥0} (hT : Measurable T) {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => fwdMap (fun t => B t.toNNReal x) (T x) (Z x) := by
  have h := (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param
    (W := fun x t => B t.toNNReal x - B 0 x)
    (fun x => ((hc x).comp continuous_real_toNNReal).sub continuous_const)
    (fun t => (hm t.toNNReal).sub (hm 0)) (fun _ => by simp)
    hT.coe_nnreal_real (fun x => (T x).coe_nonneg)
    (hZ.sub (Complex.measurable_ofReal.comp (hm 0)))).1
  simpa only [Pi.sub_apply, Function.comp_apply, ASep.GC.fwdMap_sub_const] using h

theorem eventually_left_iff {s : ℝ≥0} (hs : 0 < s) (E : ℝ → Prop) :
    (∀ᶠ u : ℝ in 𝓝[<] (s : ℝ), E u) ↔
      ∃ n, S05.rationalTime n < s ∧
        ∀ u : ℝ≥0, S05.rationalTime n < u → u < s → E u := by
  constructor
  · intro h
    obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (NNReal.coe_pos.2 hs)).1 h
    have hl2 : l.toNNReal < s := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
      exact max_lt hl (NNReal.coe_pos.2 hs)
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hl2)
    exact ⟨n, hn.2, fun u h1 h2 => hl' ⟨(Real.le_coe_toNNReal l).trans_lt
      (NNReal.coe_lt_coe.2 (hn.1.trans h1)), NNReal.coe_lt_coe.2 h2⟩⟩
  · rintro ⟨n, h1, h2⟩
    refine mem_of_superset (Ioo_mem_nhdsLT (NNReal.coe_lt_coe.2 h1)) fun u hu => ?_
    have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
    exact h2 ⟨u, hu0⟩ hu.1 hu.2

theorem negativeSide_null {X : Type} [MeasurableSpace X]
    {B : ℝ≥0 → X → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ x, Continuous fun t => B t x)
    {T : X → ℝ≥0} (hT : Measurable T) (hpos : ∀ x, 0 < T x)
    {Z : X → ℂ} (hZ : Measurable Z) (μ : Measure X) [SFinite μ] :
    NullMeasurableSet {x | ∀ᶠ u : ℝ in 𝓝[<] (T x : ℝ),
      (fwdMap (fun t => B t.toNNReal x) u (Z x)).re < 0} μ := by
  have he : {x | ∀ᶠ u : ℝ in 𝓝[<] (T x : ℝ),
      (fwdMap (fun t => B t.toNNReal x) u (Z x)).re < 0} =
      ⋃ n, ({x | S05.rationalTime n < T x} ∩
        {x | ∀ u : ℝ≥0, S05.rationalTime n < u → u < T x →
          (fwdMap (fun t => B t.toNNReal x) u (Z x)).re < 0}) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact eventually_left_iff (hpos x) _
  rw [he]
  refine NullMeasurableSet.iUnion fun n =>
    (measurableSet_lt measurable_const hT).nullMeasurableSet.inter ?_
  refine P106.null_forall μ ?_
  have hf : Measurable fun p : X × ℝ≥0 =>
      fwdMap (fun t => B t.toNNReal p.1) p.2 (Z p.1) :=
    driverForward_meas (fun t => (hm t).comp measurable_fst) (fun p => hc p.1)
      measurable_snd (hZ.comp measurable_fst)
  exact (measurableSet_lt measurable_const measurable_snd).imp
    ((measurableSet_lt measurable_snd (hT.comp measurable_fst)).imp
      (measurableSet_lt (Complex.measurable_re.comp hf) measurable_const))

end CriticalFK.P474
