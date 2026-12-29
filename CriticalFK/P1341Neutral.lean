import CriticalFK.P1341Base
import CriticalFK.P1291Block
import CriticalFK.P1311Main

/-! P1341: almost every sample with its marks satisfies the premises of the comparison of the entries of
a block (`P1311.Good`, `P1291.Upright`, `P1291.Dense`, `P1291.Neutral`). -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open S48 I01 S07 S08 P1153 P1160

instance : IsProbabilityMeasure seedLaw := by
  constructor
  rw [seedLaw, Measure.restrict_apply_univ, Real.volume_Ico]; simp

/-- Two uniform numbers satisfy no linear equation with rational coefficients. -/
theorem no_relation : ∀ᵐ x ∂seedLaw.prod seedLaw, ∀ q r : ℚ, x.1 ≠ (q : ℝ) + (r : ℝ) * x.2 := by
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 = (q : ℝ) + (r : ℝ) * x.2} :=
    measurableSet_eq_fun measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
  rw [ae_iff]
  simp only [not_not]
  refine (Measure.measure_prod_null hm).2 ?_
  have h1 : ∀ᵐ u ∂seedLaw, u ∉ ({(q : ℝ)} : Set ℝ) := ae_restrict_of_ae ((countable_singleton _).ae_notMem volume)
  filter_upwards [h1] with u hu
  have hc : (Prod.mk u ⁻¹' {x : ℝ × ℝ | x.1 = (q : ℝ) + (r : ℝ) * x.2}).Subsingleton := by
    intro y hy y' hy'
    have hy : u = (q : ℝ) + (r : ℝ) * y := hy
    have hy' : u = (q : ℝ) + (r : ℝ) * y' := hy'
    have hr : (r : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hy
      exact hu hy
    exact mul_left_cancel₀ hr (by linarith)
  have h2 : ∀ᵐ y ∂seedLaw, y ∉ Prod.mk u ⁻¹' {x : ℝ × ℝ | x.1 = (q : ℝ) + (r : ℝ) * x.2} :=
    ae_restrict_of_ae (hc.countable.ae_notMem volume)
  exact measure_eq_zero_iff_ae_notMem.2 h2

/-- **Different neutral marks give different times.** -/
theorem marks_apart : ∀ᵐ m ∂mosaicMarkLaw, ∀ (lo hi : ℚ) k (lo' hi' : ℚ) k', lo < hi → lo' < hi' →
    mosaicTime m (.mark lo hi k) = mosaicTime m (.mark lo' hi' k') →
    MosaicTime.mark lo hi k = .mark lo' hi' k' := by
  have h1 : ∀ᵐ u ∂seedsLaw, ∀ k, u (4, [], k) ∉ range ((↑) : ℚ → ℝ) := ae_all_iff.2 fun k =>
    (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((countable_range _).ae_notMem volume))
  have h2 : ∀ᵐ u ∂seedsLaw, ∀ k k', k ≠ k' → ∀ q r : ℚ, u (4, [], k) ≠ (q : ℝ) + (r : ℝ) * u (4, [], k') := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ae_all_iff.2 fun hk => ?_
    have hi := (iIndepFun_infinitePi (P := fun _ : SeedKey => seedLaw) (X := fun _ => id)
      (fun _ => measurable_id)).indepFun (i := (4, [], k)) (j := (4, [], k')) (by simpa using hk)
    have mk : ∀ i : SeedKey, Measurable fun u : Seeds => id (u i) := fun i => measurable_pi_apply i
    have hm := (indepFun_iff_map_prod_eq_prod_map_map (mk _).aemeasurable (mk _).aemeasurable).1 hi
    have e : ∀ i : SeedKey, (Measure.infinitePi fun _ : SeedKey => seedLaw).map (fun u => id (u i)) = seedLaw :=
      fun i => (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) i).map_eq
    rw [e, e] at hm
    have h := no_relation
    rw [← hm] at h
    exact ae_of_ae_map ((mk _).prodMk (mk _)).aemeasurable h
  have := P657.seeds_probability
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_fst.ae h2]
    with m h1 h2 lo hi k lo' hi' k' hlt hlt' he
  simp only [mosaicTime] at he
  have hb : ((hi : ℝ) - lo) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hlt.ne')
  obtain rfl : k = k' := by
    by_contra hk
    refine h2 k k' hk ((lo' - lo) / (hi - lo)) ((hi' - lo') / (hi - lo)) ?_
    push_cast
    field_simp
    linarith
  by_cases hd : (hi : ℝ) - lo = hi' - lo'
  · rw [hd] at he
    have e1 : (lo : ℝ) = lo' := by linarith
    have e2 : (hi : ℝ) = hi' := by linarith
    have e1 : lo = lo' := by exact_mod_cast e1
    have e2 : hi = hi' := by exact_mod_cast e2
    rw [e1, e2]
  · have hd' := sub_ne_zero.2 hd
    refine absurd ⟨(lo' - lo) / ((hi - lo) - (hi' - lo')), ?_⟩ (h1 k)
    push_cast
    rw [div_eq_iff hd']
    linarith

/-- What `P1291.entries_firm` asks of one sample with its marks. -/
structure Ready {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (z : Ω × MosaicMarks) : Prop where
  good : P1311.Good p z.1
  upright : P1291.Upright p z.1
  dense : P1291.Dense p z.1
  neutral : P1291.Neutral p z.1 z.2
  bit : ∀ j, (p.finite j z.1).2.2.2 = false

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem ready_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Ready p z := by
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hs : ∀ᵐ ω ∂p.law, SliceBalance p ω := (P872.mesh_of_marked hp).mono fun ω h => h.2.2.2.2
  have hf : ∀ᵐ ω ∂p.law, P1311.CutoffFree p ω := (sound_ae h1 h3 hp).mono fun ω h a v hv =>
    (sound_node h hv).1.free
  have hω : ∀ᵐ ω ∂p.law, P1311.Good p ω ∧ Tame p ω ∧ ∀ j, (p.finite j ω).2.2.2 = false :=
    (P1311.good_ae hp hs hf).and ((tame_ae h1 h3 hp).and (P872.finite_ae hp.1 P1311.start_bit))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hω, neat_ae hp,
    Measure.quasiMeasurePreserving_snd.ae marks_apart] with z ⟨k1, k2, k3⟩ k4 k5
  refine ⟨k1, k2.held, k2.dense, ⟨fun a v hv lo hi k σ hlt hσ => ?_, k5⟩, k3⟩
  have := k4 a v hv lo hi k hlt
  rwa [← hσ, Real.toNNReal_coe] at this

end CriticalFK.P1341
