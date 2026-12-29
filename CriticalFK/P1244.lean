import CriticalFK.P1244Limit
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! P1244: uniform sign and level given the unsigned loops, for the sphere law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint BoundedContinuousFunction
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

variable {p : Bool} {Q : Measure WallSample}

/-- Labelled walls of the loop of a valid wall off the pole are of the same kind. -/
theorem labelled_valid {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (e k : Bool) :
    (labelled p e k W.loop).Valid := by
  refine ⟨hW.1, ?_⟩
  cases e
  · have h1 : pole ∈ W.side .left ∪ W.side .right := (P209.sides hW .left).union ▸ hp
    exact h1.elim (fun h => (outer_side hW h).1) fun h => (outer_side hW h).1
  · exact hp

theorem ae_avoids (hg : SphereGeometry p Q) : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace :=
  (P208.ae_wallCampbell_iff _ _).2 hg.avoids_pole

/-- The walls of the sphere law are labelled walls. -/
theorem sphere_labelled (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (hp : DiskPassage p Q) {B : ℕ → Set S10.Wall} (hB : ∀ j, DiskWindow p (B j))
    (hcov : ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace → ∃ m, W ∈ B m) :
    ∀ᵐ x ∂wallCampbell Q, ∃ e k : Bool, x.2 = labelled p e k x.2.loop := by
  let L : Set S10.Wall := {W | ∃ e k : Bool, W = labelled p e k W.loop}
  have hL : MeasurableSet L := by
    have h := measurableSet_labWindow p (MeasurableSet.univ (α := ST3.Loop))
    have he : labWindow p univ = L := ext fun W => ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rwa [he] at h
  have hz (j : ℕ) : wallCampbell Q (Prod.snd ⁻¹' (B j ∩ Lᶜ)) = 0 := by
    let a : S10.Wall → ℂ := Lᶜ.indicator fun _ => 1
    have ha : Measurable a := measurable_const.indicator hL.compl
    have ha1 (W : S10.Wall) : ‖a W‖ ≤ 1 := by
      by_cases h : W ∈ Lᶜ <;> simp [a, h]
    have h1 := wall_passage hp (hB j) ha ha1
    have h2 (R : ℕ) : ∫ x in Prod.snd ⁻¹' B j, a x.2 ∂diskCampbell p R = 0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [disk_ae_labelled hF p R] with x hx
      exact indicator_of_notMem (fun h : x.2 ∈ Lᶜ => h hx) _
    simp only [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    have hf : wallCampbell Q (Prod.snd ⁻¹' (B j ∩ Lᶜ)) < ∞ :=
      (measure_mono (preimage_mono inter_subset_left)).trans_lt (sphereWindow_finite hF hg hl (hB j))
    have h4 : (fun x : PalmSample => a x.2) =
        (Prod.snd ⁻¹' Lᶜ : Set PalmSample).indicator fun _ => (1 : ℂ) := rfl
    rw [h4, setIntegral_indicator (hL.compl.preimage measurable_snd), setIntegral_const,
      ← preimage_inter] at h3
    have h5 : (wallCampbell Q).real (Prod.snd ⁻¹' (B j ∩ Lᶜ)) = 0 := by simpa using h3
    exact ((ENNReal.toReal_eq_zero_iff _).1 h5).resolve_right hf.ne
  have hz' : ∀ᵐ x ∂wallCampbell Q, ∀ j, x.2 ∉ B j ∩ Lᶜ :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hz j)
  filter_upwards [hz', ae_wallCampbell_valid hg.valid, ae_avoids hg] with x hx hv ha
  obtain ⟨m, hm⟩ := hcov x.2 hv ha
  by_contra hn
  exact hx m ⟨hm, hn⟩

variable {C : Set ST3.Loop}

/-- Equality of the two measures on one window of loops. -/
theorem sphere_measure (hF : S43.U6_1a) (hd : DiskSignFactorization) (hs : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (hp : DiskPassage p Q) (hE : Enclosed Q)
    (hlab : ∀ᵐ x ∂wallCampbell Q, ∃ e k : Bool, x.2 = labelled p e k x.2.loop)
    (hC : MeasurableSet C) (hW : DiskWindow p (labWindow p C)) (e k : Bool) :
    (((wallCampbell Q).restrict {x | x.2 ∈ labelSet p e k}).map
        fun x => (unmarked x.1.2, x.2.loop)).restrict (Prod.snd ⁻¹' C) =
      ((1 / 4 : ℝ≥0∞) • loopPalm Q).restrict (Prod.snd ⁻¹' C) := by
  let := ST3.collection_secondCountable
  let := P12.loop_secondCountable
  have hC' : MeasurableSet (Prod.snd ⁻¹' C : Set (ST3.LoopCollection × ST3.Loop)) :=
    hC.preimage measurable_snd
  have hfin := sphereWindow_finite hF hs hl hW
  have hU : Measurable fun x : PalmSample => (unmarked x.1.2, x.2.loop) := measurable_unsign
  have hpalm : loopPalm Q (Prod.snd ⁻¹' C) < ∞ := by
    rw [loopPalm, Measure.map_apply hU hC', measure_congr (labWindow_ae hlab)]
    exact hfin
  have f1 : IsFiniteMeasure ((((wallCampbell Q).restrict {x | x.2 ∈ labelSet p e k}).map
      fun x => (unmarked x.1.2, x.2.loop)).restrict (Prod.snd ⁻¹' C)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.map_apply hU hC']
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [measure_congr (labWindow_ae hlab)]
    exact hfin
  have f2 : IsFiniteMeasure (((1 / 4 : ℝ≥0∞) • loopPalm Q).restrict (Prod.snd ⁻¹' C)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) hpalm
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hb : 0 < ‖f‖ + 1 := by positivity
  let g : ST3.LoopCollection × ST3.Loop → ℂ := fun y => ((f y / (‖f‖ + 1) : ℝ) : ℂ)
  have hc : Continuous g := Complex.continuous_ofReal.comp (f.continuous.div_const _)
  have h1 (y) : ‖g y‖ ≤ 1 := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg hb.le, div_le_one hb]
    exact (f.norm_coe_le_norm y).trans (by linarith)
  have h := sphere_window hF hd hs hl hp hE hC hW hc.measurable hc h1 e k
  rw [window_integral_label hlab hC hc.measurable (measurableSet_labelSet p e k),
    window_integral hlab hC hc.measurable, ← integral_smul_measure, ← Measure.restrict_smul] at h
  change ∫ y in _, ((f y / (‖f‖ + 1) : ℝ) : ℂ) ∂_ = ∫ y in _, ((f y / (‖f‖ + 1) : ℝ) : ℂ) ∂_ at h
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj, integral_div,
    integral_div] at h
  exact (div_left_inj' hb.ne').1 h

/-- **Uniform sign and level given the unsigned loops.** -/
theorem Gap5_of : CriticalFK.P1166.Gap5 := by
  intro hF hd p Q hg hl hcc hp hE
  obtain ⟨-, B, hB, hcov⟩ := hcc
  have hW (j : ℕ) : DiskWindow p (B j) := by
    obtain ⟨K, hK, hb, -⟩ := (hB j).2.2
    exact ⟨(hB j).1, (hB j).2.1, K, hK, hb⟩
  have hlab := sphere_labelled hF hg hl hp hW hcov
  refine ⟨hlab, fun e k => ?_⟩
  have hU : Measurable fun x : PalmSample => (unmarked x.1.2, x.2.loop) := measurable_unsign
  let C := loopWindow p B
  have hCm (m : ℕ) : MeasurableSet (C m) := measurableSet_loopWindow hW m
  let E : Set (ST3.LoopCollection × ST3.Loop) := ⋃ m, Prod.snd ⁻¹' C m
  have hE' : MeasurableSet E := MeasurableSet.iUnion fun m => (hCm m).preimage measurable_snd
  have hcover : ∀ᵐ x ∂wallCampbell Q, (unmarked x.1.2, x.2.loop) ∈ E := by
    filter_upwards [ae_wallCampbell_valid hg.valid, ae_avoids hg] with x hv ha
    choose m hm using fun b : Bool × Bool =>
      hcov (labelled p b.1 b.2 x.2.loop) (labelled_valid hv ha b.1 b.2) ha
    refine mem_iUnion.2 ⟨Finset.univ.sup m + 1, fun e k => ?_⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.le_sup (Finset.mem_univ (e, k)))))) (hm (e, k))
  have c1 : ∀ᵐ y ∂((wallCampbell Q).restrict {x | x.2 ∈ labelSet p e k}).map
      (fun x => (unmarked x.1.2, x.2.loop)), y ∈ E :=
    (ae_map_iff hU.aemeasurable hE').2 (ae_restrict_of_ae hcover)
  have c2 : ∀ᵐ y ∂(1 / 4 : ℝ≥0∞) • loopPalm Q, y ∈ E :=
    Measure.ae_smul_measure ((ae_map_iff hU.aemeasurable hE').2 hcover) _
  have key := Measure.restrict_iUnion_congr.2 fun m =>
    sphere_measure hF hd hg hl hp hE hlab (hCm m) (window_labWindow hW m) e k
  change Measure.restrict _ E = Measure.restrict _ E at key
  rw [Measure.restrict_eq_self_of_ae_mem c1, Measure.restrict_eq_self_of_ae_mem c2] at key
  exact key

#print axioms Gap5_of

end CriticalFK.P1244
