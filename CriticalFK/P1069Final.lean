import CriticalFK.P1069Local
import CriticalFK.P1069Pair
import CriticalFK.P1017Plan
import CriticalFK.P208Contact
import CriticalFK.P209Names
import CriticalFK.P206MarkedProjection

/-! P1069: the walls inside a window are the same for two independent exterior extensions of one local field.
The proof uses the free field given a marked loop, and determination of the walls by the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl restrictDist restrictDist_apply measurable_restrictDist)
open scoped ENNReal
namespace CriticalFK.P1069
open S10 P202 P801

/-- The wall is one of the selected walls of the field. -/
def Occ (p : Bool) (J : AuxiliaryField) (W : Wall) : Prop := ∃ V, Occurs (walls p J) V ∧ SameWall W V

/-- The normalized lift in a smaller window is a function of the local field. -/
theorem anchored_local {U A : Window} (hAU : A ≤ U) {φ : PlaneTest} (hφ : mass φ = 1)
    (hφA : tsupport (φ : ℂ → ℝ) ⊆ points A) {J J' : AuxiliaryField} (h : localField U J = localField U J') :
    restrictDist A (Lib.N21_2.anchorLift commonPeriod_pos hφ J) =
      restrictDist A (Lib.N21_2.anchorLift commonPeriod_pos hφ J') := by
  obtain ⟨T, rfl⟩ := Quot.exists_rep J
  obtain ⟨T', rfl⟩ := Quot.exists_rep J'
  change localField U (reduceField commonPeriod T) = localField U (reduceField commonPeriod T') at h
  rw [P206.localField_reduce, P206.localField_reduce] at h
  obtain ⟨n, hn⟩ := Lib.N21_2.reduce_eq_iff_window.1 h
  have hr := commonPeriod_pos
  have key : ∀ χ : PlaneTest, tsupport (χ : ℂ → ℝ) ⊆ points U →
      T' χ = T χ + n * commonPeriod * mass χ := by
    intro χ hχ
    let χ' : Test U := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩
    have e : testIncl U ⊤ χ' = χ := TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl
    have h1 := congrArg (fun S : Fld U => S χ') hn
    simp only [Lib.N21_2.shift_apply_window, Lib.N25_2.restrictField_eq le_top, restrictDist_apply, e] at h1
    exact h1
  have hfl : ⌊T' φ / commonPeriod⌋ = ⌊T φ / commonPeriod⌋ + n := by
    rw [key φ (hφA.trans hAU), hφ, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
  refine Lib.N25_2.fld_ext fun ψ => ?_
  rw [restrictDist_apply, restrictDist_apply]
  show Lib.N21_2.anchorField commonPeriod φ T _ = Lib.N21_2.anchorField commonPeriod φ T' _
  unfold Lib.N21_2.anchorField
  rw [Lib.N21_2.shift_apply, Lib.N21_2.shift_apply, hfl, key _ (by
    rw [coe_testIncl le_top]; exact ψ.tsupport_subset.trans hAU)]
  push_cast
  ring

/-- One finite window of marked loops inside a compact set. -/
theorem window_transfer (hb : U6_1b) (hh : U6_1h) (p : Bool) (U : Window) {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) (hKU : near K d ≤ U) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) (hEK : ∀ W ∈ E, W.loop.trace ⊆ pt '' K) :
    ∃ M : Set (AuxiliaryField × Wall), MeasurableSet M ∧ (∀ x ∈ M, Occ p x.1 x.2) ∧
      ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E), ∀ᵐ J' ∂exteriorKernel U (localField U x.1.1), (J', x.2) ∈ M := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have := jl_finite hfin
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨φ, hφ, hφA, N, hN, he⟩ := loop_intensity_local hb p hE hfin hK hKne hd hEK
  set ℓ := Lib.N21_2.anchorLift commonPeriod_pos hφ with hℓ
  have hℓm : Measurable ℓ := Lib.N21_2.measurable_anchorLift commonPeriod_pos hφ
  have hres := measurable_restrictDist (D := (⊤ : Window)) (near K d)
  let N' : Kernel AuxiliaryField Wall := N.comap (fun J => restrictDist (near K d) (ℓ J)) (hres.comp hℓm)
  have hf : Measurable fun x : PalmSample => (x.1.1, x.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hq : Measurable fun x : PalmSample => (ℓ x.1.1, x.2) :=
    (hℓm.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hred : Measurable (reduceField (U := ⊤) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have hg : Measurable fun y : PlaneField × Wall => (reduceField commonPeriod y.1, y.2) :=
    (hred.comp measurable_fst).prodMk measurable_snd
  have hrl : ∀ J, reduceField commonPeriod (ℓ J) = J := Lib.N21_2.reduce_anchorLift commonPeriod_pos hφ
  have hmap : ((cam p).restrict (Prod.snd ⁻¹' E)).map (fun x => (x.1.1, x.2)) = auxiliaryLaw ⊗ₘ N' := by
    have h1 := congrArg (Measure.map fun y : PlaneField × Wall => (reduceField commonPeriod y.1, y.2)) he
    rw [Measure.map_map hg hq] at h1
    have e1 : (fun y : PlaneField × Wall => (reduceField commonPeriod y.1, y.2)) ∘
        (fun x : PalmSample => (ℓ x.1.1, x.2)) = fun x => (x.1.1, x.2) := funext fun x =>
      Prod.ext (hrl x.1.1) rfl
    rw [e1] at h1
    rw [h1]
    ext S hS
    rw [Measure.map_apply hg hS, Measure.compProd_apply (hg hS), Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hg hS)) hℓm]
    refine lintegral_congr fun J => ?_
    show N _ {w | (reduceField commonPeriod (ℓ J), w) ∈ S} = N _ {w | (J, w) ∈ S}
    rw [hrl]
  have hocc : ∀ᵐ x ∂auxiliaryLaw ⊗ₘ N', Occ p x.1 x.2 := by
    rw [← hmap]
    refine P202.ae_map_of hf (G := fun x : AuxiliaryField × Wall => Occ p x.1 x.2) (ae_restrict_of_ae ?_)
    refine (P208.ae_wallCampbell_iff _ fun x => Occ p x.1.1 x.2).2 ?_
    filter_upwards [(hh p).1.2.1] with x hx W hW using hx.1 W hW
  obtain ⟨M, hM, hMo, h2⟩ := transfer U N' (fun J J' hJ => by
    exact congrArg N (anchored_local hKU hφ hφA hJ)) hocc
  rw [← hmap] at h2
  exact ⟨M, hM, hMo, ae_of_ae_map hf.aemeasurable h2⟩

theorem trace_nonempty (W : Wall) : W.loop.trace.Nonempty := range_nonempty _

/-- One sided form. -/
theorem contained_of (hb : U6_1b) (hh : U6_1h) (U : Window) (p : Bool) :
    ∀ᵐ x ∂exteriorPairLaw U, ∀ W, Occurs (walls p x.2.1) W → W.loop.trace ⊆ onSphere U → Occ p x.2.2 W := by
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : Nonempty WallSample := ⟨(Quot.mk _ 0, fun _ => none)⟩
  have : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hK : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (exteriorKernel U) := hK.1
  have hs : SigmaFinite ((cam p).map Prod.snd) := (hb p).1.2.2.2.2.2.2.2.2.2
  let O : ℕ → Window := fun m => win (exhaustK U m : Set ℂ)
  let E : ℕ → ℕ → Set Wall := fun m k =>
    {W | W.loop.trace ⊆ onSphere (O m)} ∩ spanningSets ((cam p).map Prod.snd) k
  have hE : ∀ m k, MeasurableSet (E m k) := fun m k =>
    (P209.measurableSet_inside _).inter (measurableSet_spanningSets _ k)
  have h0 : ∀ m k, ∃ M : Set (AuxiliaryField × Wall), MeasurableSet M ∧ (∀ x ∈ M, Occ p x.1 x.2) ∧
      ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E m k), ∀ᵐ J' ∂exteriorKernel U (localField U x.1.1), (J', x.2) ∈ M := by
    intro m k
    have hKc : IsCompact (exhaustK U m : Set ℂ) := (exhaustK U m).isCompact
    have hEK : ∀ W ∈ E m k, W.loop.trace ⊆ pt '' (exhaustK U m : Set ℂ) := fun W hW =>
      hW.1.trans (image_mono interior_subset)
    by_cases hne : (exhaustK U m : Set ℂ).Nonempty
    · obtain ⟨d, hd, hdU⟩ := hKc.exists_thickening_subset_open U.isOpen (exhaustK_subset U m)
      refine window_transfer hb hh p U hKc hne hd hdU (hE m k) ?_ hEK
      refine (measure_mono (preimage_mono inter_subset_right)).trans_lt ?_
      rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ k)]
      exact measure_spanningSets_lt_top _ k
    · refine ⟨∅, MeasurableSet.empty, fun x hx => absurd hx (notMem_empty x),
        (ae_restrict_iff' (measurable_snd (hE m k))).2 (ae_of_all _ fun x hx => ?_)⟩
      obtain ⟨y, hy⟩ := trace_nonempty x.2
      obtain ⟨z, hz, -⟩ := hEK x.2 hx hy
      exact absurd ⟨z, hz⟩ hne
  choose M' hM' hMo' hae using h0
  let M : Set (AuxiliaryField × Wall) := ⋃ m, ⋃ k, M' m k
  have hM : MeasurableSet M := MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => hM' m k
  have hMo : ∀ x ∈ M, Occ p x.1 x.2 := fun x hx => by
    obtain ⟨m, hx⟩ := mem_iUnion.1 hx
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    exact hMo' m k x hx
  have h1 : ∀ᵐ x ∂cam p, ∀ m k, x.2 ∈ E m k →
      ∀ᵐ J' ∂exteriorKernel U (localField U x.1.1), (J', x.2) ∈ M := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun k => ?_
    refine (ae_restrict_iff' (measurable_snd (hE m k))).1 ?_
    filter_upwards [hae m k] with x hx
    filter_upwards [hx] with J' hJ' using mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, hJ'⟩⟩
  have h2 : ∀ᵐ x ∂cam p, x.2.loop.trace ⊆ onSphere U →
      ∀ᵐ J' ∂exteriorKernel U (localField U x.1.1), (J', x.2) ∈ M := by
    filter_upwards [h1] with x hx hU
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets ((cam p).map Prod.snd)).symm ▸ mem_univ x.2 :
      x.2 ∈ ⋃ k, spanningSets ((cam p).map Prod.snd) k)
    obtain ⟨w, hw, hwU, hwt⟩ : ∃ w : Set ℂ, IsCompact w ∧ w ⊆ points U ∧ x.2.loop.trace = pt '' w := by
      have e : x.2.loop.trace = pt '' (pt ⁻¹' x.2.loop.trace) := by
        refine (image_preimage_eq_of_subset fun y hy => ?_).symm
        obtain ⟨z, -, hz⟩ := hU hy
        exact ⟨z, hz⟩
      refine ⟨pt ⁻¹' x.2.loop.trace, ?_, fun z hz => ?_, e⟩
      · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 ?_
        show IsCompact (pt '' (pt ⁻¹' x.2.loop.trace))
        rw [← e]
        exact (P209.isClosed_trace x.2.loop).isCompact
      · obtain ⟨u, hu, he⟩ := hU hz
        exact OnePoint.coe_injective he ▸ hu
    obtain ⟨L, hL, hwL, hLU⟩ := exists_compact_between hw U.isOpen hwU
    obtain ⟨m, hm⟩ := exists_exhaustK_superset U hL hLU
    exact hx m k ⟨hwt.subset.trans (image_mono (hwL.trans (interior_mono hm))), hk⟩
  have h3 := (P208.ae_wallCampbell_iff _ fun x => x.2.loop.trace ⊆ onSphere U →
      ∀ᵐ J' ∂exteriorKernel U (localField U x.1.1), (J', x.2) ∈ M).1 h2
  let KQ : Kernel WallSample AuxiliaryField := (exteriorKernel U).comap (fun y => localField U y.1)
    ((P203.measurable_localField U).comp measurable_fst)
  have hset : MeasurableSet {y : WallSample × AuxiliaryField | ∀ n, (y.1.2 n).isSome →
      (selectedWall y.1.2 n).loop.trace ⊆ onSphere U → (y.2, selectedWall y.1.2 n) ∈ M} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    have hw : Measurable fun y : WallSample × AuxiliaryField => selectedWall y.1.2 n :=
      (P208.measurable_selectedWall n).comp (measurable_snd.comp measurable_fst)
    have a1 : MeasurableSet {y : WallSample × AuxiliaryField | (y.1.2 n).isSome} :=
      measurable_fst (P208.measurable_wallSelected n)
    have a2 : MeasurableSet {y : WallSample × AuxiliaryField | (selectedWall y.1.2 n).loop.trace ⊆ onSphere U} :=
      hw (P209.measurableSet_inside U)
    have a3 : MeasurableSet {y : WallSample × AuxiliaryField | (y.2, selectedWall y.1.2 n) ∈ M} :=
      (measurable_snd.prodMk hw) hM
    convert (a1.compl.union (a2.compl.union a3)) using 1
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  have h4 : ∀ᵐ y ∂preliminaryLaw p ⊗ₘ KQ, ∀ n, (y.1.2 n).isSome →
      (selectedWall y.1.2 n).loop.trace ⊆ onSphere U → (y.2, selectedWall y.1.2 n) ∈ M := by
    refine (Measure.ae_compProd_iff hset).2 ?_
    filter_upwards [h3] with x hx
    refine ae_all_iff.2 fun n => ?_
    rcases hn : x.2 n with _ | V
    · exact ae_of_all _ fun J' hV => absurd hV (by simp)
    · have hsel : selectedWall x.2 n = V := by rw [selectedWall, hn]; rfl
      rw [hsel]
      by_cases hV : V.loop.trace ⊆ onSphere U
      · exact (hx V ⟨n, hn⟩ hV).mono fun J' hJ' _ _ => hJ'
      · exact ae_of_all _ fun J' _ h => absurd h hV
  refine ae_pair_of U (R := fun J J' => ∀ W, Occurs (walls p J) W → W.loop.trace ⊆ onSphere U → Occ p J' W) ?_
  refine ae_record U (Q := preliminaryLaw p) (R := fun J J' => ∀ W, Occurs (walls p J) W →
    W.loop.trace ⊆ onSphere U → Occ p J' W) (hb p).1.2.1 ?_
  filter_upwards [h4, P206.ae_base_compProd KQ (hh p).1.2.1] with y hy hsys W hW hWU
  obtain ⟨V, ⟨n, hn⟩, hs⟩ := hsys.2 W hW
  have hsel : selectedWall y.1.2 n = V := by rw [selectedWall, hn]; rfl
  obtain ⟨X, hX, hVX⟩ := hMo _ (hy n (by rw [hn]; rfl) (by rw [hsel, hs.1]; exact hWU))
  rw [hsel] at hVX
  exact ⟨X, hX, P208.sameWall_trans (P208.sameWall_symm hs) hVX⟩

/-- **The walls inside a window do not depend on the exterior.** -/
theorem Gap1_of : CriticalFK.P1017.Gap1 := by
  intro _ hb hh _ _ _ _ _ U p
  have h1 := contained_of hb hh U p
  have h2 := ae_pair_swap U (R := fun J J' => ∀ W, Occurs (walls p J) W → W.loop.trace ⊆ onSphere U → Occ p J' W) h1
  filter_upwards [h1, h2] with x h3 h4
  refine ⟨h3, fun V hV hVU => ?_⟩
  obtain ⟨W, hW, hs⟩ := h4 V hV hVU
  exact ⟨W, hW, hs.1.symm, hs.2.1.symm, hs.2.2.symm⟩

#print axioms Gap1_of
end CriticalFK.P1069
