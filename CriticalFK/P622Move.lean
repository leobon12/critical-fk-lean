import CriticalFK.P622Topology
import CriticalFK.P170CutLaw
import CriticalFK.P189Cut
import CriticalFK.P53Selector
import CriticalFK.P65Coordinates
import CriticalFK.P91Circle

/-! P622: transport of a valid cut record, with the new pole off the seam. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P622
open S08 ST3

def moveClosure (M : Sphere ≃ₜ Sphere) (e : SphereClosureMap) : SphereClosureMap :=
  ⟨fun z => M.symm (e z), M.symm.continuous.comp e.continuous⟩

theorem closure_move (M : Sphere ≃ₜ Sphere) (e : SphereClosureMap)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    closureExtension (moveClosure M e) z = M.symm (closureExtension e z) := by
  simp [closureExtension, hz, moveClosure]

theorem diskState_area_support (h : S04.StripField) :
    ∀ᵐ z ∂((S04.diskState 2 h).2.1 : Measure ℂ), z ∈ ball (0 : ℂ) 1 := by
  have hm : Measurable S04.compactify := by unfold S04.compactify S04.cayley; fun_prop
  have hs : ∀ᵐ z ∂S01.criticalChaos h, z ∈ points quantumStrip :=
    ae_iff.2 (P53.criticalChaos_localMeasure h).1
  have ht : ∀ᵐ z ∂(S01.criticalChaos h).map S04.compactify, z ∈ ball (0 : ℂ) 1 := by
    apply (ae_map_iff hm.aemeasurable (isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet).2
    filter_upwards [hs] with z hz
    have hmem := P189.conf_compactify.maps hz
    rw [P189.points_disk] at hmem
    exact hmem
  change ∀ᵐ z ∂(S04.finiteVersion ((S04.stripArea 2 h).map S04.compactify) : Measure ℂ), _
  simp only [S04.stripArea, ↓reduceIte, S04.stripAreaCritical]
  by_cases hf : IsFiniteMeasure ((S01.criticalChaos h).map S04.compactify)
  · rw [show S04.finiteVersion ((S01.criticalChaos h).map S04.compactify) = ⟨_, hf⟩ from dite_eq_left hf]
    exact ht
  · rw [show S04.finiteVersion ((S01.criticalChaos h).map S04.compactify) = 0 from dite_eq_right hf]
    simp

theorem cut_area_support {x : PalmPoint} {s : Bool} {d : S04.DiskState}
    {e : SphereClosureMap} (h : InteriorCut 2 x s d e) :
    ∀ᵐ z ∂(d.2.1 : Measure ℂ), z ∈ ball (0 : ℂ) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hd, _⟩ := h
  have hs := diskState_area_support d.1
  rwa [← hd] at hs

theorem move_cut {x y : ST2.State} {L L' : Loop} {s s' : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (M : Sphere ≃ₜ Sphere)
    (hm : ST2.IsMobius M) (hf : y.1 = ST2.recoordinate 2 x.1 M)
    (ha : (y.2 : Measure Sphere) = (x.2 : Measure Sphere).map M.symm)
    (hs : sideDomain L s = M '' sideDomain L' s')
    (ho : IsOpen (sideDomain L' s')) (hc : InteriorCut 2 (x, L, s) s d e) :
    InteriorCut 2 (y, L', s') s' d (moveClosure M e) := by
  have hsupp := cut_area_support hc
  obtain ⟨N, φ, hN, hd, hi, him, he, hfield, hstate, harea⟩ := hc
  let N' := N.trans M.symm
  have hN' : ST2.IsMobius N' := P46.isMobius_trans M.symm N (P46.isMobius_symm M hm) hN
  have hNN : N'.trans M = N := by ext z; simp [N']
  refine ⟨N', φ, hN', hd, hi, ?_, ?_, ?_, hstate, ?_⟩
  · calc
      (fun z => N' (OnePoint.some (φ z))) '' ball 0 1 =
          M.symm '' ((fun z => N (OnePoint.some (φ z))) '' ball 0 1) :=
        (image_image M.symm (fun z => N (OnePoint.some (φ z))) (ball 0 1)).symm
      _ = M.symm '' sideDomain L s := congrArg (fun A => M.symm '' A) him
      _ = M.symm '' (M '' sideDomain L' s') := congrArg (fun A => M.symm '' A) hs
      _ = sideDomain L' s' := M.toEquiv.symm_image_image _
  · intro z hz
    rw [closure_move M e (ball_subset_closedBall hz), he z hz]
    rfl
  · rw [hf]
    have hcomp := P65.recoordinate_comp 2 x.1 M N' hm hN'
    norm_num [ST2.QGamma] at hcomp ⊢
    rw [hcomp, hNN]
    simpa only [ST2.QGamma, show (2 : ℝ) / 2 + 2 / 2 = 2 by norm_num] using hfield
  · have heq : closureExtension (moveClosure M e) =ᵐ[(d.2.1 : Measure ℂ)]
        M.symm ∘ closureExtension e := by
      filter_upwards [hsupp] with z hz
      exact closure_move M e (ball_subset_closedBall hz)
    rw [Measure.map_congr heq, ← Measure.map_map M.symm.continuous.measurable
      (P170.measurable_closureExtension e), harea, ha,
      Measure.restrict_map M.symm.continuous.measurable ho.measurableSet]
    congr 1
    rw [hs]
    exact congrArg (fun A => (x.2 : Measure Sphere).restrict A)
      (M.toEquiv.image_eq_preimage_symm _)

theorem move_decoration {Γ Γ' Δ : LoopCollection} {U U' : Set Sphere}
    {e : SphereClosureMap} (M : Sphere ≃ₜ Sphere)
    (b : Occurrence Γ' ≃ Occurrence Γ)
    (hb : ∀ i, (occurrenceLoop (b i)).trace = M '' (occurrenceLoop i).trace)
    (hU : U = M '' U')
    (hsupp : ∀ i : Occurrence Δ, (occurrenceLoop i).trace ⊆
      OnePoint.some '' ball (0 : ℂ) 1)
    (hd : InteriorDecoration Γ Δ U e) :
    InteriorDecoration Γ' Δ U' (moveClosure M e) := by
  obtain ⟨a, ha⟩ := hd
  have hsub (i : Occurrence Γ') : (occurrenceLoop i).trace ⊆ U' ↔
      (occurrenceLoop (b i)).trace ⊆ U := by
    rw [hb, hU, image_subset_image_iff M.injective]
  let c := b.subtypeEquiv (p := fun i => (occurrenceLoop i).trace ⊆ U')
    (q := fun i => (occurrenceLoop i).trace ⊆ U) hsub
  refine ⟨a.trans c.symm, ?_⟩
  intro i
  have hb' : (occurrenceLoop (a i).val).trace =
      M '' (occurrenceLoop ((a.trans c.symm) i).val).trace := by
    simpa [c] using hb (b.symm (a i).val)
  apply M.injective.image_injective
  rw [← hb', ha i, image_image]
  apply image_congr
  intro z hz
  obtain ⟨w, hw, he⟩ := hsupp i hz
  have hwz : w = z := OnePoint.coe_injective he
  subst w
  rw [closure_move M e (ball_subset_closedBall hw), M.apply_symm_apply]

theorem move_valid {x y : ST2.State} {Γ Γ' : LoopCollection} {L L' : Loop}
    {side : Bool} {q : QuantumPair} {e : Bool → SphereClosureMap}
    {Δ : Bool → LoopCollection} (M : Sphere ≃ₜ Sphere)
    (h : CutRecord.Valid 2 ((x, Γ, L, side), q, e, Δ))
    (hm : ST2.IsMobius M) (hf : y.1 = ST2.recoordinate 2 x.1 M)
    (ha : (y.2 : Measure Sphere) = (x.2 : Measure Sphere).map M.symm)
    (hl : L.IsSimple) (hl' : L'.IsSimple)
    (hp' : (OnePoint.infty : Sphere) ∉ L'.trace)
    (ht : S49.SeenThrough M Γ Γ' L L') :
    ∃ (side' : Bool) (e' : Bool → SphereClosureMap),
      sideDomain L side = M '' sideDomain L' side' ∧
      CutRecord.Valid 2 ((y, Γ', L', side'), q, e', Δ) := by
  have hp := valid_avoids_pole h
  obtain ⟨side', hs1, hs2⟩ := move_sides M hl' hp hp' ht.2 side
  obtain ⟨⟨hpos, hv, hv1, hphase, hvol, hc1, hc2, hi1, hi2, hlen1, hlen2, hseam⟩,
    hd1, hd2⟩ := h
  have cut1 := move_cut M hm hf ha hs1 (P495.sideDomain_open hl' hp' side') hc1
  have cut2 := move_cut M hm hf ha hs2 (P495.sideDomain_open hl' hp' (!side')) hc2
  obtain ⟨b, hb⟩ := ht.1
  refine ⟨side', fun s => moveClosure M (e s), hs1,
    ⟨hpos, hv, hv1, hphase, ?_, cut1, cut2, M.symm.injective.comp hi1,
      M.symm.injective.comp hi2, hlen1, hlen2, ?_⟩, ?_, ?_⟩
  · exact hvol.trans ((P170.interiorCut_area hc1).trans (P170.interiorCut_area cut1).symm)
  · intro t
    have hmem (ν : Measure ℂ) (u : ℝ) : S04.boundaryLabel ν (-1) u ∈ closedBall (0 : ℂ) 1 := by
      have hm := P91.label_mem ν (by simp [S04.boundaryCircle] : (-1 : ℂ) ∈ S04.boundaryCircle) u
      have hn : ‖S04.boundaryLabel ν (-1) u‖ = 1 := hm
      simpa only [mem_closedBall, dist_zero_right] using hn.le
    rw [closure_move M _ (hmem _ _), closure_move M _ (hmem _ _), hseam t]
  · exact move_decoration M b hb hs1 (decoration_in_disk hc1 hi1 hl hp hd1) hd1
  · exact move_decoration M b hb hs2 (decoration_in_disk hc2 hi2 hl hp hd2) hd2

/-- Under the transport hypotheses, the new pole avoiding the seam is exactly
the condition for existence of the moved valid record. -/
theorem move_valid_iff {x y : ST2.State} {Γ Γ' : LoopCollection} {L L' : Loop}
    {side : Bool} {q : QuantumPair} {e : Bool → SphereClosureMap}
    {Δ : Bool → LoopCollection} (M : Sphere ≃ₜ Sphere)
    (h : CutRecord.Valid 2 ((x, Γ, L, side), q, e, Δ))
    (hm : ST2.IsMobius M) (hf : y.1 = ST2.recoordinate 2 x.1 M)
    (ha : (y.2 : Measure Sphere) = (x.2 : Measure Sphere).map M.symm)
    (hl : L.IsSimple) (hl' : L'.IsSimple)
    (ht : S49.SeenThrough M Γ Γ' L L') :
    (∃ (side' : Bool) (e' : Bool → SphereClosureMap),
      sideDomain L side = M '' sideDomain L' side' ∧
      CutRecord.Valid 2 ((y, Γ', L', side'), q, e', Δ)) ↔
      (OnePoint.infty : Sphere) ∉ L'.trace := by
  constructor
  · rintro ⟨_, _, _, hv⟩
    exact valid_avoids_pole hv
  · intro hp'
    exact move_valid M h hm hf ha hl hl' hp' ht

/-- `S49.E5_move`, with the necessary condition that the new pole avoids the cut. -/
def E5_move_repaired : Prop := ∀ (x : ST2.State) (Γ Γ' : LoopCollection) (L L' : Loop)
  (side : Bool) (q : QuantumPair) (e : Bool → SphereClosureMap)
  (Δ : Bool → LoopCollection) (p : Fin 3 → ST2.Sphere),
  CutRecord.Valid 2 ((x, Γ, L, side), q, e, Δ) → ST2.DistinctMarks p →
  ST2.FieldTransform 2 (ST2.normalizingMap p)
    (ST2.localField 2 (ST2.resampledState x p).1) (ST2.localField 2 x.1) →
  ((ST2.resampledState x p).2 : Measure ST2.Sphere) =
    (x.2 : Measure ST2.Sphere).map (ST2.normalizingMap p).symm →
  L.IsSimple → L'.IsSimple → (OnePoint.infty : Sphere) ∉ L'.trace →
  S49.SeenThrough (ST2.normalizingMap p) Γ Γ' L L' →
  ∃ (side' : Bool) (e' : Bool → SphereClosureMap),
    sideDomain L side = ST2.normalizingMap p '' sideDomain L' side' ∧
    CutRecord.Valid 2 ((ST2.resampledState x p, Γ', L', side'), q, e', Δ)

theorem E5_move_repaired_of : E5_move_repaired := by
  intro x Γ Γ' L L' side q e Δ p h hp _ ha hl hl' hp' ht
  exact move_valid (ST2.normalizingMap p) h (ST2.normalizingMap_spec hp).1 rfl ha hl hl' hp' ht

#print axioms E5_move_repaired_of
#print axioms move_valid_iff
end CriticalFK.P622
