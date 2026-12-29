import CriticalFK.P612DiskHol
import CriticalFK.P613Collar

/-! P612: outer-circle and loop-root normalizations of the disk comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem circle_outside {L : Loop} (hL : L.IsSimple)
    (hs : L.trace ⊆ pt '' points pWin) : sphere (0 : ℂ) 1 ⊆ diskOutside L := by
  have hp := P613.disk_trace_pole hs
  have hK : IsCompact (flat L.trace) := (P611.pole_compact hL).1 hp
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (P611.flat_nonempty hL) continuous_norm.continuousOn
  obtain ⟨w, hw, he⟩ := hs hz
  have he' : w = z := OnePoint.coe_injective he
  rw [he', P615.points_ringWin] at hw
  intro u hu
  refine ⟨sphere_subset_closedBall hu, ?_⟩
  rw [P615.flat_outer hL hp]
  apply Lib.N30_1EarlyLoopReduction.mem_jordanOut_of_far
  · intro v hv
    rw [mem_closedBall_zero_iff]
    exact hmax hv
  · simpa only [sub_zero, show ‖u‖ = 1 from by simpa using hu] using hw.2
  · exact norm_ne_zero_iff.1 ((show ‖u‖ = 1 from by simpa using hu).trans_ne one_ne_zero)

theorem outside_sub_diskOutside (L : Loop) : outside pWin L ⊆ diskOutside L := by
  intro z hz
  exact ⟨by simpa using (((P615.points_ringWin 0) ▸ hz.1).2.le), hz.2⟩

theorem comparison_circle {L L' : Loop} {F : SphereMap}
    (hL : L.IsSimple) (hs : L.trace ⊆ pt '' points pWin)
    (hb : BijOn F (pt '' diskOutside L) (pt '' diskOutside L'))
    (hi : ∀ z ∈ pt '' diskOutside L, F z ∈ disc ↔ z ∈ disc) :
    MapsTo (localCoord F) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  have hzD := circle_outside hL hs hz
  have hfp := plane_bij_of_sphere hb
  have hle : ‖localCoord F z‖ ≤ 1 := by simpa using (hfp.1.mapsTo hzD).1
  have hge : ¬ ‖localCoord F z‖ < 1 := by
    intro hh
    have hmem : F (pt z) ∈ disc := by
      rw [← hfp.2 z hzD]
      exact ⟨localCoord F z, by simpa [IGBlueprint.D] using hh, rfl⟩
    obtain ⟨u, hu, heu⟩ := (hi (pt z) (mem_image_of_mem pt hzD)).1 hmem
    have heuz := OnePoint.coe_injective heu
    have hh' : ‖z‖ < 1 := by simpa [IGBlueprint.D, heuz] using hu
    exact hh'.ne (by simpa using hz)
  simpa using le_antisymm hle (le_of_not_gt hge)

theorem diskCompare_one {w w' : ℂ} {K K' : Set ℂ} {h k : HField} {φ : ℂ → ℂ}
    (M : S41.OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    (hs : K ⊆ H) (hw : w ∈ H) (hw' : w' ∈ H) :
    localCoord (diskCompare w w' hw hw' φ) 1 = 1 := by
  have hφ : φ 0 = 0 := P439.map_zero' M (fine_of_fineLengths Hh) (fine_of_fineLengths Hk)
    (fun hz => by have := hs hz; change 0 < (0 : ℂ).im at this; simpa using this)
  have he : diskCompare w w' hw hw' φ (pt 1) = pt 1 := by
    dsimp [diskCompare]
    rw [rootChart_one hw]
    change diskChart w' hw' (pt (φ 0)) = pt 1
    rw [hφ, ← rootChart_one hw']
    exact (diskChart w' hw').apply_symm_apply (pt 1)
  exact congrArg value he

theorem diskCompare_root {w w' ξ ξ' p p' : ℂ} {K K' : Set ℂ} {L : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K) (hw' : w' ∈ H)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K)
    (hp : ‖p‖ < 1) (hp' : ‖p'‖ < 1) (he : rootH w p = ξ) (he' : rootH w' p' = ξ')
    (ht : Tendsto φ (𝓝[S41.closedH \ K] ξ) (𝓝 ξ')) :
    Tendsto (localCoord (diskCompare w w' (hs (interior_subset hw)) hw' φ))
      (𝓝[outside pWin L] p) (𝓝 p') := by
  have hm : MapsTo (rootH w) (outside pWin L) (H \ K) :=
    fun _ hz => rootH_outside_mem hc hs hw hL hsub h0 hfr hz
  have hroot : Tendsto (rootH w) (𝓝[outside pWin L] p) (𝓝[S41.closedH \ K] ξ) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · rw [← he]
      exact (P603.rootH_deriv (P603.den_ne (hs (interior_subset hw)) hp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using P439.sub_closed K (hm hz)
  have hξ' : ξ' ∈ H := he' ▸ rootH_mem hw' hp'
  have hmob := (Lib.N34_5FinDsk.hasDeriv_mob hw' hξ'.le).continuousAt.const_mul (rootPhase w')
  have hlim := hmob.tendsto.comp (ht.comp hroot)
  have hval : rootPhase w' * Lib.N34_5FinDsk.mob w' ξ' = p' := by
    have hx := diskChart_rootH hw' hp'
    rw [he', diskChart, Lib.N34_5Fin.rmob_pt hw' (rootPhase_ne hw') hξ'.le] at hx
    exact OnePoint.coe_injective hx
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (diskCompare_formula M hc hs hw hw' hL hsub h0 hfr hz).symm

end CriticalFK.P612
