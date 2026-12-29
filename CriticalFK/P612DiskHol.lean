import CriticalFK.P612DiskMatch

/-! P612: the disk comparison is holomorphic and maps the two open outsides onto one another. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem outside_sphere {L : Loop} (hL : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) :
    pt '' outside pWin L = disc ∩ outer L := by
  have hp : pole ∉ L.trace := by
    rintro hh
    obtain ⟨z, _, he⟩ := hsub hh
    exact OnePoint.coe_ne_infty z he
  have hz0 : pt 0 ∉ outer L := fun hh => (twoSides_loop hL hp).disj.le_bot ⟨h0, hh⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, by simpa [IGBlueprint.D] using ((P615.points_ringWin 0) ▸ hu.1).2, rfl⟩, hu.2⟩
  · rintro ⟨⟨u, hu, rfl⟩, ho⟩
    refine ⟨u, ⟨?_, ho⟩, rfl⟩
    rw [P615.points_ringWin]
    exact ⟨norm_pos_iff.2 (fun he => hz0 (he ▸ ho)), by simpa [IGBlueprint.D] using hu⟩

theorem diskChart_mem_disc {w : ℂ} (hw : w ∈ H) (z : Sph) :
    diskChart w hw z ∈ disc ↔ z ∈ half := by
  rw [← diskChart_half hw]
  exact (diskChart w hw).injective.mem_set_image

theorem cap_half_iff {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : S41.OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    {z : Sph} (hz : z ∈ closure half \ pt '' K) :
    atInfinity φ z ∈ half ↔ z ∈ half := by
  induction z using OnePoint.rec with
  | infty =>
      have hn : pole ∉ half := by rintro ⟨z, _, he⟩; exact OnePoint.coe_ne_infty z he
      exact iff_of_false hn hn
  | coe z =>
      have hz' : z ∈ S41.closedH \ K := by
        constructor
        · exact Lib.N1_1.mem_closure_half hz.1
        · intro h; exact hz.2 (mem_image_of_mem pt h)
      change pt (φ z) ∈ half ↔ pt z ∈ half
      have hpt (v : ℂ) : pt v ∈ half ↔ v ∈ H := by
        constructor
        · rintro ⟨u, hu, heu⟩
          exact (OnePoint.coe_injective heu) ▸ hu
        · exact fun hv => ⟨v, hv, rfl⟩
      rw [hpt, hpt]
      constructor
      · intro hh
        have hb := (P439.symm M (fine_of_fineLengths Hh) (fine_of_fineLengths Hk)).conf.2
          ⟨hh, (M.bij.mapsTo hz').2⟩
        rwa [P439.back_left M hz'] at hb
      · exact fun hh => M.conf.2 ⟨hh, hz'.2⟩

theorem diskCompare_disc_iff {w w' : ℂ} {K K' : Set ℂ} {L : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K) (hw' : w' ∈ H)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) {z : Sph} (hz : z ∈ pt '' diskOutside L) :
    diskCompare w w' (hs (interior_subset hw)) hw' φ z ∈ disc ↔ z ∈ disc := by
  have hz' : rootChart w (hs (interior_subset hw)) z ∈ closure half \ pt '' K := by
    rwa [← rootChart_outside hc hs hw hL hsub h0 hfr] at hz
  dsimp [diskCompare]
  rw [diskChart_mem_disc, cap_half_iff M Hh Hk hz', rootChart_mem_half]

theorem restrict_disk_bij {L L' : Loop} {F : SphereMap}
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hL' : L'.IsSimple) (hsub' : L'.trace ⊆ pt '' points pWin) (h0' : S08.surroundsZero L')
    (hb : BijOn F (pt '' diskOutside L) (pt '' diskOutside L'))
    (hi : ∀ z ∈ pt '' diskOutside L, F z ∈ disc ↔ z ∈ disc) :
    BijOn F (pt '' outside pWin L) (pt '' outside pWin L') := by
  rw [outside_sphere hL hsub h0, outside_sphere hL' hsub' h0']
  simp only [diskOutside_sphere] at hb hi
  refine ⟨fun z hz => ⟨(hi z ⟨subset_closure hz.1, hz.2⟩).2 hz.1,
    (hb.mapsTo ⟨subset_closure hz.1, hz.2⟩).2⟩,
    hb.injOn.mono (show disc ∩ outer L ⊆ closure disc ∩ outer L from
      fun z hz => ⟨subset_closure hz.1, hz.2⟩), ?_⟩
  intro z hz
  obtain ⟨v, hv, he⟩ := hb.surjOn ⟨subset_closure hz.1, hz.2⟩
  exact ⟨v, ⟨(hi v hv).1 (he.symm ▸ hz.1), hv.2⟩, he⟩

theorem rootH_outside_mem {w : ℂ} {K : Set ℂ} {L : Loop}
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) {z : ℂ} (hz : z ∈ outside pWin L) :
    rootH w z ∈ H \ K := by
  have hn : ‖z‖ < 1 := ((P615.points_ringWin 0) ▸ hz.1).2
  refine ⟨rootH_mem (hs (interior_subset hw)) hn, ?_⟩
  intro hk
  have hh : pt z ∈ (rootChart w (hs (interior_subset hw))) ⁻¹' (pt '' K) := by
    change rootChart w _ (pt z) ∈ pt '' K
    rw [rootChart_pt _ hn]
    exact mem_image_of_mem pt hk
  rw [rootChart_hole hc hs hw hL hsub h0 hfr] at hh
  exact hh hz.2

theorem diskCompare_formula {w w' : ℂ} {K K' : Set ℂ} {L : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K) (hw' : w' ∈ H)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) {z : ℂ} (hz : z ∈ outside pWin L) :
    localCoord (diskCompare w w' (hs (interior_subset hw)) hw' φ) z =
      rootPhase w' * Lib.N34_5FinDsk.mob w' (φ (rootH w z)) := by
  have hn : ‖z‖ < 1 := ((P615.points_ringWin 0) ▸ hz.1).2
  have hh := M.conf.2 (rootH_outside_mem hc hs hw hL hsub h0 hfr hz)
  unfold localCoord diskCompare
  simp only [Function.comp_apply, rootChart_pt _ hn]
  change value (diskChart w' hw' (pt (φ (rootH w z)))) = _
  rw [diskChart, Lib.N34_5Fin.rmob_pt hw' (rootPhase_ne hw') hh.le]
  rfl

theorem diskCompare_hol {w w' : ℂ} {K K' : Set ℂ} {L : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K) (hw' : w' ∈ H)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) :
    DifferentiableOn ℂ (localCoord (diskCompare w w' (hs (interior_subset hw)) hw' φ))
      (outside pWin L) := by
  have hm : MapsTo (rootH w) (outside pWin L) (H \ K) :=
    fun _ hz => rootH_outside_mem hc hs hw hL hsub h0 hfr hz
  have hd := M.conf.1.comp ((P603.conf_rootH (hs (interior_subset hw))).1.mono inter_subset_left) hm
  have hd' : DifferentiableOn ℂ (Lib.N34_5FinDsk.mob w') H :=
    fun z hz => (Lib.N34_5FinDsk.hasDeriv_mob hw' hz.le).differentiableAt.differentiableWithinAt
  apply ((hd'.comp hd (M.conf.2.comp hm)).const_mul (rootPhase w')).congr
  exact fun z hz => diskCompare_formula M hc hs hw hw' hL hsub h0 hfr hz

end CriticalFK.P612
