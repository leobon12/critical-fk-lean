import CriticalFK.P1166Interior
import CriticalFK.P170Nest
import IGBlueprint.Lib.N24_3PocketInside

/-! The product over the loops only reads the loops inside a disk which contains
a loop around the support and around the counted loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

theorem disk_connected (R : ℝ) : IsPreconnected (S43.disk R) :=
  (convex_ball (0 : ℂ) R).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- A loop which cuts off part of the test crosses the disk. -/
theorem away_meets {χ : PlaneTest} {R : ℝ} (hχ : ∀ z ∈ tsupport χ, pt z ∈ S43.disk R)
    {L V : ST3.Loop} (hL : L.trace ⊆ S43.disk R) (h : loopCos χ L V ≠ 1) :
    (V.trace ∩ S43.disk R).Nonempty := by
  by_contra hn
  have hd : S43.disk R ⊆ V.traceᶜ := fun z hz hV => hn ⟨z, hV, hz⟩
  apply h
  unfold loopCos awayMass
  split_ifs
  · simp
  have h0 : ∀ z ∈ pt ⁻¹' awayRegion V L, χ z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun hs => ?_
    obtain ⟨x, hx⟩ := P170.trace_nonempty L
    exact hz.2.le_bot ⟨(disk_connected R).subset_connectedComponentIn (hχ z hs) hd (hL hx), hx⟩
  have h1 : ∫ z in pt ⁻¹' awayRegion V L, χ z = 0 := setIntegral_eq_zero_of_forall_eq_zero h0
  rw [h1, mul_zero, Real.cos_zero]

/-- The bounded side of a loop in a disk is in the disk. -/
theorem offRegion_subset_disk {V : ST3.Loop} {R : ℝ} (hR : 0 < R) (hV : V.trace ⊆ S43.disk R) :
    offRegion V pole ⊆ S43.disk R := by
  intro z hz
  by_contra hzR
  have hp : pole ∈ (S43.disk R)ᶜ := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hc : IsPreconnected (S43.disk R)ᶜ :=
    IGBlueprint.Lib.N24_3.preconnected_sphere_compl_ball R hR
  exact hz.2 (hc.subset_connectedComponentIn hp (compl_subset_compl.2 hV) hzR)

/-- A loop off `V₀` which meets the bounded side of `V₀` lies in it. -/
theorem trace_subset_off {V V₀ : ST3.Loop} (hd : Disjoint V.trace V₀.trace)
    (hm : (V.trace ∩ offRegion V₀ pole).Nonempty) : V.trace ⊆ offRegion V₀ pole := by
  obtain ⟨x, hx, hxo⟩ := hm
  have hs : V.trace ⊆ V₀.traceᶜ := fun y hy h => hd.le_bot ⟨hy, h⟩
  have hc := (P170.trace_connected V).subset_connectedComponentIn hx hs
  intro y hy
  refine ⟨hs hy, fun hyp => hxo.2 ?_⟩
  rw [connectedComponentIn_eq hyp, ← connectedComponentIn_eq (hc hy)]
  exact mem_connectedComponentIn (hs hx)

theorem occurrence_factor {χ : PlaneTest} {n m : ℕ}
    (hχ : ∀ z ∈ tsupport χ, pt z ∈ S43.disk ((n : ℝ) + 1)) {L : ST3.Loop}
    (hL : L.trace ⊆ S43.disk ((n : ℝ) + 1)) {Γ : ST3.LoopCollection} (hΓ : Γ.IsSimpleDisjoint)
    {V₀ : ST3.NonconstantLoop} (h0 : Γ.multiplicity V₀ ≠ 0)
    (h1 : V₀.val.trace ⊆ S43.disk ((m : ℝ) + 1))
    (h2 : S43.disk ((n : ℝ) + 1) ⊆ offRegion V₀.val pole)
    {V : ST3.NonconstantLoop} (hV : Γ.multiplicity V ≠ 0) (hc : loopCos χ L V.val ≠ 1) :
    V.val.trace ⊆ S43.disk ((m : ℝ) + 1) := by
  obtain ⟨x, hxV, hxd⟩ := away_meets hχ hL hc
  let i : ST3.Occurrence Γ := ⟨(V, 0), Nat.pos_of_ne_zero hV⟩
  let j : ST3.Occurrence Γ := ⟨(V₀, 0), Nat.pos_of_ne_zero h0⟩
  have hij : i ≠ j := by
    intro h
    have h3 : V = V₀ := congrArg (fun k : ST3.Occurrence Γ => k.val.1) h
    rw [h3] at hxV
    exact (h2 hxd).1 hxV
  have hd : Disjoint V.val.trace V₀.val.trace := hΓ.2 i j hij
  exact (trace_subset_off hd ⟨x, hxV, h2 hxd⟩).trans (offRegion_subset_disk (by positivity) h1)

theorem loopChar_eq_tprod (χ : ℂ → ℝ) (Γ : ST3.LoopCollection) {L : ST3.Loop}
    (hL : 0 < L.diameter) : loopChar χ Γ L =
      ∏' p : ST3.NonconstantLoop × ℕ, if p.2 < Γ.multiplicity p.1 then loopCos χ L p.1.val else 1 := by
  unfold loopChar
  rw [ite_eq_left hL]
  have h := tprod_subtype {p : ST3.NonconstantLoop × ℕ | p.2 < Γ.multiplicity p.1}
    fun p => loopCos χ L p.1.val
  refine h.trans (tprod_congr fun p => ?_)
  by_cases hp : p.2 < Γ.multiplicity p.1
  · rw [mulIndicator_of_mem (s := {p : ST3.NonconstantLoop × ℕ | p.2 < Γ.multiplicity p.1}) hp,
      ite_eq_left hp]
  · rw [mulIndicator_of_notMem
      (s := {p : ST3.NonconstantLoop × ℕ | p.2 < Γ.multiplicity p.1}) hp, ite_eq_right hp]

/-- **Locality of the unsigned observable.** -/
theorem loopLocality : LoopLocality := by
  intro χ n hχ a m Γ Δ hnm hΓ hΔ hag ⟨V₀, h0, h1, h2⟩ W hW
  have hχ' : ∀ z ∈ tsupport χ, pt z ∈ S43.disk ((n : ℝ) + 1) := by
    intro z hz
    have h := hχ hz
    rw [points_fieldBall] at h
    exact mem_image_of_mem _ h
  have h0' : Δ.multiplicity V₀ ≠ 0 := by rwa [← hag V₀ h1]
  dsimp only
  congr 2
  by_cases hL : 0 < W.loop.diameter
  · rw [loopChar_eq_tprod _ _ hL, loopChar_eq_tprod _ _ hL]
    refine tprod_congr fun p => ?_
    by_cases hp : p.1.val.trace ⊆ S43.disk ((m : ℝ) + 1)
    · rw [hag _ hp]
    · have key : ∀ Θ : ST3.LoopCollection, Θ.IsSimpleDisjoint → Θ.multiplicity V₀ ≠ 0 →
          (if p.2 < Θ.multiplicity p.1 then loopCos χ W.loop p.1.val else 1) = 1 := by
        intro Θ hΘ hz
        split_ifs with hlt
        · by_contra hc
          exact hp (occurrence_factor hχ' hW hΘ hz h1 h2 (Nat.pos_iff_ne_zero.1
            ((Nat.zero_le _).trans_lt hlt)) hc)
        · rfl
      rw [key Γ hΓ h0, key Δ hΔ h0']
  · unfold loopChar
    rw [ite_eq_right hL, ite_eq_right hL]

end CriticalFK.P1166
