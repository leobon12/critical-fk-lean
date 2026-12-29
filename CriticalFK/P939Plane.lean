import CriticalFK.P616Defs
import CriticalFK.P613LoopGlue
import CriticalFK.P613LoopPush
import CriticalFK.P613RimTransport
import CriticalFK.P612ShiftLoops

/-! P939, 5: `z ↦ c z` on the sphere, the two sides of a loop under it, loops in large disks. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P939
open S49 P616 P613
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

def turnHomeo (c : ℂ) (hc : c ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ c hc).onePointCongr

theorem turnHomeo_apply {c : ℂ} (hc : c ≠ 0) (z : Sph) : turnHomeo c hc z = turn c z := by
  induction z using OnePoint.rec <;> rfl

theorem turn_pt (c z : ℂ) : turn c (pt z) = pt (c * z) := rfl
theorem turn_pole (c : ℂ) : turn c pole = pole := rfl

theorem turn_inj {c : ℂ} (hc : c ≠ 0) : Function.Injective (turn c) := by
  have := (turnHomeo c hc).injective
  rwa [funext (turnHomeo_apply hc)] at this

theorem flat_turn (c : ℂ) (A : Set Sph) : flat (turn c '' A) = (fun z => c * z) '' flat A :=
  P612.flat_atInfinity_image _ A

theorem turn_image_pt (c : ℂ) (A : Set ℂ) : turn c '' (pt '' A) = pt '' ((fun z => c * z) '' A) := atInfinity_image_pt _ A

theorem outer_turn {c : ℂ} (hc : c ≠ 0) {L M : Loop} (h : M.trace = turn c '' L.trace) : outer M = turn c '' outer L := by
  have hf : turn c = turnHomeo c hc := (funext (turnHomeo_apply hc)).symm
  unfold outer
  rw [h, hf, ← image_compl_eq (turnHomeo c hc).bijective]
  have hp : pole ∈ L.traceᶜ ∨ pole ∉ L.traceᶜ := em _
  have hpp : turnHomeo c hc pole = pole := turnHomeo_apply hc pole
  rcases hp with hp | hp
  · have := (turnHomeo c hc).image_connectedComponentIn hp
    rw [hpp] at this
    exact this.symm
  · rw [connectedComponentIn_eq_empty hp, image_empty, connectedComponentIn_eq_empty]
    rintro ⟨z, hz, he⟩
    exact hp ((turnHomeo c hc).injective (he.trans hpp.symm) ▸ hz)

theorem interior_turn {c : ℂ} (hc : c ≠ 0) {L M : Loop} (h : M.trace = turn c '' L.trace) :
    loopInterior M = turn c '' loopInterior L := by
  have hf : turn c = turnHomeo c hc := (funext (turnHomeo_apply hc)).symm
  show (M.trace ∪ outer M)ᶜ = turn c '' (L.trace ∪ outer L)ᶜ
  rw [outer_turn hc h, h, ← image_union, hf, image_compl_eq (turnHomeo c hc).bijective]

theorem mem_disk {R : ℝ} {z : ℂ} : pt z ∈ S43.disk R ↔ ‖z‖ < R := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]; simpa using hw
  · exact fun h => ⟨z, by simpa using h, rfl⟩

theorem pole_not_disk (R : ℝ) : pole ∉ S43.disk R := by
  rintro ⟨z, -, he⟩; exact OnePoint.coe_ne_infty z he

theorem disk_mono {R S : ℝ} (h : R ≤ S) : S43.disk R ⊆ S43.disk S := image_mono (ball_subset_ball h)

theorem turn_disk {c : ℂ} (hc : c ≠ 0) (R : ℝ) : turn c '' S43.disk R = S43.disk (‖c‖ * R) := by
  have h0 := norm_pos_iff.2 hc
  show turn c '' (pt '' ball (0 : ℂ) R) = pt '' ball (0 : ℂ) (‖c‖ * R)
  rw [turn_image_pt]
  congr 1
  ext z
  simp only [mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [norm_mul]; exact mul_lt_mul_of_pos_left hw h0
  · intro hz
    refine ⟨z / c, ?_, by field_simp⟩
    rw [norm_div, div_lt_iff₀ h0, mul_comm]; exact hz

/-- A loop without ∞ lies in a disk. -/
theorem loop_bounded {L : Loop} (hp : pole ∉ L.trace) : ∃ R > 0, L.trace ⊆ S43.disk R := by
  have hc : IsCompact (flat L.trace) := by
    rw [show flat L.trace = OnePoint.some ⁻¹' L.trace from rfl, OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
    rw [image_preimage_eq_of_subset (fun z hz => by
      induction z using OnePoint.rec with
      | infty => exact absurd hz hp
      | coe z => exact mem_range_self z)]
    exact P170.trace_isCompact L
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : ℂ)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun z hz => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact absurd hz hp
  | coe z => exact mem_disk.2 (lt_of_lt_of_le (by simpa using hR hz) (le_max_left _ _))

theorem compl_disk_connected {R : ℝ} (hR : 0 < R) : IsPreconnected (S43.disk R)ᶜ := by
  have hb : IsPreconnected ({z : ℂ | R ≤ ‖z‖}) := by
    have h1 : {z : ℂ | R ≤ ‖z‖} = closure (closedBall (0 : ℂ) R)ᶜ ∪ sphere 0 R := by
      ext z
      constructor
      · intro hz
        rcases (show R ≤ ‖z‖ from hz).eq_or_lt with e | e
        · exact Or.inr (by simpa using e.symm)
        · exact Or.inl (subset_closure (by simpa using e))
      · rintro (hz | hz)
        · have : closure (closedBall (0 : ℂ) R)ᶜ ⊆ {z | R ≤ ‖z‖} := closure_minimal
            (fun w hw => (le_of_lt (by simpa using hw))) (isClosed_le continuous_const continuous_norm)
          exact this hz
        · exact (show ‖z‖ = R by simpa using hz).ge
    have h2 : {z : ℂ | R ≤ ‖z‖} = (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ici R ×ˢ sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · intro hz
        have z0 : 0 < ‖z‖ := hR.trans_le hz
        refine ⟨(‖z‖, z / ‖z‖), ⟨hz, ?_⟩, ?_⟩
        · simp [z0.ne']
        · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast z0.ne'
          field_simp
      · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw' : ‖w‖ = 1 := by simpa using hw
        have hs' : R ≤ s := hs
        show R ≤ ‖(s : ℂ) * w‖
        rw [norm_mul, hw', mul_one, Complex.norm_real, Real.norm_of_nonneg (hR.le.trans hs')]
        exact hs'
    rw [h2]
    refine IsPreconnected.image ?_ _ (by fun_prop)
    exact isPreconnected_Ici.prod (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1)
  have h3 : (S43.disk R)ᶜ = insert pole (pt '' {z : ℂ | R ≤ ‖z‖}) := by
    ext z
    induction z using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inl rfl, fun _ => pole_not_disk R⟩
    | coe z =>
      rw [mem_compl_iff, show (OnePoint.some z : Sph) = pt z from rfl, mem_disk, not_lt]
      constructor
      · exact fun h => Or.inr ⟨z, h, rfl⟩
      · rintro (h | ⟨w, hw, he⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact OnePoint.coe_injective he ▸ hw
  rw [h3]
  refine (hb.image pt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [mem_closure_iff_nhds]
  intro N hN
  have h4 : ∀ᶠ z : ℂ in Filter.coclosedCompact ℂ, pt z ∈ N := OnePoint.tendsto_coe_infty.eventually hN
  rw [Filter.coclosedCompact_eq_cocompact] at h4
  have h5 : ∀ᶠ z : ℂ in Filter.cocompact ℂ, R ≤ ‖z‖ := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_ge_atTop R)
  obtain ⟨z, hz, hz'⟩ := (h4.and h5).exists
  exact ⟨pt z, hz, z, hz', rfl⟩

/-- The inside of a loop in a disk is in the disk. -/
theorem interior_sub_disk {L : Loop} {R : ℝ} (hR : 0 < R) (h : L.trace ⊆ S43.disk R) : loopInterior L ⊆ S43.disk R := by
  intro z hz
  by_contra hcon
  refine hz (Or.inr ?_)
  exact (compl_disk_connected hR).subset_connectedComponentIn (pole_not_disk R) (compl_subset_compl.2 h) hcon

/-- A matching of loops restricted to a smaller set. -/
theorem matching_sub {Γ Δ : LoopCollection} {U U' V : Set Sph} {F : SphereMap} (h : LoopMatching Γ Δ U U' F)
    (hi : Function.Injective F) (hm : MapsTo F U U') (hV : V ⊆ U) : LoopMatching Γ Δ V (F '' V) F := by
  obtain ⟨e, he⟩ := h
  have hiff (i : InLoops Γ U) : (occurrenceLoop i.1).trace ⊆ V ↔ (occurrenceLoop (e i).1).trace ⊆ F '' V := by
    rw [he i, image_subset_image_iff hi]
  let e₁ : InLoops Γ V ≃ {i : InLoops Γ U // (occurrenceLoop i.1).trace ⊆ V} :=
    ⟨fun i => ⟨⟨i.1, i.2.trans hV⟩, i.2⟩, fun i => ⟨i.1.1, i.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ : {j : InLoops Δ U' // (occurrenceLoop j.1).trace ⊆ F '' V} ≃ InLoops Δ (F '' V) :=
    ⟨fun j => ⟨j.1.1, j.2⟩, fun j => ⟨⟨j.1, j.2.trans (image_subset_iff.2 fun z hz => hm (hV hz))⟩, j.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e₁.trans ((e.subtypeEquiv hiff).trans e₂), fun i => he ⟨i.1, i.2.trans hV⟩⟩

end CriticalFK.P939
