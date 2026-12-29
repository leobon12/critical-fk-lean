import CriticalFK.P1195Defs
import CriticalFK.P1085Extension

/-! P1195: `Flat` is carried by conformal maps, and gives the outer trace of a field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1195
open S10 P205
open P465 (ivf conf_ivf ivf_mem f_ivf ivf_f)

/-- Thin collars are close to the boundary. -/
theorem rim_nhds {q : ℂ → ℂ} {W O : Set ℂ} {ρ : ℝ} (hq : Collar q W ρ) (hO : IsOpen O)
    (hW : frontier (closure W) ⊆ O) :
    ∃ r, ρ ≤ r ∧ r < 1 ∧ ∀ z : ℂ, r < ‖z‖ → ‖z‖ ≤ 1 → q z ∈ O := by
  have hlt := hq.lt
  let K : Set ℂ := closedBall 0 1 ∩ {z | (ρ + 1) / 2 ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKs : K ⊆ {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} := fun z hz =>
    ⟨by have : (ρ + 1) / 2 ≤ ‖z‖ := hz.2; linarith, mem_closedBall_zero_iff.1 hz.1⟩
  have hc : ContinuousOn q K := hq.cont.mono hKs
  have hB : IsCompact (K ∩ q ⁻¹' Oᶜ) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed hO.isClosed_compl)
      inter_subset_left
  rcases (K ∩ q ⁻¹' Oᶜ).eq_empty_or_nonempty with he | hne
  · refine ⟨(ρ + 1) / 2, by linarith, by linarith, fun z h1 h2 => ?_⟩
    by_contra hn
    have : z ∈ K ∩ q ⁻¹' Oᶜ := ⟨⟨mem_closedBall_zero_iff.2 h2, h1.le⟩, hn⟩
    rw [he] at this
    exact this
  · obtain ⟨z₀, hz₀, hmax⟩ := hB.exists_isMaxOn hne continuous_norm.continuousOn
    have h0 := hKs hz₀.1
    have hz1 : ‖z₀‖ < 1 := lt_of_le_of_ne h0.2 fun h => hz₀.2
      (hW (hq.rim ▸ ⟨z₀, mem_sphere_zero_iff_norm.2 h, rfl⟩))
    refine ⟨‖z₀‖, h0.1.le, hz1, fun z h1 h2 => ?_⟩
    by_contra hn
    have h3 : (ρ + 1) / 2 ≤ ‖z₀‖ := hz₀.1.2
    have h4 : z ∈ K ∩ q ⁻¹' Oᶜ := ⟨⟨mem_closedBall_zero_iff.2 h2, h3.trans h1.le⟩, hn⟩
    exact absurd (hmax h4) (not_le.2 h1)

/-- The integrals of `Flat` only read the collar. -/
theorem sleeve_congr {g g' : ℂ → ℝ} {q q' : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (h : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → g (q z) = g' (q' z)) (θ : ℝ) (ψ : ℝ → ℝ) :
    ∀ᶠ n in atTop, ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * g (q (cis θ * spot n p)) =
      ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * g' (q' (cis θ * spot n p)) := by
  filter_upwards [width_eventually hr] with n hn
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p.1 ∈ Ioo (0:ℝ) 1
  · have h1 := spot_mem n hn hp
    show _ * g _ = _ * g' _
    rw [h _ (by rw [norm_cis_mul]; exact h1.1) (by rw [norm_cis_mul]; exact h1.2)]
  · simp [prof_zero hp]

/-- Only values of `g` close to `W` are read. -/
theorem Flat.congr {g g' : ℂ → ℝ} {W O : Set ℂ} {b : ℝ} (hO : IsOpen O)
    (hW : closure W ⊆ O) (hg : ∀ z ∈ O, g' z = g z) (h : Flat g W b) : Flat g' W b := by
  intro q ρ hq θ ψ hψ
  obtain ⟨r, -, hr1, hr2⟩ := rim_nhds hq hO
    ((frontier_subset_closure.trans isClosed_closure.closure_eq.subset).trans hW)
  exact (h q ρ hq θ ψ hψ).congr' (sleeve_congr hr1
    (fun z h1 h2 => (hg _ (hr2 z h1 h2.le)).symm) θ ψ)

section push
variable {V : Window} {χ : ℂ → ℂ} (hχ : IsConformalBijection χ (points dWin) (points V))
  {W : Set ℂ} (hW : closure W ⊆ points dWin)
include hχ hW

omit hχ in
theorem compact_in : IsCompact (closure W) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure (P465.dom_disk.2.subset hW)

theorem push_closure : closure (χ '' W) = χ '' closure W := by
  have hc : ContinuousOn χ (closure W) := hχ.1.continuousOn.mono hW
  exact Subset.antisymm (closure_minimal (image_mono subset_closure)
    ((compact_in hW).image_of_continuousOn hc).isClosed) hc.image_closure

theorem push_frontier : frontier (closure (χ '' W)) = χ '' frontier (closure W) := by
  have hV : χ '' closure W ⊆ points V := (hχ.2.mapsTo.mono_left hW).image_subset
  have hint : interior (χ '' closure W) = χ '' interior (closure W) := by
    refine Subset.antisymm (fun x hx => ?_) (interior_maximal
      (image_mono interior_subset) ?_)
    · obtain ⟨z, hz, rfl⟩ := interior_subset hx
      have hO : IsOpen (points dWin ∩ χ ⁻¹' interior (χ '' closure W)) :=
        hχ.1.continuousOn.isOpen_inter_preimage dWin.isOpen isOpen_interior
      refine ⟨z, mem_interior.2 ⟨_, fun w hw => ?_, hO, hW hz, hx⟩, rfl⟩
      obtain ⟨w', hw', he⟩ := interior_subset hw.2
      rwa [← hχ.2.injOn (hW hw') hw.1 he]
    · have he : χ '' interior (closure W) = points V ∩ ivf χ ⁻¹' interior (closure W) := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          have h1 := hW (interior_subset hz)
          exact ⟨hχ.2.mapsTo h1, by rw [mem_preimage, ivf_f hχ h1]; exact hz⟩
        · exact fun hx => ⟨_, hx.2, f_ivf hχ hx.1⟩
      rw [he]
      exact (conf_ivf hχ).1.continuousOn.isOpen_inter_preimage V.isOpen isOpen_interior
  have hcl : IsClosed (χ '' closure W) := by
    rw [← push_closure hχ hW]; exact isClosed_closure
  rw [push_closure hχ hW, hcl.frontier_eq, hint, isClosed_closure.frontier_eq,
    (hχ.2.injOn.mono hW).image_sdiff_subset interior_subset]

/-- **`Flat` is carried by conformal maps.** -/
theorem Flat.push {g g' : ℂ → ℝ} {b : ℝ} (hg : ∀ z ∈ points dWin, g' (χ z) = g z)
    (h : Flat g W b) : Flat g' (χ '' W) b := by
  intro q ρ hq θ ψ hψ
  have hfr := push_frontier hχ hW
  have hfW : frontier (closure W) ⊆ points dWin :=
    (frontier_subset_closure.trans isClosed_closure.closure_eq.subset).trans hW
  obtain ⟨r, hr0, hr1, hr2⟩ := rim_nhds hq V.isOpen (by
    rw [hfr]; exact (hχ.2.mapsTo.mono_left hfW).image_subset)
  have hc := conf_ivf hχ
  have hs1 : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ {z | ρ < ‖z‖ ∧ ‖z‖ < 1} :=
    fun z hz => ⟨hr0.trans_lt hz.1, hz.2⟩
  have hs2 : {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} :=
    fun z hz => ⟨hr0.trans_lt hz.1, hz.2⟩
  have hq' : Collar (ivf χ ∘ q) W r := by
    refine ⟨hq.pos.trans hr0, hr1, ?_, ?_, ?_, ?_, ?_⟩
    · exact hc.1.comp (hq.diff.mono hs1)
        fun z hz => hr2 z hz.1 hz.2.le
    · exact hc.1.continuousOn.comp (hq.cont.mono hs2)
        fun z hz => hr2 z hz.1 hz.2
    · exact hc.2.injOn.comp (hq.inj.mono hs2)
        fun z hz => hr2 z hz.1 hz.2
    · rw [image_comp, hq.rim, hfr, ← image_comp]
      exact (image_congr fun z hz => ivf_f hχ (hfW hz)).trans (image_id _)
    · intro z h1 h2 h3
      refine hq.off z (hr0.trans_lt h1) h2 ?_
      rw [push_closure hχ hW]
      exact ⟨_, h3, f_ivf hχ (hr2 z h1 h2.le)⟩
  refine (h _ r hq' θ ψ hψ).congr' (sleeve_congr hr1 (fun z h1 h2 => ?_) θ ψ)
  have h3 := hr2 z h1 h2.le
  show g (ivf χ (q z)) = g' (q z)
  rw [← hg _ (ivf_mem hχ h3), f_ivf hχ h3]

end push

/-! ## From the mean to the field -/

theorem closure_sphere {W : Window} (hb : Bornology.IsBounded (points W)) :
    closure (onSphere W) = pt '' closure (points W) := by
  have hK : IsCompact (closure (points W)) := hb.isCompact_closure
  exact Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hK.image OnePoint.continuous_coe).isClosed)
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem frontier_outer {W : Window} (hb : Bornology.IsBounded (points W)) :
    frontier (outer W) = pt '' frontier (closure (points W)) := by
  have he : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have hint : interior (pt '' closure (points W)) = pt '' interior (closure (points W)) := by
    refine Subset.antisymm (fun x hx => ?_)
      (interior_maximal (image_mono interior_subset) (he.isOpenMap _ isOpen_interior))
    obtain ⟨z, hz, rfl⟩ := interior_subset hx
    refine ⟨z, mem_interior.2 ⟨pt ⁻¹' interior (pt '' closure (points W)), fun w hw => ?_,
      isOpen_interior.preimage he.continuous, hx⟩, rfl⟩
    obtain ⟨w', hw', h⟩ := interior_subset hw
    rwa [← he.injective h]
  unfold outer
  rw [frontier_compl, isClosed_closure.frontier_eq, closure_sphere hb, hint,
    isClosed_closure.frontier_eq, image_sdiff he.injective]

theorem closure_disc : closure disc = pt '' closedBall 0 1 := by
  have h : IsCompact (pt '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall 0 1).image OnePoint.continuous_coe
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) h.isClosed) ?_
  rw [← Lib.N74_1Full.closure_D]
  exact image_closure_subset_closure_image OnePoint.continuous_coe

theorem circle_image {f : SphereMap} {V : Region} (hf : Extended f disc V) :
    (fun z => f (pt z)) '' sphere 0 1 = frontier V := by
  have h1 : f '' closure disc = closure V := by
    refine Subset.antisymm (hf.2.image_closure.trans (closure_mono (image_disc hf).subset)) ?_
    refine closure_minimal ?_ ?_
    · rw [← image_disc hf]; exact image_mono subset_closure
    · exact (isClosed_closure.isCompact.image_of_continuousOn hf.2).isClosed
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    refine ⟨h1 ▸ ⟨_, ?_, rfl⟩, fun h => disc_out hf hz1 (interior_subset h)⟩
    rw [closure_disc]
    exact ⟨z, sphere_subset_closedBall hz, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := h1.symm ▸ hx.1
    rw [closure_disc] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun h => hx.2 ?_)), rfl⟩
    rw [hf.1.2.1.1.interior_eq, ← image_disc hf]
    exact ⟨_, ⟨z, mem_ball_zero_iff.2 h, rfl⟩, rfl⟩

/-- Every chart of the outer side gives a collar. -/
theorem collar_of_chart {W : Window} (hb : Bornology.IsBounded (points W)) {f : SphereMap}
    (hf : Extended f disc (outer W)) (hi : InjOn f (closure disc)) :
    ∃ ρ, Collar (localCoord f) (points W) ρ := by
  obtain ⟨ρ, h0, h1, hfin⟩ := exists_collar hf
  have hrim := circle_image hf
  rw [frontier_outer hb] at hrim
  have hne : ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ ≤ 1 → f (pt z) ≠ pole := by
    intro z h2 h3
    rcases h3.lt_or_eq with h | h
    · exact hfin z h2 h
    · have : f (pt z) ∈ pt '' frontier (closure (points W)) :=
        hrim ▸ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
      obtain ⟨w, -, hw⟩ := this
      rw [← hw]
      exact OnePoint.coe_ne_infty w
  have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure disc := fun z hz => by
    rw [closure_disc]; exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  refine ⟨ρ, h0, h1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (local_diff hf).mono fun z hz => ⟨hz.2, hfin z hz.1 hz.2⟩
  · intro z hz
    have h2 : ContinuousWithinAt (fun w => f (pt w)) {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} z :=
      (chart_cont hf z (mem_closedBall_zero_iff.2 hz.2)).mono fun w hw =>
        mem_closedBall_zero_iff.2 hw.2
    have h3 := pt_local (hne z hz.1 hz.2)
    have h4 : ContinuousAt value (f (pt z)) := by
      rw [← h3]
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := value)).1 continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => f (pt w)) h4 h2
  · intro z hz w hw h
    have h2 : f (pt z) = f (pt w) := by
      rw [← pt_local (hne z hz.1 hz.2), ← pt_local (hne w hw.1 hw.2), h]
    exact OnePoint.coe_injective (hi (hcl z hz.2) (hcl w hw.2) h2)
  · refine (OnePoint.coe_injective.image_injective :
      Function.Injective (image (pt : ℂ → Sph))) ?_
    show pt '' _ = pt '' _
    rw [← hrim, ← image_comp]
    refine image_congr fun z hz => pt_local (hne z ?_ (mem_sphere_zero_iff_norm.1 hz).le)
    rw [mem_sphere_zero_iff_norm.1 hz]; exact h1
  · intro z h2 h3 h4
    have h5 : pt (localCoord f z) ∈ outer W := local_mem hf ⟨h3, hfin z h2 h3⟩
    exact h5 (by rw [closure_sphere hb]; exact ⟨_, h4, rfl⟩)

/-- **The outer trace** from the Gaussian part and the mean. -/
theorem trace_of_flat {U W : Window} (hb : Bornology.IsBounded (points W))
    (hW : closure (points W) ⊆ points U) {h : Fld U} {m : ℂ → ℝ} {b : ℝ}
    (hc : Centered h m (outer W)) (hm : Flat m (points W) b) :
    P1064.FullTrace h (outer W) b := by
  intro f hf hi θ ψ hψ
  obtain ⟨ρ, hq⟩ := collar_of_chart hb hf hi
  have hVU : frontier (outer W) ⊆ onSphere U := by
    rw [frontier_outer hb]
    exact image_mono ((frontier_subset_closure.trans isClosed_closure.closure_eq.subset).trans hW)
  have h1 := (hc f hf hi θ ψ hψ).add (hm _ ρ hq θ ψ hψ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [transported hf θ hψ, P1085.transportedSleeve_restrict hf U hVU θ hψ]
    with n h2 h3
  have h4 : ⇑(transportedSleeve ⊤ f θ n ψ) = ⇑(transportedSleeve U f θ n ψ) := by
    rw [← h3]
    funext z
    exact Lib.N4_7Inv.asTest_apply_of _ (transportedSleeve U f θ n ψ).contDiff
      (transportedSleeve U f θ n ψ).hasCompactSupport (fun _ _ => mem_univ _) z
  have h5 := h2.2 m
  rw [h4, sleeve_polar n hψ fun w => m (localCoord f (cis θ * w))] at h5
  rw [h5]
  ring

end CriticalFK.P1195
