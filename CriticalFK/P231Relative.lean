import CriticalFK.P223Transit
import CriticalFK.P100Child
import CriticalFK.P231Cut

/-! P231: two sphere charts of the same caller differ by one automorphism of the disk, on the
closed disk. The caller may surround infinity: there the transition map has a removable
singularity. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P231
open S11 P223
open S04 (DiskAut autMap)

variable {q q₁ q₂ : QuantumChart} {D : Window}

theorem closed_image (h : Fits q D) : q.embed '' cB = closure (onSphere D) := by
  have hm : ∀ z, pt z ∈ q.embed '' IGBlueprint.D ↔ z ∈ points D := fun z => h.mem_iff
  obtain ⟨⟨R, h1, h2⟩, -⟩ := h
  rw [← closure_image]
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · intro p hp
    induction p using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, (hm z).1 hp, rfl⟩
    | infty =>
      have hO : IsOpen (q.embed '' IGBlueprint.D) := by rw [embed_image h2]; exact h2.2.1.1
      rw [mem_closure_iff_nhds]
      intro N hN
      have h3 : Tendsto (fun z : ℂ => (z : Sph)) (coclosedCompact ℂ) (𝓝 OnePoint.infty) :=
        OnePoint.tendsto_coe_infty
      have h4 : (coclosedCompact ℂ).NeBot := by
        rw [coclosedCompact_eq_cocompact]; infer_instance
      obtain ⟨z, hz1, hz2⟩ := (h3.eventually (inter_mem hN (hO.mem_nhds hp))).exists
      exact ⟨_, hz1, z, (hm z).1 hz2, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hm z).2 hz

theorem open_disk : IsOpen IGBlueprint.D := Metric.isOpen_ball

section Two
variable (h₁ : Fits q₁ D) (h₂ : Fits q₂ D)
include h₁ h₂

theorem trans_spec {z : ℂ} (hz : z ∈ cB) :
    transit q₁ q₂ z ∈ cB ∧ q₂.embed (transit q₁ q₂ z) = q₁.embed z := by
  have h3 : q₁.embed z ∈ q₂.embed '' cB := by
    rw [closed_image h₂, ← closed_image h₁]; exact mem_image_of_mem _ hz
  exact ⟨Function.invFunOn_mem h3, Function.invFunOn_eq h3⟩

theorem trans_back {z : ℂ} (hz : z ∈ cB) : transit q₂ q₁ (transit q₁ q₂ z) = z := by
  have h := trans_spec h₁ h₂ hz
  unfold transit at h ⊢
  rw [h.2]; exact q₁.inverse_embed h₁.2 hz

theorem trans_cont : ContinuousOn (transit q₁ q₂) cB := by
  refine h₂.inverse_cont.comp q₁.continuous_embed.continuousOn fun z hz => ?_
  rw [closed_image h₂, ← closed_image h₁]; exact mem_image_of_mem _ hz

theorem trans_inj : InjOn (transit q₁ q₂) cB := fun z hz w hw h => by
  rw [← trans_back h₁ h₂ hz, ← trans_back h₁ h₂ hw, h]

theorem trans_diff_off {z : ℂ} (hz : z ∈ IGBlueprint.D) (hp : q₁.embed z ≠ pole) :
    DifferentiableAt ℂ (transit q₁ q₂) z := by
  have key : ∀ y, q₁.embed y ≠ pole → pt (q₁.coord y) = q₁.embed y := fun y hy => by
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hy
    unfold QuantumChart.coord; rw [← hu]; rfl
  set w := q₁.coord z with hw
  have ew : pt w = q₁.embed z := key z hp
  have hwD : w ∈ points D := h₁.mem_iff.1 (by rw [ew]; exact mem_image_of_mem _ hz)
  let I : ℂ → ℂ := fun y => q₂.inverse (pt y)
  have eI : I w = transit q₁ q₂ z := by show q₂.inverse (pt w) = _; rw [ew]; rfl
  have hI : ∀ y ∈ points D, I y ∈ IGBlueprint.D ∧ q₂.embed (I y) = pt y := fun y hy => by
    obtain ⟨v, hv, hv'⟩ := h₂.mem_iff.2 hy
    have h3 : I y = v := by
      show q₂.inverse (pt y) = v
      rw [← hv']; exact q₂.inverse_embed h₂.2 (D_cB hv)
    rw [h3]; exact ⟨hv, hv'⟩
  have hIc : ContinuousAt I w := by
    have h3 : ContinuousOn I (points D) :=
      h₂.inverse_cont.comp OnePoint.continuous_coe.continuousOn fun y hy =>
        image_mono (fun _ => D_cB) (h₂.mem_iff.2 hy)
    exact h3.continuousAt (D.isOpen.mem_nhds hwD)
  have hne : q₂.embed (I w) ≠ pole := by rw [(hI w hwD).2]; exact OnePoint.coe_ne_infty w
  have hd := h₂.coord_diff (hI w hwD).1 hne
  have hd0 : deriv q₂.coord (I w) ≠ 0 := by
    have hc := h₂.coord_conf
    refine QuantumZipper.CA.deriv_ne_zero_of_injOn (offPole q₂).isOpen hc.diff hc.inj ?_
    show I w ∈ points (offPole q₂)
    rw [points_offPole, poles_closed]
    exact ⟨(hI w hwD).1, hne⟩
  have hleft : ∀ᶠ y in 𝓝 w, q₂.coord (I y) = y := by
    filter_upwards [D.isOpen.mem_nhds hwD] with y hy
    unfold QuantumChart.coord; rw [(hI y hy).2]; rfl
  have hdI : DifferentiableAt ℂ I w := (hd.hasDerivAt.of_local_left_inverse hIc hd0 hleft).differentiableAt
  have hnear : transit q₁ q₂ =ᶠ[𝓝 z] I ∘ q₁.coord := by
    have h3 : ∀ᶠ y in 𝓝 z, q₁.embed y ≠ pole :=
      q₁.continuous_embed.continuousAt.eventually_ne hp
    filter_upwards [h3] with y hy
    show q₂.inverse (q₁.embed y) = q₂.inverse (pt (q₁.coord y))
    rw [key y hy]
  exact (DifferentiableAt.comp z hdI (h₁.coord_diff hz hp)).congr_of_eventuallyEq hnear

theorem trans_diff {z : ℂ} (hz : z ∈ IGBlueprint.D) : DifferentiableAt ℂ (transit q₁ q₂) z := by
  by_cases hp : q₁.embed z = pole
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [open_disk.mem_nhds hz] with y hy hyz
      refine trans_diff_off h₁ h₂ hy fun e => hyz ?_
      exact h₁.2 (D_cB hy) (D_cB hz) (e.trans hp.symm)
    · exact (trans_cont h₁ h₂).continuousAt (mem_of_superset (open_disk.mem_nhds hz) fun _ => D_cB)
  · exact trans_diff_off h₁ h₂ hz hp

theorem trans_maps {z : ℂ} (hz : z ∈ IGBlueprint.D) : transit q₁ q₂ z ∈ IGBlueprint.D := by
  have hle : ∀ y ∈ IGBlueprint.D, ‖transit q₁ q₂ y‖ ≤ 1 := fun y hy =>
    mem_cB.1 (trans_spec h₁ h₂ (D_cB hy)).1
  by_contra hn
  have h1 : ‖transit q₁ q₂ z‖ = 1 := le_antisymm (hle z hz) (not_lt.1 fun h => hn (mem_D.2 h))
  have h2 : IsLocalMax (norm ∘ transit q₁ q₂) z := by
    filter_upwards [open_disk.mem_nhds hz] with y hy
    show ‖_‖ ≤ ‖_‖
    rw [h1]; exact hle y hy
  have h3 : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (transit q₁ q₂) y := by
    filter_upwards [open_disk.mem_nhds hz] with y hy using trans_diff h₁ h₂ hy
  have h4 := Complex.eventually_eq_of_isLocalMax_norm h3 h2
  have h5 : ∀ᶠ y in 𝓝 z, y = z := by
    filter_upwards [h4, open_disk.mem_nhds hz] with y hy hyD
    exact trans_inj h₁ h₂ (D_cB hyD) (D_cB hz) hy
  have h6 : ∀ᶠ y in 𝓝[≠] z, y = z := h5.filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, hy'⟩ := (h6.and self_mem_nhdsWithin).exists
  exact hy' hy

/-- **The relative automorphism of two charts of one caller.** -/
theorem exists_relative : ∃ A : DiskAut, ChartsVia A q₂.embed q₁.embed := by
  have hbij : BijOn (transit q₁ q₂) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => trans_maps h₁ h₂ hz, fun z hz w hw h =>
      trans_inj h₁ h₂ (D_cB hz) (D_cB hw) h, fun z hz => ?_⟩
    exact ⟨transit q₂ q₁ z, trans_maps h₂ h₁ hz, trans_back h₂ h₁ (D_cB hz)⟩
  obtain ⟨A, hA⟩ := P100.exists_aut_ball
    (fun z hz => (trans_diff h₁ h₂ hz).differentiableWithinAt) hbij
  refine ⟨A, q₂.continuous_embed, q₁.continuous_embed, fun z hz => ?_⟩
  have h3 : EqOn (transit q₁ q₂) (autMap A) cB := by
    refine EqOn.of_subset_closure hA (trans_cont h₁ h₂) ?_ (fun _ h => D_cB h) subset_rfl
    rw [cB_eq]; exact P100.aut_cont A
  have hz' : z ∈ cB := by rw [cB_eq]; exact hz
  rw [← h3 hz', (trans_spec h₁ h₂ hz').2]

end Two
end CriticalFK.P231
