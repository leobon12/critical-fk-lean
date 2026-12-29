import CriticalFK.P202Nest

/-! P202: only finitely many loops of a valid system separate two given loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P202
open S10 P209

/-- Neighbourhoods with connected complement which miss two given points. -/
theorem exists_cap {x y y' : Sph} (hy : y ≠ x) (hy' : y' ≠ x) :
    ∃ U : Set Sph, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧ y ∉ U ∧ y' ∉ U := by
  have hf : ∃ f : Sph ≃ₜ Sph, f x = pole := by
    cases x using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z => exact ⟨IGBlueprint.Lib.SphereTopology.toPole z, IGBlueprint.Lib.SphereTopology.toPole_self z⟩
  obtain ⟨f, hf⟩ := hf
  have key : ∀ v : Sph, v ≠ x → ∃ w : ℂ, f v = pt w := fun v hv => by
    have h : f v ≠ pole := fun h => hv (f.injective (h.trans hf.symm))
    generalize f v = u at h
    cases u using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe w => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := key y hy
  obtain ⟨w', hw'⟩ := key y' hy'
  let R := max ‖w‖ ‖w'‖
  let A : Set Sph := pt '' closedBall (0 : ℂ) R
  have hA : IsClosed A := ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed
  refine ⟨(f ⁻¹' A)ᶜ, (hA.preimage f.continuous).isOpen_compl, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : f x ∈ A := h
    rw [hf] at h1
    obtain ⟨u, -, hu⟩ := h1
    exact OnePoint.coe_ne_infty u hu
  · rw [compl_compl, ← f.image_symm]
    exact (((convex_closedBall (0 : ℂ) R).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)).image _
      f.symm.continuous.continuousOn
  · exact fun h => h (show f y ∈ A from hw ▸ ⟨w, mem_closedBall_zero_iff.2 (le_max_left _ _), rfl⟩)
  · exact fun h => h (show f y' ∈ A from hw' ▸ ⟨w', mem_closedBall_zero_iff.2 (le_max_right _ _), rfl⟩)

/-- A small loop does not separate two nontrivial connected sets. -/
theorem exists_scale {A B : Set Sph} (hA : A.Nontrivial) (hB : B.Nontrivial) (hAc : IsPreconnected A) : ∃ δ : ℝ, 0 < δ ∧ ∀ X : Wall, X.Valid → X.loop.diameter < δ → Disjoint A X.loop.trace →
      Disjoint B X.loop.trace → ∀ t, B ⊆ X.side t → A ⊆ X.side t := by
  have h1 : ∀ x : Sph, ∃ U : Set Sph, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧ (A ∩ Uᶜ).Nonempty ∧ (B ∩ Uᶜ).Nonempty := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hA.exists_ne x
    obtain ⟨y', hy', hyx'⟩ := hB.exists_ne x
    obtain ⟨U, a, b, c, d, e⟩ := exists_cap hyx hyx'
    exact ⟨U, a, b, c, ⟨y, hy, d⟩, ⟨y', hy', e⟩⟩
  choose U hUo hxU hUc hUA hUB using h1
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ST3.Sphere)) (c := U) isCompact_univ hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨δ, hδ, fun X hX hd hAX hBX t hBt => ?_⟩
  obtain ⟨x, hx⟩ := (trace_connected hX).nonempty
  obtain ⟨i, hi⟩ := hball x (mem_univ _)
  have hXU : X.loop.trace ⊆ U i := fun y hy => hi <| by
    rw [mem_ball]
    exact (dist_le_diam_of_mem (P39.traceCompact X.loop).isCompact.isBounded hy hx).trans_lt hd
  have hdU : Disjoint (U i)ᶜ X.loop.trace := (disjoint_compl_left (a := U i)).mono_right hXU
  obtain ⟨b, hbB, hbU⟩ := hUB i
  have h2 : (U i)ᶜ ⊆ X.side t := sub_side hX (hUc i) hdU ⟨b, hbU, hBt hbB⟩
  obtain ⟨a, haA, haU⟩ := hUA i
  exact sub_side hX hAc hAX ⟨a, haA, h2 haU⟩

theorem separating_finite {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W V : Wall} (hW : Occurs S W)
    (hV : Occurs S V) (s : Side) : {n | ∃ X, S n = some X ∧ X.loop.trace ⊆ W.side s ∧ ∃ t, W.loop.trace ⊆ X.side t ∧
      Disjoint V.loop.trace (X.side t)}.Finite := by
  have hWv := valid_of hS hW
  have hVv := valid_of hS hV
  obtain ⟨δ, hδ, h⟩ := exists_scale (simple_trace_nontrivial hVv.1) (simple_trace_nontrivial hWv.1)
    (trace_connected hVv).isPreconnected
  obtain ⟨m, hm⟩ := hV
  refine ((hS.2.2.1 δ hδ).union (finite_singleton m)).subset ?_
  rintro n ⟨X, hn, hXs, t, hWX, hVX⟩
  by_cases he : X.loop = V.loop
  · exact Or.inr (hS.2.1 n m X V hn hm he)
  refine Or.inl ⟨X, hn, not_lt.1 fun hd => ?_⟩
  have hXv := valid_of hS ⟨n, hn⟩
  have h1 := h X hXv hd (disj_of hS ⟨m, hm⟩ ⟨n, hn⟩ (Ne.symm he)) ((side_disj hXv t).mono_left hWX) t hWX
  obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
  exact hVX.le_bot ⟨hy, h1 hy⟩

/-- **A neighbour** on the side where another loop lies. -/
theorem exists_neighbour {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W V : Wall} (hW : Occurs S W)
    (hV : Occurs S V) {s : Side} (hVs : V.loop.trace ⊆ W.side s) :
    ∃ X t, Occurs S X ∧ X.loop.trace ⊆ W.side s ∧ DirectChild S X t W :=
  exists_parent hS hW hV hVs (separating_finite hS hW hV s)

end CriticalFK.P202
