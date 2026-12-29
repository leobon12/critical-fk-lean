import CriticalFK.P724Bad
import CriticalFK.P612Hole

/-! P724, part 7: bad pairs are carried by conformal charts which extend to homeomorphisms of the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3

theorem sides_map {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (f : Sph ≃ₜ Sph) (hf : f pole = pole) :
    outer (L.map f) = f '' outer L ∧ loopInterior (L.map f) = f '' loopInterior L := by
  have H0 := P612.twoSides_loop hs hp
  have H := H0.image f
  have h1 : pole ∈ f '' outer L := ⟨pole, mem_connectedComponentIn hp, hf⟩
  have h2 : outer (L.map f) = f '' outer L := by
    rw [outer, P38.loop_map_trace]; exact H.symm.compA h1
  refine ⟨h2, ?_⟩
  ext z
  change z ∉ (L.map f).trace ∪ outer (L.map f) ↔ z ∈ f '' loopInterior L
  rw [P38.loop_map_trace, h2, mem_union, not_or]
  constructor
  · rintro ⟨ht, ho⟩
    exact (show z ∈ f '' loopInterior L ∪ f '' outer L from H.union ▸ ht).resolve_right ho
  · intro hi
    exact ⟨fun ht => H.disjA.le_bot ⟨hi, ht⟩, fun ho => H.disj.le_bot ⟨hi, ho⟩⟩

/-- Every loop of `Δ` goes to a loop of `Γ`. -/
def Into (f : Sph ≃ₜ Sph) (Δ Γ : LoopCollection) : Prop :=
  ∀ i : Occurrence Δ, ∃ j : Occurrence Γ, occurrenceLoop j = (occurrenceLoop i).map f

theorem into_map (f : Sph ≃ₜ Sph) (Γ : LoopCollection) : Into f Γ (mapCollection f Γ) := fun i => by
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  exact ⟨e i, he i⟩

theorem into_symm (f : Sph ≃ₜ Sph) (Γ : LoopCollection) : Into f (mapCollection f.symm Γ) Γ := fun i => by
  obtain ⟨e, he⟩ := mapCollection_spec f.symm Γ
  refine ⟨e.symm i, ?_⟩
  have h := he (e.symm i)
  rw [e.apply_symm_apply] at h
  rw [h, ← P38.loop_map_trans, f.symm_trans_self, P38.loop_map_refl]

theorem into_local (A : Set Sph) {f : Sph ≃ₜ Sph} {Δ Γ : LoopCollection} (h : Into f Δ (P38.localCollection A Γ)) :
    Into f Δ Γ := fun i => by
  obtain ⟨j, hj⟩ := h i
  let e := P38.filterOccurrenceEquiv {L : Loop | L.trace ⊆ A} Γ
  have hh : occurrenceLoop j = occurrenceLoop (e.symm j).1 :=
    (congrArg occurrenceLoop (e.apply_symm_apply j)).symm.trans
      (P38.filterOccurrenceEquiv_loop {L : Loop | L.trace ⊆ A} Γ (e.symm j))
  exact ⟨(e.symm j).1, hh.symm.trans hj⟩

/-- **Bad pairs are carried forward by a chart.** -/
theorem bad_push {V W : Window} {φ : ℂ → ℂ} (hφ : Conf φ V W) (f : Sph ≃ₜ Sph) (hp : f pole = pole)
    (h0 : f (pt 0) = pt 0) (he : ∀ z ∈ points V, f (pt z) = pt (φ z)) {A B : Set Sph}
    (hA : A ⊆ pt '' (points V ∪ {0})) (hAB : MapsTo f A B) {h : Fld W} {Δ Γ : LoopCollection} (hs : Into f Δ Γ)
    (H : (chg 2 V φ h, Δ) ∈ Bad V A) : (h, Γ) ∈ Bad W B := by
  obtain ⟨i, i1, i2, i3, i4⟩ := H
  obtain ⟨j, hj⟩ := hs i
  set L' := occurrenceLoop i with hL'
  have hpL : pole ∉ L'.trace := fun hx => by
    obtain ⟨u, -, e⟩ := hA (i2 hx)
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨s1, s2⟩ := sides_map i1 hpL f hp
  have hin := trace_in hA i3 i2
  refine ⟨j, ?_, ?_, ?_, fun M => i4 ?_⟩
  · rw [hj]; exact P38.loop_map_simple f i1
  · rw [hj, P38.loop_map_trace]; exact (hAB.mono_left i2).image_subset
  · rw [hj]
    show pt 0 ∈ loopInterior (L'.map f)
    rw [s2]; exact ⟨pt 0, i3, h0⟩
  · rw [hj] at M
    refine M.chart hφ hin ?_ (fun z hz ho => ?_) fun z hz hi => ⟨?_, fun hz0 => hi.2 ?_⟩
    · ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        show pt (φ u) ∈ (L'.map f).trace
        rw [P38.loop_map_trace, ← he u (hin hu)]
        exact mem_image_of_mem f hu
      · intro hz
        have hz' : pt z ∈ (L'.map f).trace := hz
        rw [P38.loop_map_trace] at hz'
        obtain ⟨y, hy, e⟩ := hz'
        obtain ⟨u, -, rfl⟩ := hA (i2 hy)
        exact ⟨u, hy, OnePoint.coe_injective ((he u (hin hy)).symm.trans e)⟩
    · show pt (φ z) ∈ outer (L'.map f)
      rw [s1, ← he z hz]; exact mem_image_of_mem f ho
    · show pt (φ z) ∈ loopInterior (L'.map f)
      rw [s2, ← he z hz]; exact mem_image_of_mem f hi.1
    · have h1 : f (pt z) = f (pt 0) := by rw [he z hz, h0, mem_singleton_iff.1 hz0]
      exact OnePoint.coe_injective (f.injective h1)

end CriticalFK.P724
