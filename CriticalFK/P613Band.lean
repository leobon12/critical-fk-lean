import CriticalFK.P613ChartChange
import CriticalFK.P613NestedGeometry

/-! P613: a conformal comparison of rings, continuous on both boundaries. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

structure BandMap (U K J U' K' J' : Set ℂ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f U
  cont : ContinuousOn f (U ∪ K ∪ J)
  inj : InjOn f (U ∪ K ∪ J)
  image : f '' U = U'
  edge : f '' K = K'
  hole : f '' J = J'

theorem cring_decomp {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    P615.cring r = ring r ∪ S04.boundaryCircle ∪ sphere (0 : ℂ) r := by
  ext z
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hlo with he | hlo
    · exact Or.inr (by simpa only [mem_sphere_zero_iff_norm] using he.symm)
    · rcases eq_or_lt_of_le hhi with he | hhi
      · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl ⟨hlo, hhi⟩)
  · rintro ((h | h) | h)
    · exact ⟨h.1.le, h.2.le⟩
    · exact ⟨(show ‖z‖ = 1 from h) ▸ hr1.le, (show ‖z‖ = 1 from h).le⟩
    · have he : ‖z‖ = r := by simpa only [mem_sphere_zero_iff_norm] using h
      exact ⟨he.ge, he.le.trans hr1.le⟩

theorem fullChart_image {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : P615.FullChart r U K p a) :
    a '' P615.cring r = U ∪ S04.boundaryCircle ∪ K := by
  rw [cring_decomp ha.radius.1 ha.radius.2, image_union, image_union,
    ha.image, ha.edge, ha.low.image_eq, ← P615.circle_eq]
  ac_rfl

theorem annular_band {r : ℝ} {U K U' K' : Set ℂ} {p p' : ℂ} {a b : ℂ → ℂ}
    (ha : P615.FullChart r U K p a) (hb : P615.FullChart r U' K' p' b)
    (hi : InjOn a (P615.cring r)) (hi' : InjOn b (P615.cring r)) :
    BandMap U S04.boundaryCircle K U' S04.boundaryCircle K' (annularChange r a b) := by
  refine ⟨ha.image ▸ annularChange_hol ha.hol hb.hol hi,
    fullChart_image ha ▸ annularChange_cont ha.full hb.full hi,
    fullChart_image ha ▸ annularChange_inj hi hi', ?_, annularChange_circle ha hb hi, ?_⟩
  · rw [← ha.image, annularChange_image hi (show ring r ⊆ P615.cring r from
      fun _ hz => ⟨hz.1.le, hz.2.le⟩), hb.image]
  · rw [← ha.edge, annularChange_image hi (show S04.boundaryCircle ⊆ P615.cring r from
      fun z hz => ⟨(show ‖z‖ = 1 from hz) ▸ ha.radius.2.le, (show ‖z‖ = 1 from hz).le⟩), hb.edge]

def pushMap (a b f : ℂ → ℂ) : ℂ → ℂ :=
  b ∘ f ∘ Function.invFunOn a (ring 0 ∪ S04.boundaryCircle)

theorem pushMap_apply {a b f : ℂ → ℂ} (hi : InjOn a (ring 0 ∪ S04.boundaryCircle))
    {z : ℂ} (hz : z ∈ ring 0 ∪ S04.boundaryCircle) : pushMap a b f (a z) = b (f z) := by
  simp only [pushMap, Function.comp_apply, hi.leftInvOn_invFunOn hz]

theorem pushMap_image {a b f : ℂ → ℂ} (hi : InjOn a (ring 0 ∪ S04.boundaryCircle))
    {A : Set ℂ} (hA : A ⊆ ring 0 ∪ S04.boundaryCircle) :
    pushMap a b f '' (a '' A) = b '' (f '' A) := by
  rw [← image_comp, ← image_comp]
  exact image_congr fun z hz => pushMap_apply hi (hA hz)

theorem push_band {U K U' K' V J V' J' : Set ℂ} {p p' : ℂ} {a b f : ℂ → ℂ}
    (ha : RingChart 0 U K p a) (hb : RingChart 0 U' K' p' b)
    (hc : ContinuousOn (Function.invFunOn a (ring 0 ∪ S04.boundaryCircle))
      (a '' (ring 0 ∪ S04.boundaryCircle)))
    (H : BandMap V S04.boundaryCircle J V' S04.boundaryCircle J' f)
    (hV : V ⊆ ring 0) (hJ : J ⊆ ring 0) (hV' : V' ⊆ ring 0) (hJ' : J' ⊆ ring 0) :
    BandMap (a '' V) K (a '' J) (b '' V') K' (b '' J') (pushMap a b f) := by
  let E := V ∪ S04.boundaryCircle ∪ J
  let E' := V' ∪ S04.boundaryCircle ∪ J'
  have hs : E ⊆ ring 0 ∪ S04.boundaryCircle :=
    union_subset (union_subset (hV.trans subset_union_left) subset_union_right) (hJ.trans subset_union_left)
  have hs' : E' ⊆ ring 0 ∪ S04.boundaryCircle :=
    union_subset (union_subset (hV'.trans subset_union_left) subset_union_right) (hJ'.trans subset_union_left)
  have hf : f '' E = E' := by
    dsimp only [E, E']; rw [image_union, image_union, H.image, H.edge, H.hole]
  have he : a '' E = a '' V ∪ K ∪ a '' J := by
    dsimp only [E]; rw [image_union, image_union, ha.edge]
  have hfa : MapsTo f E E' := fun z hz => hf ▸ mem_image_of_mem f hz
  have hv : MapsTo (Function.invFunOn a (ring 0 ∪ S04.boundaryCircle)) (a '' E) E := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ha.inj.leftInvOn_invFunOn (hs hz)]
    exact hz
  have hcc : ContinuousOn (pushMap a b f) (a '' E) :=
    hb.cont.comp (H.cont.comp (hc.mono (image_mono hs)) hv) (fun z hz => hs' (hfa (hv hz)))
  have hii : InjOn (pushMap a b f) (a '' E) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hh
    rw [pushMap_apply ha.inj (hs hz), pushMap_apply ha.inj (hs hw)] at hh
    exact congrArg a (H.inj hz hw (hb.inj (hs' (hfa hz)) (hs' (hfa hw)) hh))
  refine ⟨?_, he ▸ hcc, he ▸ hii, ?_, ?_, ?_⟩
  · have hvin : MapsTo (Function.invFunOn a (ring 0 ∪ S04.boundaryCircle)) (a '' V) V := by
      rintro _ ⟨z, hz, rfl⟩
      rw [ha.inj.leftInvOn_invFunOn (Or.inl (hV hz))]
      exact hz
    have hd := (inverse_hol (P615.isOpen_ring 0) subset_union_left ha.hol ha.inj).mono (image_mono hV)
    exact hb.hol.comp (H.hol.comp hd hvin) (fun z hz =>
      hV' (H.image ▸ mem_image_of_mem f (hvin hz)))
  · rw [pushMap_image ha.inj (hV.trans subset_union_left), H.image]
  · rw [← ha.edge, pushMap_image ha.inj subset_union_right, H.edge, hb.edge]
  · rw [pushMap_image ha.inj (hJ.trans subset_union_left), H.hole]

#print axioms annular_band
#print axioms push_band
end CriticalFK.P613
