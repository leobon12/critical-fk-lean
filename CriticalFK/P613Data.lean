import CriticalFK.P613Split
import CriticalFK.P613SeamLabels
import CriticalFK.P613FieldTransport

/-! P613: extracting the canonical data used in the two-loop comparison. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3

theorem pole_not_trace {W : Window} {L : Loop} (hs : L.trace ⊆ pt '' points W) :
    pole ∉ L.trace := by
  intro h
  obtain ⟨z, -, he⟩ := hs h
  exact OnePoint.coe_ne_infty z he

theorem chart_root_mem {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) : p ∈ K := by
  rw [← ha.edge, ← ha.root]
  exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)

theorem inner_data {W : Window} {ρ : Sph} {h : Fld W} {Γ : LoopCollection}
    {L : Loop} {p : ℂ} {O : Rim} {I : Core} (H : LoopHole W ρ h Γ L p O I)
    {a : ℂ → ℂ} (ha : RingChart 0 (inside L) (flat L.trace) p a) :
    I.1 = chg 2 pWin a h ∧ LoopsThrough a (ring 0) (pt '' inside L) Γ I.2 := by
  obtain ⟨b, hb, he, hl, -⟩ := H.inner
  have hab := P612.inner_chart_unique H.simple (pole_not_trace H.sub) H.around hb ha
  refine ⟨he.trans ?_, P612.loopsBy_congr
    (P612.atInfinity_eqOn (hab.mono subset_union_left)) hl⟩
  apply S03S2.chg_congr'
  rw [P615.points_ringWin]
  exact hab.mono subset_union_left

theorem closed_inner_data {W : Window} {ρ : Sph} {h : Fld W} {Γ : LoopCollection}
    {L : Loop} {p : ℂ} {O : Rim} {I : Core} (H : LoopHole W ρ h Γ L p O I)
    {a : ℂ → ℂ} (ha : RingChart 0 (inside L) (flat L.trace) p a) :
    ∃ b, RingChart 0 (inside L) (flat L.trace) p b ∧
      ContinuousOn b (P615.cring 0) ∧ InjOn b (P615.cring 0) ∧
      EqOn a b (ring 0 ∪ S04.boundaryCircle) := by
  obtain ⟨b, hb, hc, hi⟩ := P612.exists_closed_inner H.simple (pole_not_trace H.sub)
    H.around (chart_root_mem ha)
  exact ⟨b, hb, hc, hi, P612.inner_chart_unique H.simple (pole_not_trace H.sub) H.around ha hb⟩

theorem flat_image_pt {A : Set Sph} {B : Set ℂ} (he : A = pt '' B) : flat A = B := by
  rw [he]
  exact preimage_image_eq _ OnePoint.coe_injective

theorem edgeChange_field {W W' : Window} {r : ℝ} {U K U' K' : Set ℂ}
    {p p' : ℂ} {a b : ℂ → ℂ} {h : Fld W} {h' : Fld W'}
    (ha : RingChart r U K p a) (hb : RingChart r U' K' p' b)
    (hU : IsOpen U) (hs : U ⊆ points W) (hs' : U' ⊆ points W')
    (he : chg 2 (ringWin r) a h = chg 2 (ringWin r) b h') :
    restrictField (win U) h = chg 2 (win U) (edgeChange r a b) h' := by
  have hpU : points (win U) = U := hU.interior_eq
  have hf : Conf (edgeChange r a b) (win U) W' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpU, ← ha.image]; exact edgeChange_hol ha.hol hb.hol ha.inj
    · rw [hpU, ← ha.image]
      exact (edgeChange_inj ha.inj hb.inj).mono (image_mono subset_union_left)
    · rw [hpU, ← ha.image]
      rintro _ ⟨z, hz, rfl⟩
      rw [edgeChange_apply ha.inj (Or.inl hz)]
      exact hs' (hb.image ▸ mem_image_of_mem b hz)
  apply field_transport (ringChart_conf ha hs) (ringChart_conf hb hs') hf
    (show win U ≤ W from fun z hz => hs (hpU ▸ (show z ∈ points (win U) from hz)))
  · rw [P615.points_ringWin, hpU, ha.image]
  · rw [P615.points_ringWin]
    exact fun z hz => edgeChange_apply ha.inj (Or.inl hz)
  · exact he

#print axioms inner_data
#print axioms edgeChange_field
end CriticalFK.P613
