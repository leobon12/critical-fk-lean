import CriticalFK.P221BoundedFill

/-! The two finite composition identities need only a bounded Dirichlet
window. Their Gaussian input is closed and uses no area-decay assertion. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

theorem tv_closed : P201.TV := ⟨P201.U6_1a_new.1, P201.U6_1a_new.2.1⟩

theorem plane_ch_mean {N : HalfNode} (hN : PlaneTwo N) {i : ℕ}
    (hi : CellIndex N.domain (HL N) i) :
    (ch N i).mean = N.mean - 1 ∨ (ch N i).mean = N.mean + 1 := by
  rcases hN.A.lab i hi with h | h
  · left; change (HL N).label i / heightGap = _; rw [h]; field_simp [heightGap_pos.ne']
  · right; change (HL N).label i / heightGap = _; rw [h]; field_simp [heightGap_pos.ne']

theorem plane_raw_labels {U : Window} {m : ℝ} {h : Fld U}
    (hN : ∀ a : List ℕ, (points (sweepNode U m h a).domain).Nonempty →
      PlaneTwo (sweepNode U m h a)) (a : List ℕ) (i : ℕ)
    (hp : (sweepNode U m h (a ++ [i])).present = true) :
    (sweepNode U m h (a ++ [i])).mean = (sweepNode U m h a).mean - 1 ∨
    (sweepNode U m h (a ++ [i])).mean = (sweepNode U m h a).mean + 1 := by
  obtain ⟨ha, hi, hd, _⟩ := P211.present_split hp
  have hne : (points (sweepNode U m h (a ++ [i])).domain).Nonempty := by
    rw [hd]; exact ⟨_, P211.cell_nonempty hi⟩
  have hn := hN a (hne.mono (P214.sweepNode_domain_subset _ _ _ a [i]))
  have hj : CellIndex (sweepNode U m h a).domain (HL (sweepNode U m h a)) i := by
    simpa only [dom, rec', if_pos ha] using hi
  rw [P214.sweepNode_append_singleton]
  exact plane_ch_mean hn hj

namespace Bounded
open P201

theorem completed_two {U : Window} (hD : IsDirichletDomain U)
    (hb : Bornology.IsBounded (points U)) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      completedHalfLayers U c h 2 = (fullLayer U c h).trace := by
  have hg := heightGap_pos
  have hr := sweep_rev tv_closed hD hb c
  have hfull := rev_unique tv_closed hD hb
    (by linarith : 0 < 2 * heightGap) (by linarith : 0 < 2 * heightGap)
    (by linarith) ((fill_fin tv_closed hb
      (by linarith : 0 < 2 * heightGap) (by linarith : 0 < 2 * heightGap)
      (by linarith) (fin_odd c) act_meas (hr 0).2).mono new_full)
  filter_upwards [hfull, (hr 0).1.reg,
    ae_good tv_closed hb le_rfl (fin_ev c) (hr 0).1 (c := c)] with h hf hr0 hG
  change (P201.fillA U (Act0 c) (HH (2 * heightGap) (2 * heightGap)) (MM U c 1) h).trace =
    (fullLayer U c h).trace at hf
  rw [← hf]
  apply completed_eq (k := 1) _ hr0.1
  intro j hj
  obtain rfl : j = 0 := by omega
  exact hG.1

theorem ae_sel {V : Window} (hD : IsDirichletDomain V)
    (hb : Bornology.IsBounded (points V)) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Sel (rootNode V d k) := by
  have h0 := P202.heightGap_pos'
  filter_upwards [ae_all_iff.mpr fun b => selective tv_closed hD hb d (sg_cases b)]
    with k hk b n
  have h3 := hk b
  show ((asymmetricLayer V d (sg b) k).trace ∩ _).Nonempty ↔ _
  rw [← h3]
  unfold selectiveFullTrace filledTrace
  rw [closure_hit]
  constructor
  · rintro ⟨z, hz | hz, hn⟩
    · exact Or.inl ⟨z, hz, hn⟩
    · obtain ⟨j, ⟨hj, hl⟩, hz⟩ := mem_iUnion₂.1 hz
      have hm : (ch (rootNode V d k) j).mean = d + sg b := by
        show (halfLayer V d k).label j / heightGap = _
        rw [hl]; field_simp
      refine Or.inr ⟨j, hj, hm, z, ?_, hn⟩
      show z ∈ (fullLayer _ (ch (rootNode V d k) j).mean _).trace
      rw [hm]; exact hz
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, hm, z, hz, hn⟩)
    · exact ⟨z, Or.inl hz, hn⟩
    · have hm' : (halfLayer V d k).label j / heightGap = d + sg b := hm
      refine ⟨z, Or.inr (mem_iUnion₂.2 ⟨j, ⟨hj, ?_⟩, ?_⟩), hn⟩
      · rw [← hm']; field_simp
      · have hz' : z ∈ (fullLayer (ch (rootNode V d k) j).domain (ch (rootNode V d k) j).mean
          (ch (rootNode V d k) j).field).trace := hz
        rw [hm] at hz'; exact hz'

theorem ae_comp {V : Window} (hD : IsDirichletDomain V)
    (hb : Bornology.IsBounded (points V)) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Comp2 (rootNode V d k) := by
  filter_upwards [completed_two hD hb d, raw_planeTwo_ae V hD d,
    scalar_planeTwo_ae V hD d] with k h3 hN hT n
  have hlab := plane_raw_labels hN
  show ((fullLayer V d k).trace ∩ _).Nonempty ↔ _
  rw [← h3]
  unfold completedHalfLayers drawnHalfLayers
  have hroot : (sweepNode V d k []).present = true ∧ (sweepNode V d k []).active = true := ⟨rfl, rfl⟩
  have hlive1 : ∀ j, CellIndex V (halfLayer V d k) j →
      (sweepNode V d k [j]).present = true ∧ (sweepNode V d k [j]).active = true := fun j hj => by
    have hp : (sweepNode V d k [j]).present = true := decide_eq_true ⟨rfl, rfl, hj⟩
    have hm : (sweepNode V d k [j]).mean = d - 1 ∨ (sweepNode V d k [j]).mean = d + 1 := hlab [] j hp
    refine ⟨hp, decide_eq_true ⟨⟨rfl, rfl, hj⟩, fun h => ?_, fun h => ?_⟩⟩
    · have h' : (sweepNode V d k [j]).mean = d - 2 := h
      rw [h'] at hm; rcases hm with h | h <;> linarith
    · have h' : (sweepNode V d k [j]).mean = d + 2 := h
      rw [h'] at hm; rcases hm with h | h <;> linarith
  rw [closure_hit]
  constructor
  · rintro ⟨z, hz | hz, hn⟩
    · obtain ⟨z, hz, hn⟩ := (closure_hit n).1 ⟨z, hz, hn⟩
      rcases hz with hz | hz
      · exact Or.inl ⟨z, hT.A.frontier hz, hn⟩
      · obtain ⟨a, ha, hl, hz⟩ := by simpa only [mem_iUnion] using hz
        match a, ha with
        | [], _ => exact Or.inl ⟨z, hz, hn⟩
        | [j], _ =>
          have hj : CellIndex V (halfLayer V d k) j := (of_decide_eq_true hl.1 : _ ∧ _ ∧ _).2.2
          exact Or.inr ⟨j, hj, Or.inl ⟨z, hz, hn⟩⟩
    · obtain ⟨a, ha, hl, hz⟩ := by simpa only [mem_iUnion] using hz
      match a, ha with
      | [j, i], _ =>
        have h5 := (of_decide_eq_true hl.1 : _ ∧ _ ∧ _)
        have hj : CellIndex V (halfLayer V d k) j := (of_decide_eq_true h5.1 : _ ∧ _ ∧ _).2.2
        exact Or.inr ⟨j, hj, Or.inr ⟨i, h5.2.2, (parity hlab [j, i] hl).1 ⟨1, rfl⟩, z, hz, hn⟩⟩
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, ⟨z, hz, hn⟩ | ⟨i, hi, hm, z, hz, hn⟩⟩)
    · refine ⟨z, Or.inl (subset_closure (Or.inr ?_)), hn⟩
      simp only [mem_iUnion]
      exact ⟨[], by simp, hroot, hz⟩
    · refine ⟨z, Or.inl (subset_closure (Or.inr ?_)), hn⟩
      simp only [mem_iUnion]
      exact ⟨[j], by simp, hlive1 j hj, hz⟩
    · refine ⟨z, Or.inr ?_, hn⟩
      simp only [mem_iUnion]
      have hl := hlive1 j hj
      have hm' : (sweepNode V d k [j, i]).mean = d := hm
      refine ⟨[j, i], by simp, ⟨decide_eq_true ⟨hl.1, hl.2, hi⟩, decide_eq_true ⟨⟨hl.1, hl.2, hi⟩, ?_, ?_⟩⟩, hz⟩
      · show (sweepNode V d k [j, i]).mean ≠ _
        rw [hm']; intro h; linarith
      · show (sweepNode V d k [j, i]).mean ≠ _
        rw [hm']; intro h; linarith

end Bounded
end CriticalFK.P221
