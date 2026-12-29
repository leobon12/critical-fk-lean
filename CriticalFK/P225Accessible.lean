import CriticalFK.P225Protection
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N17_2Window

/-! Accessibility supplied by the repaired deterministic statement. These facts
use the infimum only as an order bound; they assert no stopping-time property. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P225
open S11

theorem protection_safe_before (U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) {σ θ t : ℝ} (h : σ ≤ θ)
    (ht : t ∈ Ico σ (protectionEnd U f T p σ θ)) :
    p.run t ∈ onSphere T.rangeWindow ∧
      p.run t ∉ closure (onSphere T.targetCutoff) ∧ CompatibleAt U f T p σ t := by
  have htθ := ht.2.le.trans (protectionEnd_bounds U f T p h).2
  have hn : ¬ (p.run t ∉ onSphere T.rangeWindow ∨
      p.run t ∈ closure (onSphere T.targetCutoff) ∨ ¬ CompatibleAt U f T p σ t) := by
    intro hb
    apply (not_le_of_gt ht.2)
    apply csInf_le
    · refine ⟨σ, ?_⟩
      rintro s (rfl | hs)
      · exact h
      · exact hs.1
    · exact Or.inr ⟨ht.1, htθ, hb⟩
  simpa only [not_or, not_not] using hn

theorem closure_mem_of_local_eq {X : Type*} [TopologicalSpace X]
    {A B O : Set X} {x : X} (hO : IsOpen O) (hx : x ∈ O)
    (he : A ∩ O = B ∩ O) (ha : x ∈ closure A) : x ∈ closure B := by
  apply mem_closure_iff.mpr
  intro Q hQ hxQ
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.mp ha (Q ∩ O) (hQ.inter hO) ⟨hxQ, hx⟩
  have hyB : y ∈ B ∩ O := he ▸ (show y ∈ A ∩ O from ⟨hyA, hy.2⟩)
  exact ⟨y, hy.1, hyB.1⟩

theorem compatible_access {U : Window} {f : SphereMap} {T : ProtectionCode}
    {p : DirectedPortion} {σ t : ℝ} (hc : CompatibleAt U f T p σ t)
    (ha : p.run t ∈ closure (targetComponent U f (p.part 0 t))) :
    p.run t ∈ closure (targetComponent T.domain T.chart (p.part σ t)) := by
  obtain ⟨O, hO, hx, he⟩ := hc
  exact closure_mem_of_local_eq hO hx he ha

theorem targetComponent_antitone {U : Window} {f : SphereMap}
    {a b : DirectedPortion} (hab : a.trace ⊆ b.trace) :
    targetComponent U f b ⊆ targetComponent U f a := by
  unfold targetComponent
  apply iUnion_mono
  intro N
  apply iInter_mono
  intro n
  apply iInter_mono
  intro _
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right hab)

theorem trace_part (p : DirectedPortion) {a b : ℝ} (hab : a ≤ b) :
    (p.part a b).trace = p.run '' Icc a b := by
  have hc : Continuous fun s : ℝ => p.run (a + (b - a) * s) :=
    (Lib.N17_2Window.continuous_run p).comp (by fun_prop)
  rw [Curve.part, Lib.N5_2.trace_ofFun hc.continuousOn]
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨a + (b - a) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases hab.eq_or_lt with he | he
    · have hs' : s = a := by linarith [hs.1, hs.2]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hs']⟩
    · have hd : 0 < b - a := sub_pos.mpr he
      refine ⟨(s - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr hs.1) hd.le,
          (div_le_one hd).mpr (by linarith [hs.2])⟩, ?_⟩
      congr 1
      field_simp
      ring

theorem targetComponent_part_antitone (U : Window) (f : SphereMap)
    (p : DirectedPortion) {σ s t : ℝ} (hs : σ ≤ s) (hst : s ≤ t) :
    targetComponent U f (p.part σ t) ⊆ targetComponent U f (p.part σ s) := by
  apply targetComponent_antitone
  rw [trace_part p hs, trace_part p (hs.trans hst)]
  exact image_mono (Icc_subset_Icc le_rfl hst)

/-- All later protected points, including the stop, border the artificial
target component after an earlier protected prefix. -/
theorem protected_future_access {U : Window} {f : SphereMap} {T : ProtectionCode}
    {p : DirectedPortion} {σ : ℝ} (hσ : σ ≤ 1)
    (ha : ∀ t ∈ Ico σ 1, p.run t ∈ closure (targetComponent U f (p.part 0 t)))
    {s : ℝ} (hs : s ∈ Ico σ (protectionEnd U f T p σ 1)) :
    p.run '' Icc s (protectionEnd U f T p σ 1) ⊆
      closure (targetComponent T.domain T.chart (p.part σ s)) := by
  let e := protectionEnd U f T p σ 1
  let C := p.run ⁻¹' closure (targetComponent T.domain T.chart (p.part σ s))
  have hC : IsClosed C := isClosed_closure.preimage (Lib.N17_2Window.continuous_run p)
  have hpre : Ico s e ⊆ C := by
    intro t ht
    have hte : t ∈ Ico σ e := ⟨hs.1.trans ht.1, ht.2⟩
    have hat := compatible_access (protection_safe_before U f T p hσ hte).2.2
      (ha t ⟨hte.1, ht.2.trans_le (protectionEnd_bounds U f T p hσ).2⟩)
    exact closure_mono (targetComponent_part_antitone T.domain T.chart p hs.1 ht.1) hat
  have hclosed := closure_minimal hpre hC
  rw [closure_Ico hs.2.ne] at hclosed
  rintro _ ⟨t, ht, rfl⟩
  exact hclosed ht

#print axioms protected_future_access
end CriticalFK.P225
