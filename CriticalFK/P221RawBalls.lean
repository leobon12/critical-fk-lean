import CriticalFK.P221RawContact
import CriticalFK.P221NullAttachments

/-! Deterministic identification of raw drawings with full-wall balls inside
a bounded root. The initial-neighbor and confinement inputs are explicit. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem AttachedWallCover.mono {S T : WallSystem} {N : HalfNode}
    (h : AttachedWallCover S N) (hm : ∀ V, Occurs S V → Occurs T V) :
    AttachedWallCover T N := by
  intro z hz hzL
  obtain ⟨V, hV, hs, hzV, ht⟩ := h z hz hzL
  exact ⟨V, hm V hV, hs, hzV, ht⟩

theorem rawDrawing_zero (R : HalfNode) :
    rawDrawing R.domain R.mean R.field 0 = frontier (points R.domain) := by
  simp [rawDrawing, isClosed_frontier.closure_eq]

theorem rawDrawing_subset_closure (R : HalfNode) (hR : RawNice R) (n : ℕ) :
    rawDrawing R.domain R.mean R.field n ⊆ closure (points R.domain) := by
  apply closure_minimal _ isClosed_closure
  apply union_subset frontier_subset_closure
  refine iUnion_subset fun a => iUnion_subset fun _ => iUnion_subset fun ha => ?_
  exact (hR a ha).two.A.closure.trans
    (closure_mono (P214.sweepNode_domain_subset_root _ _ _ a))

theorem rawDrawing_subset_fullWallBall (S : WallSystem) (hS : WallNullFamily S)
    (root : ℕ) (R : HalfNode) (hR : RawNice R)
    (hb : Bornology.IsBounded (points R.domain))
    (hzero : pt '' frontier (points R.domain) = wallTrace S root)
    (hcov : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
      AttachedWallCover S (sweepNode R.domain R.mean R.field a)) :
    ∀ n, pt '' rawDrawing R.domain R.mean R.field n ⊆ fullWallBall S root n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply image_subset_iff.mpr
    apply closure_minimal _ ((fullWallBall_closed S hS root n).preimage OnePoint.continuous_coe)
    intro z hz
    rcases hz with hz | hz
    · have hz0 : pt z ∈ wallTrace S root := by rw [← hzero]; exact ⟨z, hz, rfl⟩
      exact fullWallBall_mono S root (Nat.zero_le n) hz0
    · obtain ⟨a, ha, hne, hzL⟩ := mem_iUnion.mp hz
        |>.imp fun _ h => mem_iUnion.mp h |>.imp fun _ h => mem_iUnion.mp h
      have hn := hR a hne
      have hf := raw_node_frontier_subset_drawing R.domain R.mean R.field
        (fun b hb => (hR b hb).two.A.frontier) a hne
      by_cases hzN : z ∈ points (sweepNode R.domain R.mean R.field a).domain
      · obtain ⟨V, ⟨i, hi⟩, _, hzV, y, hyV, hyr⟩ := hcov a hne z hzN hzL
        have htr : wallTrace S i = V.loop.trace := by simp [wallTrace, hi]
        rw [P211.frontier_onSphere
          (hb.subset (P214.sweepNode_domain_subset_root _ _ _ a))] at hyr
        obtain ⟨w, hw, rfl⟩ := hyr
        have hyB := ih a.length ha ⟨w, hf hw, rfl⟩
        exact fullWallBall_mono S root (by omega)
          (fullWallBall_attach ⟨pt w, htr.symm ▸ hyV, hyB⟩ (htr.symm ▸ hzV))
      · have hzF : z ∈ frontier (points (sweepNode R.domain R.mean R.field a).domain) :=
          ⟨hn.two.A.closure hzL, fun h => hzN (interior_subset h)⟩
        exact fullWallBall_mono S root (Nat.le_of_lt ha) (ih a.length ha ⟨z, hf hzF, rfl⟩)

theorem fullWallBall_subset_rawDrawing (S : WallSystem) (root : ℕ)
    (R : HalfNode) (hR : RawNice R)
    (hzero : pt '' frontier (points R.domain) = wallTrace S root)
    (hfwd : ∀ n, pt '' rawDrawing R.domain R.mean R.field n ⊆ fullWallBall S root n)
    (hin : ∀ i, (wallTrace S i ∩ onSphere R.domain).Nonempty →
      wallTrace S i ⊆ pt '' closure (points R.domain))
    (hfirst : ∀ i, (wallTrace S i ∩ onSphere R.domain).Nonempty →
      (wallTrace S i ∩ wallTrace S root).Nonempty →
      wallTrace S i ⊆ pt '' rawDrawing R.domain R.mean R.field 1)
    (hstep : ∀ a z i,
      z ∈ points (sweepNode R.domain R.mean R.field a).domain →
      z ∈ (P211.HL (sweepNode R.domain R.mean R.field a)).trace →
      pt z ∈ wallTrace S i →
      wallTrace S i ⊆ pt '' rawDrawing R.domain R.mean R.field (a.length + 2)) :
    ∀ n, fullWallBall S root n ∩ pt '' closure (points R.domain) ⊆
      pt '' rawDrawing R.domain R.mean R.field n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [rawDrawing_zero, hzero]
    exact hx.1
  | succ n ih =>
    intro x hx
    rcases hx.1 with hxB | hxB
    · exact image_mono (rawDrawing_mono _ _ _ (Nat.le_succ n)) (ih ⟨hxB, hx.2⟩)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
    obtain ⟨z, hz, rfl⟩ := hx.2
    by_cases hzU : z ∈ points R.domain
    · have hhit : (wallTrace S i ∩ onSphere R.domain).Nonempty :=
        ⟨pt z, hxi, ⟨z, hzU, rfl⟩⟩
      have hsub := hin i hhit
      cases n with
      | zero => exact hfirst i hhit hi hxi
      | succ k =>
        by_cases hold : (wallTrace S i ∩ pt '' rawDrawing R.domain R.mean R.field k).Nonempty
        · obtain ⟨y, hyi, hyD⟩ := hold
          have hball := fullWallBall_attach ⟨y, hyi, hfwd k hyD⟩
          exact image_mono (rawDrawing_mono _ _ _ (Nat.le_succ (k + 1)))
            (ih ⟨hball hxi, ⟨z, hz, rfl⟩⟩)
        · obtain ⟨y, hyi, hyB⟩ := hi
          obtain ⟨w, hwD, he⟩ := ih ⟨hyB, hsub hyi⟩
          subst y
          have hwoff : w ∉ rawDrawing R.domain R.mean R.field k :=
            fun h => hold ⟨pt w, hyi, w, h, rfl⟩
          have hwU : w ∈ points R.domain := by
            by_contra hw
            apply hwoff
            apply rawDrawing_mono _ _ _ (Nat.zero_le k)
            rw [rawDrawing_zero]
            exact ⟨rawDrawing_subset_closure R hR (k + 1) hwD,
              fun h => hw (interior_subset h)⟩
          obtain ⟨a, ha, hwa⟩ := raw_complement_covered R.domain R.mean R.field k w ⟨hwU, hwoff⟩
          have hwH := raw_drawn_in_node R hR hwa (by rwa [ha])
          have ht := hstep a w i hwa hwH hyi
          rw [ha] at ht
          exact ht hxi
    · have hzF : z ∈ frontier (points R.domain) := ⟨hz, fun h => hzU (interior_subset h)⟩
      exact ⟨z, rawDrawing_mono _ _ _ (Nat.zero_le (n + 1))
        ((rawDrawing_zero R).symm ▸ hzF), rfl⟩

end CriticalFK.P221
