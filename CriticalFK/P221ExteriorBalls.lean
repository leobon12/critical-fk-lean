import CriticalFK.P221PlaneFrontiers

/-! The raw/full-wall induction on either side of a spherical wall.
Planar boundedness is unnecessary: every contact wall avoids the pole. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem rawDrawing_subset_closure_of_readers (R : HalfNode)
    (hR : RawDirichletReads R) (n : ℕ) :
    rawDrawing R.domain R.mean R.field n ⊆ closure (points R.domain) := by
  apply closure_minimal _ isClosed_closure
  apply union_subset frontier_subset_closure
  refine iUnion_subset fun a => iUnion_subset fun _ => iUnion_subset fun ha => ?_
  exact (hR a ha).2.1.closure.trans
    (closure_mono (P214.sweepNode_domain_subset_root _ _ _ a))

theorem raw_drawn_in_node_of_readers (R : HalfNode) (hR : RawDirichletReads R)
    {a : List ℕ} {z : ℂ}
    (hz : z ∈ points (sweepNode R.domain R.mean R.field a).domain)
    (hd : z ∈ rawDrawing R.domain R.mean R.field (a.length + 1)) :
    z ∈ (P211.HL (sweepNode R.domain R.mean R.field a)).trace := by
  by_contra hn
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.mp hd _
    ((sweepNode R.domain R.mean R.field a).domain.isOpen.inter
      (P211.HL (sweepNode R.domain R.mean R.field a)).closed.isClosed.isOpen_compl) ⟨hz, hn⟩
  rcases hwD with hwF | hwD
  · exact hwF.2 (R.domain.isOpen.interior_eq.symm ▸
      P214.sweepNode_domain_subset_root R.domain R.mean R.field a hw.1)
  obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hwD
  obtain ⟨hne, hwe⟩ := mem_iUnion.mp hwe
  by_cases hlen : e.length < a.length
  · exact disjoint_left.mp (raw_earlier_layer_disjoint R.domain R.mean R.field
      (fun b hb => (hR b hb).2.1.closure) a e hne hlen) hw.1 hwe
  have hlen : e.length = a.length := by omega
  by_cases hea : e = a
  · exact hw.2 (hea ▸ hwe)
  have hdis : Disjoint (points (sweepNode R.domain R.mean R.field a).domain)
      (points (sweepNode R.domain R.mean R.field e).domain) :=
    disjoint_left.mpr fun y hya hye => hea
      (raw_address_unique R.domain R.mean R.field e a hlen y hye hya)
  exact disjoint_left.mp (hdis.closure_right (sweepNode R.domain R.mean R.field a).domain.isOpen)
    hw.1 ((hR e hne).2.1.closure hwe)

theorem rawDrawing_subset_fullWallBall_all_sides (S : WallSystem)
    (hS : WallNullFamily S) (hp : ∀ i, pole ∉ wallTrace S i)
    (root : ℕ) (R : HalfNode) (hR : RawDirichletReads R)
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
      have hn := (hR a hne).2.1
      have hf := raw_node_frontier_subset_drawing R.domain R.mean R.field
        (fun b hb => (hR b hb).2.1.frontier) a hne
      by_cases hzN : z ∈ points (sweepNode R.domain R.mean R.field a).domain
      · obtain ⟨V, ⟨i, hi⟩, _, hzV, y, hyV, hyr⟩ := hcov a hne z hzN hzL
        have htr : wallTrace S i = V.loop.trace := by simp [wallTrace, hi]
        have hyp : y ≠ pole := fun he => hp i (he ▸ htr.symm ▸ hyV)
        obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hyp
        have hw : w ∈ frontier (points (sweepNode R.domain R.mean R.field a).domain) := by
          rw [← finite_frontier_onSphere]
          exact hyr
        have hyB := ih a.length ha ⟨w, hf hw, rfl⟩
        exact fullWallBall_mono S root (by omega)
          (fullWallBall_attach ⟨pt w, htr.symm ▸ hyV, hyB⟩ (htr.symm ▸ hzV))
      · have hzF : z ∈ frontier (points (sweepNode R.domain R.mean R.field a).domain) :=
          ⟨hn.closure hzL, fun h => hzN (interior_subset h)⟩
        exact fullWallBall_mono S root (Nat.le_of_lt ha) (ih a.length ha ⟨z, hf hzF, rfl⟩)

theorem fullWallBall_subset_rawDrawing_all_sides (S : WallSystem) (root : ℕ)
    (R : HalfNode) (hR : RawDirichletReads R)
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
            exact ⟨rawDrawing_subset_closure_of_readers R hR (k + 1) hwD,
              fun h => hw (interior_subset h)⟩
          obtain ⟨a, ha, hwa⟩ := raw_complement_covered R.domain R.mean R.field k w ⟨hwU, hwoff⟩
          have hwH := raw_drawn_in_node_of_readers R hR hwa (by rwa [ha])
          have ht := hstep a w i hwa hwH hyi
          rw [ha] at ht
          exact ht hxi
    · have hzF : z ∈ frontier (points R.domain) := ⟨hz, fun h => hzU (interior_subset h)⟩
      exact ⟨z, rawDrawing_mono _ _ _ (Nat.zero_le (n + 1))
        ((rawDrawing_zero R).symm ▸ hzF), rfl⟩

end CriticalFK.P221
