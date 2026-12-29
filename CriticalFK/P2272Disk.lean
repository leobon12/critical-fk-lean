import CriticalFK.P2005Law

/-! P2272, part 1: **one fresh disk**. A point z of the disk which is not on the full layer lies inside one of the disks which the branch j cuts off, and on the rim of none (`Sharp`, `sharp_ae`).
What a branch finds is on the full layer (`found_layer`), and a fixed point is off the full layer (`full_off`), so the chart of the disk is not needed here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2272
open P1862
open S10 (childDomain heightGap MarkSample fullLayer Layer)

/-- Points off the full layer are inside one piece of each branch, and on the rim of no piece. -/
def Sharp (m : MarkSample) (c : ℝ) (h : Fld dWin) : Prop :=
  ∀ z ∈ IGBlueprint.D, z ∉ (fullLayer dWin c h).trace → ∀ j, (∃ e k, Piece m c h j e k ∧ z ∈ childDomain k) ∧
    ∀ e k, Piece m c h j e k → z ∈ closure (childDomain k) → z ∈ childDomain k

section one
variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- What a branch finds in the disk is on the full layer. -/
theorem found_layer (X : P212.Ctx d c x y h) {j : ℕ} {z : ℂ} (hz : z ∈ IGBlueprint.D) (k : z ∈ P212.FS c x y h j) : z ∈ (fullLayer dWin c h).trace := by
  rcases k with k | k
  · exact (X.on j).2 z hz k
  · obtain ⟨n, -, k⟩ := mem_iUnion₂.1 k
    exact P465.cell_front (frontier_subset_closure k) hz fun k' => P212.cell_fr_off k' k

theorem sharp (X : P212.Ctx d c x y h) (F : P2005.Fan (d, x, y) c h) : Sharp (d, x, y) c h := by
  intro z hz hn j
  have hoff : z ∈ IGBlueprint.D \ P212.FS c x y h j := ⟨hz, fun k => hn (found_layer X hz k)⟩
  have hcl : IsClosed (P212.FS c x y h j) := (X.tour j).found_closed
  have piece_of : ∀ e k, Piece (d, x, y) c h j e k → ∀ v ∈ childDomain k, P212.piece (P212.FS c x y h j) v = childDomain k := fun e k hk => by
    obtain ⟨n, hn, -⟩ := P229.component_mem hk.2
    exact (P1905.child_piece X (show (S10.fullFanBranch d c x (y j) h).exploration.offspring n = some k from hn)).2
  constructor
  · have ho : IsOpen (P212.piece (P212.FS c x y h j) z) := (Metric.isOpen_ball.sdiff hcl).connectedComponentIn
    have hzz : z ∈ P212.piece (P212.FS c x y h j) z := mem_connectedComponentIn hoff
    obtain ⟨e, k, hk, v, hv, hvk⟩ := F.fills j _ ho ⟨z, hzz, hz⟩
    refine ⟨e, k, hk, ?_⟩
    rw [← piece_of e k hk v hvk]
    have : P212.piece (P212.FS c x y h j) z = P212.piece (P212.FS c x y h j) v := connectedComponentIn_eq hv
    rw [← this]; exact hzz
  · intro e k hk hc
    by_contra hnk
    obtain ⟨v, hv⟩ : (childDomain k).Nonempty := closure_nonempty_iff.1 ⟨z, hc⟩
    have e1 := piece_of e k hk v hv
    refine hoff.2 (P212.frontier_piece hcl (z₀ := v) ?_ hz)
    rw [e1]
    exact ⟨hc, fun hi => hnk (interior_subset hi)⟩
end one

/-- **Almost every fresh disk.** -/
theorem sharp_ae (H : P2005.Inputs) : OnFresh Sharp := by
  intro P hP c
  filter_upwards [fresh_ctx P472.limit4 P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed H.line P1719.critMap H.signed P hP c, P2005.fan_ae H P hP c]
    with w a b using sharp a.1 b

theorem full_map (c : ℝ) : S10.TwoValuedMap dWin (c * heightGap) (2 * heightGap) (2 * heightGap) (fullLayer dWin c) := by
  have h0 := P202.heightGap_pos'
  exact P201.U6_1a_new.2.1 dWin (P212.isDirichlet_of_jordan S10.round_isJordanWindow) (c * heightGap) (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith) |>.1

/-- A fixed point is off the full layer. -/
theorem full_off (c : ℝ) {z : ℂ} (hz : z ∈ IGBlueprint.D) : ∀ᵐ h ∂gffLaw dWin (fun _ => c * heightGap), z ∉ (fullLayer dWin c h).trace := by
  have hM := full_map c
  have hz' : z ∈ points dWin := P212.pD.symm ▸ hz
  have hne : points dWin ≠ univ := fun e => by
    have : (2 : ℂ) ∈ points dWin := e ▸ mem_univ _
    rw [P212.pD] at this
    have := mem_ball_zero_iff.1 this
    norm_num at this
  have h2 := P214.trace_null P227.disc_admissible hne hM.2 hz'
  exact ae_of_ae_map (measurable_id.prodMk hM.1).aemeasurable (measure_eq_zero_iff_ae_notMem.1 h2)

/-- "z is on the layer A" is a Borel relation. -/
theorem on_layer_measurable : MeasurableSet {p : ℂ × Layer | p.1 ∈ p.2.trace} := by
  have hm : ∀ O : Set ℂ, IsOpen O → MeasurableSet {A : Layer | (A.trace ∩ O).Nonempty} := fun O hO => by
    have : MeasurableSpace.comap Layer.trace S10.planeHitting ≤ (inferInstance : MeasurableSpace Layer) := le_sup_left
    exact this _ ⟨{A | (A ∩ O).Nonempty}, MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩, rfl⟩
  have e : {p : ℂ × Layer | p.1 ∈ p.2.trace} = ⋂ n, ({p : ℂ × Layer | p.1 ∈ (P201.bl n : Set ℂ)}ᶜ ∪ {p | (p.2.trace ∩ (P201.bl n : Set ℂ)).Nonempty}) := by
    ext p
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h n
      by_cases k : p.1 ∈ (P201.bl n : Set ℂ)
      · exact .inr ⟨_, h, k⟩
      · exact .inl k
    · intro h
      by_contra k
      have ho : IsOpen (p.2.trace : Set ℂ)ᶜ := p.2.closed.isClosed.isOpen_compl
      obtain ⟨n, h1, h2⟩ := P201.exists_bl ho k
      rcases h n with h3 | ⟨v, v1, v2⟩
      · exact h3 h1
      · exact h2 v2 v1
  rw [e]
  exact .iInter fun n => ((measurable_fst (P201.bl n).isOpen.measurableSet).compl).union (measurable_snd (hm _ (P201.bl n).isOpen))

end CriticalFK.P2272
#print axioms CriticalFK.P2272.sharp_ae
