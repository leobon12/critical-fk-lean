import CriticalFK.P988Plan
import CriticalFK.P25NbA

/-! P1036: every nested loop lies in the closure of a canonical disk (`P988.Gap3`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1036
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)
open P609 P25 P25.Tr P38 P988

/-- Above an existing node of kind `old` there is a disk which contains it. -/
theorem disk_above (ω : Om) : ∀ (ν : Nd) (t : Ty), sta .root ν = .old t → ω ∈ Tr0.ex ν →
    ∃ s e μ, IsDisk s e μ ∧ ω ∈ Tr0.ex μ ∧ V (Tr0.ch ν ω) ⊆ V (Tr0.ch μ ω)
  | [], t, h, _ => by cases h
  | i :: ν, t, h, hx => by
    rcases e0 : sta .root ν with _ | ⟨s, e⟩ | t'
    · have h1 : (sta .root ν).nxt i.1 = .old t := h
      rw [e0] at h1
      cases h1
    · have h1 : (sta .root ν).nxt i.1 = .old t := h
      rw [e0] at h1
      have h2 : (if i.1 = s then Kn.old ⟨.P, cv s e⟩ else Kn.bd s (!e)) = .old t := h1
      split_ifs at h2 with h3
      exact ⟨s, e, i :: ν, ⟨i, ν, rfl, e0, h3⟩, hx, Subset.rfl⟩
    · obtain ⟨s, e, μ, h1, h2, h3⟩ := disk_above ω ν t' e0 hx.1
      exact ⟨s, e, μ, h1, h2, ((ok1 (show Kn.Vk .root from trivial)).V_mono i ν ω).trans h3⟩

/-- A nonempty active address is below an active cell of the first layer. -/
theorem first_cell (U : Window) (c : ℝ) (k : Fld U) : ∀ s : List ℕ, s ≠ [] → ActiveNode U c k s →
    ∃ n, S10.CellIndex U (nodeLayer U c k []) n ∧
      points (nodeState U c k s).1 ⊆ points (S10.cell U (nodeLayer U c k []) n)
  | [], h, _ => absurd rfl h
  | [n], _, ha => ⟨n, ha.2, Subset.rfl⟩
  | m :: n :: s, _, ha => by
    obtain ⟨j, h1, h2⟩ := first_cell U c k (n :: s) (List.cons_ne_nil _ _) ha.1
    exact ⟨j, h1, (node_domain_subset_parent U c k (n :: s) m).trans h2⟩

theorem root_layer (ψ : HField) : nodeLayer dWin 0 (Dk ψ) [] = S44.loopLayer ψ := by
  simp only [nodeLayer, nodeState, P202.restrict_self]
  rfl

/-- The region of a chart, read in the disk and carried back to the half-plane. -/
theorem back {f : SphereMap} (hf : Gd f) : TT' '' (pt '' (P460.dsk '' V f)) = f '' half := by
  rw [hf.pt_V, image_image, image_image]
  refine image_congr fun z hz => ?_
  have hz' : z ∈ H := hf.V_sub hz
  rw [T_pt (P88.mem_disk.1 (P460.dsk_mem hz')), P460.toHalf_dsk hz']

/-- Every loop is in the closure of a final cell of the tree. -/
theorem loop_leaf {ω : Om} {ψ : HField} (h1 : S43.IsNestedReadout dWin 0 (Dk ψ) (nst ψ)) (h2 : L ψ = L0 ψ)
    (h3 : Mt .root ω ψ) (i : Occurrence (L ψ)) :
    ∃ ν, Tr0.bd (Nn .root) ω ν ∧ (occurrenceLoop i).trace ⊆ closure (Tr0.ch ν ω '' half) := by
  revert i
  rw [h2]
  intro i
  obtain ⟨j, hj⟩ := loop_of_map i
  obtain ⟨e, he⟩ := (s43_readout_iff.1 h1).1
  obtain ⟨⟨s, hs, ha⟩, rfl⟩ := e.surjective j
  obtain ⟨n, hn, hsub⟩ := first_cell dWin 0 (Dk ψ) s hs ha
  rw [root_layer] at hn hsub
  obtain ⟨ν, hν, hc⟩ := h3.2 n hn
  refine ⟨ν, hν, ?_⟩
  rw [show (occurrenceLoop i).trace = _ from congrArg _ hj, loop_map_trace, he,
    ← back ((ok1 (show Kn.Vk .root from trivial)).gd ν ω), ← TT'.image_closure]
  refine image_mono (frontier_subset_closure.trans (closure_mono (image_mono ?_)))
  rw [← hc]
  exact hsub

theorem Gap3_of : CriticalFK.P988.Gap3 := by
  intro h ht hn
  have hr : Kn.Vk .root := trivial
  obtain ⟨N, hN⟩ := exists_ker hr one_pos'
  have := hN.mar
  have := (ok1 hr).prob
  have hm : ((Tr0.P ⊗ₘ N).map Prod.snd) = P460.zeroLaw := marginal hr hN rfl
  have a1 : ∀ᵐ q ∂Tr0.P ⊗ₘ N, S43.IsNestedReadout dWin 0 (Dk q.2) (nst q.2) ∧ L q.2 = L0 q.2 := by
    refine ae_of_ae_map (p := fun ψ => S43.IsNestedReadout dWin 0 (Dk ψ) (nst ψ) ∧ L ψ = L0 ψ)
      measurable_snd.aemeasurable ?_
    rw [hm]
    filter_upwards [nst_read h, L_raw h] with ψ b1 b2 using ⟨b1.1, b2⟩
  have a2 : ∀ᵐ q ∂Tr0.P ⊗ₘ N, Mt .root q.1 q.2 := by
    filter_upwards [ht N hN] with q hq
    have b := hq [] rfl (mem_univ _)
    have e1 : pr (Tr0.ch [] q.1) q.2 = q.2 := pr_id q.2
    have e2 : P201.sb [] q.1 = q.1 := by funext κ; simp [P201.sb]
    rw [e1, e2] at b
    exact b
  apply to_duo hN
  filter_upwards [hn N hN, Measure.quasiMeasurePreserving_snd.ae (a1.and a2)] with z hz hq i
  obtain ⟨ν, hν, hi⟩ := loop_leaf hq.1.1 hq.1.2 hq.2 i
  obtain ⟨x, hx, -⟩ := leaf_val (bd_leaf hν)
  obtain ⟨s, e, μ, hd, hex, hV⟩ := disk_above z.2.1 ν _ hx hν.2
  obtain ⟨σ, v, -, hv, hsc⟩ := hz.2.2 s e μ hd hex
  refine ⟨s, σ, v, hv, hi.trans (closure_mono ?_)⟩
  have hg := fun κ => (ok1 hr).gd κ z.2.1
  rw [sameChart_image hsc, (hg ν).pt_V, (hg μ).pt_V]
  exact image_mono hV

end CriticalFK.P1036

#print axioms CriticalFK.P1036.Gap3_of
