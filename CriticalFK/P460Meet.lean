import CriticalFK.P460Rim
import CriticalFK.P460Trunk
import CriticalFK.P289Line
import MoT.S12GB

/-! P460: `S44.Q13_meet` from `S43.U6_1a`: trunk and loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr S10 MoT MoT.S15O1

/-- What is known about the tree. -/
def Good (ω : Om) : Prop := Geo ω ∧ ∀ π, ty0 p0 π = P0 → Rim (P201.sb π ω)

theorem ae_good (h : S43.U6_1a) : ∀ᵐ ω ∂TT.P, Good ω := ae_geo.and (ae_rim h)

theorem lf_split {ω : Om} {ν : Nd} (h : Lf ω ν) : ∃ κ i, ν = κ ++ [i] := by
  rcases List.eq_nil_or_concat ν with rfl | ⟨κ, i, rfl⟩
  · exact absurd (not_not.1 h.1.2).2 nlP
  · exact ⟨κ, i, List.concat_eq_append⟩

/-- The first pocket around a final cell. -/
theorem first_pocket {ω : Om} {κ : Nd} {i : Ix} (h : Lf ω (κ ++ [i])) :
    ∃ q : Pocket, q.ofChord (ω []) ∧ q.side = i.1 ∧ V (TT.ch (κ ++ [i]) ω) ⊆ points q.dom := by
  have hi : ω [] ∈ (TT.S []).ok i := lf_step h
  have h1 : V (TT.ch (κ ++ [i]) ω) ⊆ V ((TT.S []).kid i (ω [])) := by
    rw [P201.sub_ch, V_comp ((P201.sub_ok tt_ok [i]).gd κ _)]
    exact image_mono ((P201.sub_ok tt_ok [i]).gd κ _).V_sub
  have e := node_S (ν := []) nlP
  rw [show TT.S [] = _ from e] at hi h1
  exact ⟨_, hi.1.1, hi.1.2.1, h1.trans (V_kd hi).subset⟩

theorem hit_closed (s : Side) (μ : Nd) (ω : Om) : IsClosed (Hit s μ ω) := by
  have h1 : IsClosed ((ω μ).trace ∩ shore s) := by
    refine IsClosed.inter ?_ isClosed_closure
    exact (isCompact_Icc.image (Lib.N17_2Window.continuous_run _)).isClosed
  exact (h1.isCompact.image_of_continuousOn
    ((tt_ok.gd μ ω).cont.mono fun z hz => Lib.N5_3Fin.shore_subset hz.2)).isClosed

/-- A path does not stay in countably many contact sets. -/
theorem no_hits {ω : Om} (hG : Geo ω) (s : Side) {γ : ℝ≥0 → Sph} (hγ : Continuous γ) (hi : Function.Injective γ)
    {a b : ℝ≥0} (hab : a < b) (h : ∀ u ∈ Ioo a b, ∃ μ, ¬ p0.Leaf (ty0 p0 μ) ∧ γ u ∈ Hit s μ ω) : False := by
  have hB : BaireSpace (Ioo a b) := isOpen_Ioo.baireSpace
  have hN : Nonempty (Ioo a b) := (nonempty_Ioo.2 hab).to_subtype
  obtain ⟨μ, ⟨w, hw⟩, hw'⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun μ : Nd => {u : Ioo a b | ¬ p0.Leaf (ty0 p0 μ) ∧ γ u ∈ Hit s μ ω}) (fun μ => by
      by_cases hl : p0.Leaf (ty0 p0 μ)
      · simp only [hl, not_true, false_and]; exact isClosed_empty
      · simp only [hl, not_false_eq_true, true_and]
        exact (hit_closed s μ ω).preimage (hγ.comp continuous_subtype_val))
    (eq_univ_of_forall fun u => mem_iUnion.2 (h u u.2))
  obtain ⟨O, hO, hOs⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hw')
  · have h1 : O ∩ Ioo a b ∈ 𝓝 w := inter_mem hO (isOpen_Ioo.mem_nhds hw)
    obtain ⟨c, hc, hcs⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨b, hw.2⟩
    have h2 : ∀ u ∈ Ioo w c, ¬ p0.Leaf (ty0 p0 μ) ∧ γ u ∈ Hit s μ ω := fun u hu => by
      have h3 := hcs ⟨hu.1.le, hu.2⟩
      exact hOs (a := ⟨u, h3.2⟩) h3.1
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 hc
    refine no_arc (tt_ok.gd μ ω).cont (tt_ok.gd μ ω).inj (hG.sg μ (h2 u hu).1).null hγ hi hc fun v hv => ?_
    obtain ⟨y, ⟨hy, hy'⟩, e⟩ := (h2 v hv).2
    rcases Lib.N5_3Fin.shore_cases hy' with rfl | ⟨x, -, rfl⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨x, hy, e.symm⟩

/-- A point of the ring is in the closed cell. -/
theorem ring_mem {ω : Om} {h : HField} {n : ℕ} {ν : Nd} (e : S44.filling h n = V (TT.ch ν ω)) {z : ℂ}
    (hz : z ∈ S44.ring h n) : IGBlueprint.pt z ∈ CC ν ω := by
  rw [CC_eq, ← e]
  exact OnePoint.continuous_coe.continuousOn.image_closure ⟨z, frontier_subset_closure hz, rfl⟩

theorem meet_tree {ω : Om} {h : HField} (hm : Mate ω h) (hA : Good ω) (hs : S41.GoodShape (S44.line h)) :
    (∀ n, CellIndex dWin (S44.loopLayer h) n → ∀ u, S44.trunkAt h u ∉ S44.filling h n) ∧
    (∀ n, S44.Met h n → ∀ (s : Side) (p : Piece), IsPiece half (walls (sideOf s) fun _ => S44.line h) p →
      IGBlueprint.pt '' S44.filling h n ⊆ p.U → (S44.turn h n : ℝ) = s.sign) ∧
    ∀ n, CellIndex dWin (S44.loopLayer h) n → interior {u | S44.trunkAt h u ∈ S44.ring h n} = ∅ := by
  have htr : ∀ u, IGBlueprint.pt (S44.trunkAt h u) ∈ (ω []).trace := fun u => by
    rw [hm.line]; exact trunk_trace hs.1 hs.2.1 u
  refine ⟨fun n hn u hu => ?_, fun n hn s p hp hsub => ?_, fun n hn => ?_⟩
  · obtain ⟨ν, hν, e, -⟩ := cell_node hm hn
    rw [fill_node e] at hu
    refine off_first hA.1 hν ?_ (htr u)
    rw [gd_half (tt_ok.gd ν ω)]; exact ⟨_, hu, rfl⟩
  · obtain ⟨hn, u, hu⟩ := hn
    obtain ⟨ν, hν, e, hl⟩ := cell_node hm hn
    obtain ⟨κ, i, rfl⟩ := lf_split hν
    have hty := (touch_first hA.1 hA.2 hν (ring_mem (fill_node e) hu) (htr u)).1
    have hc : Lib.N5_3Fin.Good (ω []) := by rw [hm.line]; exact ⟨hs.1, hs.2.1⟩
    rw [← hm.line] at hp
    obtain ⟨q, hq, hqs, hqU, -⟩ := P289.pocket_of_piece hc hp
    obtain ⟨q', hq', hqs', hV⟩ := first_pocket hν
    have hz : localCoord (TT.ch (κ ++ [i]) ω) Complex.I ∈ V (TT.ch (κ ++ [i]) ω) :=
      ⟨_, show 0 < Complex.I.im by simp, rfl⟩
    have h1 : localCoord (TT.ch (κ ++ [i]) ω) Complex.I ∈ points q.dom := by
      have h2 := hsub ⟨_, (fill_node e).symm ▸ hz, rfl⟩
      rw [← hqU] at h2
      exact P201.mem_onSphere.1 h2
    have hd := MoT.S13S2.dom_eq_of_mem hq hq' h1 (hV hz)
    have hside : s = i.1 := by rw [← hqs, ← hqs']; exact (MoT.S12G.same_pocket hc hq hq' hd).1
    rw [hty] at hl
    have hp := lm4_pos
    unfold S44.turn
    rw [hl, hside]
    cases i.1
    · rw [ite_eq_right]
      · simp [Side.sign]
      · simp only [fin, Side.opp, Side.sign]; linarith
    · rw [ite_eq_left]
      · simp [Side.sign]
      · simp only [fin, Side.opp, Side.sign]; linarith
  · obtain ⟨ν, hν, e, -⟩ := cell_node hm hn
    obtain ⟨κ, i, rfl⟩ := lf_split hν
    by_contra hne
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨b, hub, hb⟩ := exists_Ico_subset_of_mem_nhds (mem_interior_iff_mem_nhds.1 hu) ⟨u + 1, by simp⟩
    refine no_hits hA.1 i.1.opp (OnePoint.continuous_coe.comp (trunk_cont hs.1 hs.2.1))
      (OnePoint.coe_injective.comp (trunk_inj hs.1 hs.2.1)) hub fun v hv => ?_
    exact (touch_first hA.1 hA.2 hν (ring_mem (fill_node e) (hb ⟨hv.1.le, hv.2⟩)) (htr v)).2

/-- **`S44.Q13_meet`** from the two-valued sets. -/
theorem Q13_meet_of (h : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_meet := by
  have h1 : ∀ᵐ g ∂zeroLaw, S41.GoodShape (S44.line g) := Q13_trunk_of.2.2.2.mono fun _ hg => hg.1
  have h2 := to_field ⟨h.1, h.2.1⟩ (B := fun g => S41.GoodShape (S44.line g) → _) (ae_good h)
    fun ω g hm hA hs => meet_tree hm hA hs
  filter_upwards [h1, h2] with g a b
  exact b a

end CriticalFK.P460
