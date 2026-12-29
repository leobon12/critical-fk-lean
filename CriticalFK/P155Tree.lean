import CriticalFK.P155Swap
import CriticalFK.P157Tree

/-! P155, part 13: the swap for the nodes of the tree. For a node whose TOTAL map into the ancestor is conformal, the change
of the ancestor field inside a compact part of the image of the node changes neither the node nor its map. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S07 CriticalFK.P100

variable {K : Set ℂ} {ds ds' : DiskState} {x : ℂ} {c : ℝ} {J : Fld dWin} {U : Node → ℝ}

theorem rs_snoc {d : S05.D} {v : Node} {j : ℕ} {st' : LaunchState} :
    recursiveStates d c J U (v ++ [j]) = some st' ↔ ∃ st ch, recursiveStates d c J U v = some st ∧
      st.branch.exploration.offspring j = some ch ∧ st' = childLaunch st ch (U (v ++ [j])) := by
  unfold recursiveStates
  rw [P157.descend_append]
  simp only [List.nil_append, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨st, h1, ch, h2, h3⟩; exact ⟨st, ch, h1, h2, h3.symm⟩
  · rintro ⟨st, ch, h1, h2, h3⟩; exact ⟨st, h1, ch, h2, h3.symm⟩

/-- A child of a branch in the field: a cut region and its chart. -/
theorem off_spec {d : MarkedD} {a : ℝ} {I : Fld dWin} {n : ℕ} {ch : PinchDisk S05.D}
    (h : (branchInField d a I).exploration.offspring n = some ch) :
    ∃ g, (branchInField d a I).exploration = pinchRun 2 d g ∧ g = (signedExploration a d.1.2 d.2 I).geometry ∧
      Cuts d g (rationalPoint n) ∧ ch.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
      ch.disk.1 = pulledDisk 2 d.1.1 ch.chart := by
  refine ⟨_, rfl, rfl, ?_⟩
  obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h2, rfl⟩ := raw_time h1
  exact ⟨h2, rfl, rfl⟩

/-- Either the total map is conformal and the field is transported by it, or it is constant. -/
theorem into_cases (d : S05.D) (v : Node) : ∀ s, recursiveStates d c J U v = some s →
    (∃ dd : MarkedD, s.branch = branchInField dd s.constant s.auxiliary) ∧
    ((Conf s.intoAncestor dWin dWin ∧ unitField 2 s.branch.parent.disk.1 = chg 2 dWin s.intoAncestor (unitField 2 d.1)) ∨
      ∃ a, EqOn s.intoAncestor (fun _ => a) (points dWin)) := by
  induction v using List.reverseRecOn with
  | nil =>
    intro s h
    obtain rfl := Option.some.inj h
    exact ⟨⟨_, rfl⟩, Or.inl ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, (chg_id 2 _).symm⟩⟩
  | append_singleton v j ih =>
    intro s h
    obtain ⟨st, ch, h1, h2, rfl⟩ := rs_snoc.1 h
    obtain ⟨⟨dd, hb⟩, h3⟩ := ih st h1
    refine ⟨⟨_, rfl⟩, ?_⟩
    have h2' := h2
    rw [hb] at h2
    obtain ⟨g, -, -, hc, hf, he⟩ := off_spec h2
    have hsub := region_sub dd g (rationalPoint j)
    show (Conf (st.intoAncestor ∘ ch.chart) dWin dWin ∧ unitField 2 ch.disk.1 = _) ∨ _
    rcases chart_cases (bornRegion dd g (rationalPoint j)) with h4 | h4
    · have h5 : Conf ch.chart dWin dWin := hf ▸ P104.comp_conf h4 hsub
      rcases h3 with ⟨h3, h6⟩ | ⟨a, h3⟩
      · refine Or.inl ⟨h3.comp h5, ?_⟩
        rw [he, P104.unit_pulled 2 _ h5]
        have : unitField 2 dd.1.1 = unitField 2 st.branch.parent.disk.1 := by rw [hb]; rfl
        rw [this, h6, chg_comp 2 h3 h5]; rfl
      · exact Or.inr ⟨a, fun z hz => h3 (h5.maps hz)⟩
    · exact Or.inr ⟨st.intoAncestor 0, fun z _ => by show st.intoAncestor (ch.chart z) = _; rw [hf, h4]⟩

theorem not_const {f : ℂ → ℂ} (h : Conf f dWin dWin) {a : ℂ} (h' : EqOn f (fun _ => a) (points dWin)) : False := by
  have h0 : (0 : ℂ) ∈ points dWin := by rw [P104.ptsD]; exact Metric.mem_ball_self one_pos
  have h1 : (1 / 2 : ℂ) ∈ points dWin := by rw [P104.ptsD, mem_ball_zero_iff]; norm_num
  have := h.inj h0 h1 ((h' h0).trans (h' h1).symm)
  norm_num at this

/-- **The swap for a node.** -/
theorem node_swap (hK : IsCompact K) (S : SwapS K ds ds') (v : Node) : ∀ s, recursiveStates (ds, x) c J U v = some s →
    Conf s.intoAncestor dWin dWin → K ⊆ s.intoAncestor '' points dWin →
    ∃ s', recursiveStates (ds', x) c J U v = some s' ∧ s'.intoAncestor = s.intoAncestor ∧ s'.constant = s.constant ∧
      s'.auxiliary = s.auxiliary ∧ ∃ e e' a b, s.branch = branchInField ((e, a), b) s.constant s.auxiliary ∧
        s'.branch = branchInField ((e', a), b) s.constant s.auxiliary ∧ SwapS (s.intoAncestor ⁻¹' K ∩ points dWin) e e' := by
  induction v using List.reverseRecOn with
  | nil =>
    intro s h _ hKs
    obtain rfl := Option.some.inj h
    refine ⟨_, rfl, rfl, rfl, rfl, ds, ds', x, boundaryLabel ds.2.2 x (U []), rfl, ?_, S.bdy, ?_⟩
    · show branchInField ((ds', x), boundaryLabel ds'.2.2 x (U [])) c J = _
      rw [S.bdy]; rfl
    · exact S.off.mono fun z hz hz' => ⟨hz', hz⟩
  | append_singleton v j ih =>
    intro s h hs hKs
    obtain ⟨st, ch, h1, h2, rfl⟩ := rs_snoc.1 h
    change Conf (st.intoAncestor ∘ ch.chart) dWin dWin at hs
    change K ⊆ (st.intoAncestor ∘ ch.chart) '' points dWin at hKs
    obtain ⟨⟨dd, hb⟩, h3⟩ := into_cases _ v st h1
    have hstc : Conf st.intoAncestor dWin dWin := by
      rcases h3 with h3 | ⟨a, h3⟩
      · exact h3.1
      · obtain ⟨g, -, -, hc, hf, he⟩ := off_spec (hb ▸ h2)
        rcases chart_cases (bornRegion dd g (rationalPoint j)) with h4 | h4
        · have h5 : Conf ch.chart dWin dWin := hf ▸ P104.comp_conf h4 (region_sub dd g (rationalPoint j))
          exact (not_const hs fun z hz => h3 (h5.maps hz)).elim
        · exact (not_const hs (a := st.intoAncestor 0) fun z _ => by show st.intoAncestor (ch.chart z) = _; rw [hf, h4]).elim
    have hcm : MapsTo ch.chart (points dWin) (points dWin) := by
      obtain ⟨g, -, -, hc, hf, he⟩ := off_spec (hb ▸ h2)
      rcases chart_cases (bornRegion dd g (rationalPoint j)) with h4 | h4
      · exact hf ▸ (P104.comp_conf h4 (region_sub dd g (rationalPoint j))).maps
      · exact (not_const hs (a := st.intoAncestor 0) fun z _ => by show st.intoAncestor (ch.chart z) = _; rw [hf, h4]).elim
    have hKst : K ⊆ st.intoAncestor '' points dWin := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hKs hz
      exact ⟨_, hcm hw, rfl⟩
    obtain ⟨st', k1, k2, k3, k4, e, e', a, b, k5, k6, k7⟩ := ih st h1 hstc hKst
    set L := st.intoAncestor ⁻¹' K ∩ points dWin with hL
    have cL : IsCompact L := compact_pre hstc hK hKst
    have h2' := h2
    rw [k5] at h2'
    obtain ⟨g, hg, hg', hc, hf, he⟩ := off_spec h2'
    have hLc : L ⊆ ch.chart '' points dWin := fun z ⟨hz, hzD⟩ => by
      obtain ⟨w, hw, hw'⟩ := hKs hz
      exact ⟨w, hw, hstc.inj (hcm hw) hzD hw'⟩
    have hR : IsComponentChart (bornRegion ((e, a), b) g (rationalPoint j)) (componentChart (bornRegion ((e, a), b) g (rationalPoint j))) := by
      rcases chart_cases (bornRegion ((e, a), b) g (rationalPoint j)) with h4 | h4
      · exact h4
      · exact (not_const hs (a := st.intoAncestor 0) fun z _ => by show st.intoAncestor (ch.chart z) = _; rw [hf, h4]).elim
    have hLR : L ⊆ bornRegion ((e, a), b) g (rationalPoint j) := by
      rw [hf, P104.ptsD, ← P104.ball_eq, hR.2.image_eq] at hLc; exact hLc
    obtain ⟨r1, r2, r3⟩ := run_swap (g := g) cL k7 hc hLR
    have hg2 : (branchInField ((e', a), b) st.constant st.auxiliary).exploration = pinchRun 2 ((e', a), b) g := by rw [hg']; rfl
    have o' : st'.branch.exploration.offspring j = some (re e' ch) := by
      rw [k6, hg2, r2 j, ← hg, h2']; rfl
    have hge : st'.branch.exploration.geometry = st.branch.exploration.geometry := by
      rw [k6, hg2, r3, ← hg, k5]
    have hin : inheritedConstant st' (re e' ch) = inheritedConstant st ch := by
      unfold inheritedConstant
      rw [hge, k3, k4]
      have e1 : st'.branch.parent.disk.2 = st.branch.parent.disk.2 := by rw [k5, k6]; rfl
      have e2 : st'.branch.parent.target = st.branch.parent.target := by rw [k5, k6]; rfl
      dsimp only
      rw [e1, e2]
      rfl
    obtain ⟨S1, S2⟩ := k7.child cL (region_sub ((e, a), b) g (rationalPoint j)) hLR hR
    rw [← hf] at S1
    refine ⟨childLaunch st' (re e' ch) (U (v ++ [j])), rs_snoc.2 ⟨st', _, k1, o', rfl⟩, ?_, hin, ?_, ch.disk.1, pulledDisk 2 e' ch.chart,
      ch.disk.2, boundaryLabel ch.disk.1.2.2 ch.disk.2 (U (v ++ [j])), rfl, ?_, ?_⟩
    · show st'.intoAncestor ∘ ch.chart = _; rw [k2]; rfl
    · show pullAdd dWin ch.chart _ st'.auxiliary = _; rw [k4]; rfl
    · show branchInField (freshMarked (pulledDisk 2 e' ch.chart, ch.disk.2) (U (v ++ [j]))) (inheritedConstant st' (re e' ch))
        (pullAdd dWin ch.chart (fun _ => 0) st'.auxiliary) = _
      rw [hin, k4]
      show branchInField ((pulledDisk 2 e' ch.chart, ch.disk.2), boundaryLabel (pulledDisk 2 e' ch.chart).2.2 ch.disk.2 (U (v ++ [j]))) _ _ = _
      rw [S1.bdy, ← he]; rfl
    · rw [he]
      refine ⟨S1.bdy, S1.off.mono fun z hz hz' => ⟨?_, hz⟩⟩
      exact hz'.1.1

end CriticalFK.P155
