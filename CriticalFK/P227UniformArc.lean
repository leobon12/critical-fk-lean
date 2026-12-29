import CriticalFK.P222Local
import IGBlueprint.Lib.N3_2Subcurve
import IGBlueprint.Lib.N12_2FinViwMat
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N64_5FinLap

/-! Markers for passages along one arc, in both directions. The passage is a curve of
its own; nothing is known of the way on which it came. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227

/-- A simple curve on a simple arc is a part of the arc, perhaps run backwards. -/
theorem sub_arc {c g : Curve} (hc : c.Simple) (hg : g.Simple) (h : c.trace ⊆ g.trace) :
    ∃ x ∈ unitInterval, ∃ y ∈ unitInterval, x ≠ y ∧ c = g.part x y ∧ g.run x = c.start ∧
      g.run y = c.finish := by
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx, ex⟩ := h (mem_image_of_mem c.run m0)
  obtain ⟨y, hy, ey⟩ := h (mem_image_of_mem c.run m1)
  have key : ∀ {d : Curve} {x y : ℝ}, d.Simple → d.trace ⊆ g.trace → x ∈ unitInterval →
      y ∈ unitInterval → x ≤ y → g.run x = d.start → g.run y = d.finish → d = g.part x y := by
    intro d x y hd hdg hx hy hxy ex ey
    have h1 := N3_2.between_simple hg hd hdg ⟨ex ▸ mem_image_of_mem _ hx,
      ey ▸ mem_image_of_mem _ hy, by
        rw [← ex, ← ey, P222.firstTime_run hg hx, P222.firstTime_run hg hy]; exact hxy⟩
    rw [Curve.between, ← ex, ← ey, P222.firstTime_run hg hx, P222.firstTime_run hg hy] at h1
    exact h1.symm
  have hne : x ≠ y := by
    rintro rfl
    exact zero_ne_one (hc m0 m1 (ex.symm.trans ey))
  refine ⟨x, hx, y, hy, hne, ?_, ex, ey⟩
  rcases le_total x y with hxy | hxy
  · exact key hc h hx hy hxy ex ey
  · obtain ⟨r1, r2, r3, r4⟩ := N64_5Fin.rev_facts hc
    have h1 := key r1 (r2.trans_subset h) hy hx hxy (ey.trans r3.symm) (ex.trans r4.symm)
    rw [← N14_1.rev_rev_curve c, h1, N12_2Fin.rev_part]

theorem interior_rev {D : Set Sph} {a : Curve} (h : S11.IsInteriorMarker D a) :
    S11.IsInteriorMarker D a.rev := by
  obtain ⟨r1, r2, -, -⟩ := N64_5Fin.rev_facts h.1
  refine ⟨r1, ?_, r2.trans_subset h.2.2⟩
  show a.rev.trace.Nontrivial
  rw [r2]; exact h.2.1

theorem rev_facts {c : Curve} (hc : c.Simple) : c.rev.Simple ∧ c.rev.trace = c.trace :=
  ⟨(N64_5Fin.rev_facts hc).1, (N64_5Fin.rev_facts hc).2.1⟩

/-- An arc which lies strictly inside a passage is traversed by it, in one of the two
directions. -/
theorem marker_in {c a : Curve} (hc : c.Simple) (ha : a.Simple) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (h : a.trace ⊆ c.run '' Ioo s t) : S11.Traverses c a s t ∨ S11.Traverses c a.rev s t := by
  have hI : Ioo s t ⊆ unitInterval := fun r hr => ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩
  obtain ⟨x, hx, y, hy, hne, e, ex, ey⟩ := sub_arc ha hc (h.trans (image_mono hI))
  have h1 : x ∈ Ioo s t := by
    obtain ⟨r, hr, hre⟩ := h (mem_image_of_mem a.run ⟨le_rfl, zero_le_one⟩)
    rwa [← hc (hI hr) hx (hre.trans ex.symm)]
  have h2 : y ∈ Ioo s t := by
    obtain ⟨r, hr, hre⟩ := h (mem_image_of_mem a.run ⟨zero_le_one, le_rfl⟩)
    rwa [← hc (hI hr) hy (hre.trans ey.symm)]
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · exact Or.inl ⟨x, y, h1.1, hxy, h2.2, e.symm⟩
  · exact Or.inr ⟨y, x, h2.1, hxy, h1.2, by rw [e, N12_2Fin.rev_part]⟩

/-- The trace of a part, run in either direction. -/
theorem trace_part_or {g : Curve} (hg : g.Simple) {x y : ℝ} (hx : x ∈ unitInterval)
    (hy : y ∈ unitInterval) (hne : x ≠ y) : (g.part x y).trace = g.run '' Icc (min x y) (max x y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, N15_1.trace_part g hx.1 h.le hy.2]
  · rw [min_eq_right h.le, max_eq_left h.le, ← N12_2Fin.rev_part,
      (rev_facts (N4_5B.simple_part hg hy.1 h hx.2)).2, N15_1.trace_part g hy.1 h.le hx.2]

/-- **One arc**: the markers for the passages from A to B along g, closed under reversal. -/
theorem arc_markers {D A B : Set Sph} (hD : IsOpen D) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {g : Curve} (hg : g.Simple)
    (hi : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Ioo s t, g.run r ∈ D) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker D a) ∧
      ∀ (c : Curve) (s t : ℝ), c.Simple → 0 ≤ s → s < t → t ≤ 1 → c.run '' Icc s t ⊆ g.trace →
        c.run s ∈ A → c.run t ∈ B → ∃ a ∈ M, S11.Traverses c a s t := by
  obtain ⟨M, hM, hMt⟩ := P222.markers_on_one_curve hD hA hB hAB hg hi
  refine ⟨M ++ M.map Curve.rev, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hM a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact interior_rev (hM b hb)
  intro c s t hc hs hst ht hcg h0 h1
  have hp := N4_5B.simple_part hc hs hst ht
  have htr := N15_1.trace_part c hs hst.le ht
  obtain ⟨x, hx, y, hy, hne, e, ex, ey⟩ := sub_arc hp hg (htr.trans_subset hcg)
  rw [N31_6.start_part] at ex
  rw [N31_6.finish_part] at ey
  obtain ⟨a, ha, u, v, h2, h3, h4, h5⟩ := hMt (min x y) (max x y) (le_min hx.1 hy.1)
    (min_lt_max.2 hne) (max_le hx.2 hy.2) (by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le, ex, ey]; exact Or.inl ⟨h0, h1⟩
      · rw [min_eq_right h.le, max_eq_left h.le, ex, ey]; exact Or.inr ⟨h0, h1⟩)
  have hl : 0 ≤ min x y := le_min hx.1 hy.1
  have hm : max x y ≤ 1 := max_le hx.2 hy.2
  have ha' : a.trace ⊆ c.run '' Ioo s t := by
    rw [← h5, N15_1.trace_part g (hl.trans h2.le) h3.le (h4.le.trans hm)]
    rintro _ ⟨w, hw, rfl⟩
    have w1 : min x y < w := h2.trans_le hw.1
    have w2 : w < max x y := hw.2.trans_lt h4
    have wI : w ∈ unitInterval := ⟨hl.trans w1.le, w2.le.trans hm⟩
    have h6 : g.run w ∈ (c.part s t).trace := by
      rw [e, trace_part_or hg hx hy hne]; exact mem_image_of_mem _ ⟨w1.le, w2.le⟩
    rw [htr] at h6
    obtain ⟨r, hr, hre⟩ := h6
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hre⟩
    · rintro rfl
      have := hg hx wI (ex.trans hre)
      subst this
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le] at w1; exact lt_irrefl _ w1
      · rw [max_eq_left h.le] at w2; exact lt_irrefl _ w2
    · rintro rfl
      have := hg hy wI (ey.trans hre)
      subst this
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le] at w2; exact lt_irrefl _ w2
      · rw [min_eq_right h.le] at w1; exact lt_irrefl _ w1
  rcases marker_in hc (hM a ha).1 hs ht ha' with h | h
  · exact ⟨a, List.mem_append.2 (Or.inl ha), h⟩
  · exact ⟨a.rev, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨a, ha, rfl⟩)), h⟩

theorem traverses_mono {c a : Curve} {s t s' t' : ℝ} (hs : s' ≤ s) (ht : t ≤ t')
    (h : S11.Traverses c a s t) : S11.Traverses c a s' t' := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  exact ⟨u, v, hs.trans_lt h1, h2, h3.trans_le ht, h4⟩

/-- **A whole crosscut**: its middle third, in both directions. -/
theorem whole_marker {D : Set Sph} (hD : IsOpen D) {g : Curve} (hg : Crosscut D g) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker D a) ∧
      ∀ (c : Curve) (s t : ℝ), c.Simple → 0 ≤ s → s < t → t ≤ 1 → c.run '' Icc s t ⊆ g.trace →
        c.run s ∈ frontier D → c.run t ∈ frontier D → ∃ a ∈ M, S11.Traverses c a s t := by
  have h3 : (1 / 3 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h4 : (2 / 3 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have ho : g.run '' Ioo 0 1 ⊆ D := hg.2.1
  have hmt : (g.part (1 / 3) (2 / 3)).trace ⊆ D := by
    rw [N15_1.trace_part _ (by norm_num) (by norm_num) (by norm_num)]
    rintro _ ⟨r, hr, rfl⟩
    exact ho (mem_image_of_mem _ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have m1 : S11.IsInteriorMarker D (g.part (1 / 3) (2 / 3)) := by
    refine ⟨N4_5B.simple_part hg.1 (by norm_num) (by norm_num) (by norm_num), ?_, hmt⟩
    show (g.part (1 / 3) (2 / 3)).trace.Nontrivial
    rw [N15_1.trace_part _ (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨_, mem_image_of_mem _ ⟨le_rfl, by norm_num⟩, _, mem_image_of_mem _ ⟨by norm_num, le_rfl⟩,
      fun e => by have := hg.1 h3 h4 e; norm_num at this⟩
  refine ⟨[g.part (1 / 3) (2 / 3), (g.part (1 / 3) (2 / 3)).rev], fun a ha => ?_,
    fun c s t hc hs hst ht hcg h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact m1
    · exact interior_rev m1
  have htr := N15_1.trace_part c hs hst.le ht
  obtain ⟨x, hx, y, hy, hne, e, ex, ey⟩ :=
    sub_arc (N4_5B.simple_part hc hs hst ht) hg.1 (htr.trans_subset hcg)
  rw [N31_6.start_part] at ex
  rw [N31_6.finish_part] at ey
  have ends : ∀ w ∈ unitInterval, g.run w ∈ frontier D → w = 0 ∨ w = 1 := by
    intro w hw hf
    by_contra hh
    push Not at hh
    have : g.run w ∈ D := ho (mem_image_of_mem _
      ⟨lt_of_le_of_ne hw.1 hh.1.symm, lt_of_le_of_ne hw.2 hh.2⟩)
    rw [hD.frontier_eq] at hf
    exact hf.2 this
  have hall : g.trace ⊆ c.run '' Icc s t := by
    rw [← htr, e, trace_part_or hg.1 hx hy hne]
    refine image_mono fun r hr => ?_
    rcases ends x hx (ex ▸ h0) with rfl | rfl <;> rcases ends y hy (ey ▸ h1) with rfl | rfl
    · exact absurd rfl hne
    · rw [min_eq_left zero_le_one, max_eq_right zero_le_one]; exact hr
    · rw [min_eq_right zero_le_one, max_eq_left zero_le_one]; exact hr
    · exact absurd rfl hne
  have hin : (g.part (1 / 3) (2 / 3)).trace ⊆ c.run '' Ioo s t := by
    intro z hz
    have hz' : z ∈ g.trace := by
      rw [N15_1.trace_part _ (by norm_num) (by norm_num) (by norm_num)] at hz
      exact image_mono (Icc_subset_Icc h3.1 h4.2) hz
    obtain ⟨r, hr, rfl⟩ := hall hz'
    have hzD := hmt hz
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, rfl⟩
    · rintro rfl; rw [hD.frontier_eq] at h0; exact h0.2 hzD
    · rintro rfl; rw [hD.frontier_eq] at h1; exact h1.2 hzD
  rcases marker_in hc m1.1 hs ht hin with h | h
  · exact ⟨_, List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.arc_markers
#print axioms CriticalFK.P227.whole_marker
