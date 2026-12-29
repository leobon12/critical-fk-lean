import CriticalFK.P495DartRegions

/-! P495: the collar puts precisely the chosen filling inside the unit circle. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P495
open ST1 S03 P84 S48 S09

theorem closedDisc_union : closedDisc =
    (OnePoint.some '' Metric.ball (0 : ℂ) 1) ∪ (OnePoint.some '' Metric.sphere (0 : ℂ) 1) := by
  change OnePoint.some '' Metric.closedBall (0 : ℂ) 1 = _
  rw [← image_union]
  congr 1
  ext z
  change dist z 0 ≤ 1 ↔ dist z 0 < 1 ∨ dist z 0 = 1
  exact le_iff_lt_or_eq

variable {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
  {side : Bool} {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ ST3.Sphere}
  {η : SourceLoop x.1 → ST3.ParametrizedLoop}

theorem collar_noncentral_flag (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {u : ST1.Flag x.1.1} (hu : comp (representative x.1.2.1) u ≠ x.2.1) (p : Triangle) :
    G (flagInclusion _ u p) ∉ OnePoint.some '' Metric.sphere (0 : ℂ) 1 := by
  rw [← hc.2.2.1]
  rintro ⟨z, hz, he⟩
  apply hu
  apply flag_mem_trace_component (representative x.1.2.1)
  rwa [G.injective he] at hz

theorem code_blue_flag (h : CutDarts x t c e) {u : ST1.Flag x.1.1}
    (hu : InCodeSide (x := x) (c := c) e false u) (p : Triangle) :
    flagInclusion _ u p ∈ blueSide (representative x.1.2.1) x.2.1 := by
  obtain ⟨-, bl, hs⟩ := cut_dart_regions h
  exact (blueSide_flags hs (side_facts P70.U3_tutte_of x.1.2.1)).1 u hu p

theorem code_red_flag (h : CutDarts x t c e) {u : ST1.Flag x.1.1}
    (hu : InCodeSide (x := x) (c := c) e true u) (p : Triangle) :
    flagInclusion _ u p ∉ blueSide (representative x.1.2.1) x.2.1 := by
  obtain ⟨-, bl, hs⟩ := cut_dart_regions h
  intro hp
  rcases (blueSide_flags hs (side_facts P70.U3_tutte_of x.1.2.1)).2 u p hp with hA | hL
  · exact hs.ab u hA hu
  · exact hs.bL u hu hL

theorem collar_flag_inside (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {u : ST1.Flag x.1.1} (hu : InCodeSide (x := x) (c := c) e side u) (p : Triangle) :
    G (flagInclusion _ u p) ∈ OnePoint.some '' Metric.ball (0 : ℂ) 1 := by
  have hn := collar_noncentral_flag h hc (code_side_noncentral h side hu) p
  have hb := hc.2.2.2.1
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
  · rw [← hb]
    exact mem_image_of_mem G (code_blue_flag h hu p)
  · have hd : G (flagInclusion _ u p) ∈ closedDisc := by
      by_contra hd
      have hm : G (flagInclusion _ u p) ∈ G '' blueSide (representative x.1.2.1) x.2.1 := by
        rw [hb]; exact hd
      obtain ⟨z, hz, he⟩ := hm
      exact code_red_flag h hu p (G.injective he ▸ hz)
    rw [closedDisc_union] at hd
    exact hd.resolve_right hn

theorem collar_flag_outside (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {u : ST1.Flag x.1.1} (hu : InCodeSide (x := x) (c := c) e (!side) u) (p : Triangle) :
    G (flagInclusion _ u p) ∉ closedDisc := by
  have hn := collar_noncentral_flag h hc (code_side_noncentral h (!side) hu) p
  have hb := hc.2.2.2.1
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
  · intro hd
    rw [closedDisc_union] at hd
    have hm : G (flagInclusion _ u p) ∈ G '' blueSide (representative x.1.2.1) x.2.1 := by
      rw [hb]; exact hd.resolve_right hn
    obtain ⟨z, hz, he⟩ := hm
    exact code_red_flag h hu p (G.injective he ▸ hz)
  · have hm := mem_image_of_mem G (code_blue_flag h hu p)
    rwa [hb] at hm

theorem collar_flag_meets (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {u : ST1.Flag x.1.1} {p : Triangle} (hp : G (flagInclusion _ u p) ∈ closedDisc) :
    InCodeSide (x := x) (c := c) e side u ∨ comp (representative x.1.2.1) u = x.2.1 := by
  obtain ⟨-, bl, hs⟩ := cut_dart_regions h
  rcases hs.cover u with hu | hu | hu
  · cases side
    · exact Or.inl hu
    · exact (collar_flag_outside h hc hu p hp).elim
  · cases side
    · exact (collar_flag_outside h hc hu p hp).elim
    · exact Or.inl hu
  · exact Or.inr hu

theorem collar_trace_inside (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {u : ST1.Flag x.1.1} (hu : InCodeSide (x := x) (c := c) e side u) :
    G '' P191.sourceTrace x.1 (comp (representative x.1.2.1) u) ⊆
      OnePoint.some '' Metric.ball (0 : ℂ) 1 := by
  rintro _ ⟨_, ⟨v, hv, s, rfl⟩, rfl⟩
  exact collar_flag_inside h hc ((code_side_component h side hv).mpr hu) _

theorem collar_trace_flag (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {i : SourceLoop x.1} (hi : i ≠ x.2.1) (hsub : G '' P191.sourceTrace x.1 i ⊆ closedDisc) :
    ∃ u, comp (representative x.1.2.1) u = i ∧ InCodeSide (x := x) (c := c) e side u := by
  let u := i.out
  have hu : comp (representative x.1.2.1) u = i := Quot.out_eq i
  have hm : G (flagInclusion _ u (segmentPoint _ u 0)) ∈ closedDisc :=
    hsub ⟨_, ⟨u, hu, 0, rfl⟩, rfl⟩
  exact ⟨u, hu, (collar_flag_meets h hc hm).resolve_right (fun he => hi (hu.symm.trans he))⟩

#print axioms collar_flag_inside
#print axioms collar_trace_flag
end CriticalFK.P495
