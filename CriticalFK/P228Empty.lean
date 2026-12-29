import CriticalFK.P228Interval
import CriticalFK.S10DefsCapture

/-! U6.birthAttachments, returns: "no inherited length" (S11) and "no inherited open arc"
(S10) are the same for every child of a good critical cut. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07 S11

variable {p : CutSample} {z : ℝ × ℝ}

/-- Up to finitely many points, every circle point on the boundary of a child has a
radial collar in it. -/
theorem boundary_targets (hS : Start p z) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    ∃ F : Set ℂ, F.Finite ∧ ∀ y ∈ S04.boundaryCircle,
      y ∈ c.image '' Icc 0 c.perimeter → y ∉ F → y ∈ originalTargets c := by
  have hg := hS.toGood
  have P := hS.parent
  by_cases hpos : c.positive = true
  · refine ⟨∅, finite_empty, fun y hy hyi _ => ?_⟩
    exact absurd ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
      (disjoint_left.1 ((hg.jumps k c hk).2 hpos) hyi)
  have hneg : c.positive = false := by simpa using hpos
  set v := branchPath (cutReadout 2 p) with hv
  obtain ⟨a, -, hj, hper, hp, hc⟩ := jump_child hg.matched hk
  have hJ := (hg.jumps k c hk).1
  set post := sidePath v a c.time
  have hpost : 0 < post := P142.sidePath_pos hg.regular hj.2.1
  let pnt : ℝ → ℂ := fun h => (parentComponent p.1).point (toBool a) h
  let L : Set ℝ := {h | h ∈ Ioo post (coordinate a z) ∧ h < post + c.perimeter ∧
    Untouched v a c.time (coordinate a z) h}
  have hLimg : ∀ h ∈ L, c.image (h - post) = pnt h := fun h hh =>
    (image_eq_point_iff hS hk hneg hj hper hp hc (q := h - post)
      ⟨by linarith [hh.1.1], by linarith [hh.2.1]⟩ ⟨by linarith [hh.1.1], hh.1.2⟩).2
      ⟨rfl, by ring, hh.2.2⟩
  have hLcl : ∀ h ∈ L, ∀ h' ∈ Ioc post h, h' ∈ L := fun h hh h' hh' =>
    ⟨⟨hh'.1, hh'.2.trans_lt hh.1.2⟩, hh'.2.trans_lt hh.2.1, hh.2.2.mono hS hh'.2 hh.1.2⟩
  have hbd : BddAbove L := ⟨coordinate a z, fun h hh => hh.1.2.le⟩
  refine ⟨{c.image 0, p.1.1.2, p.1.2, pnt (sSup L)}, toFinite _, fun y hy hyi hne => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  obtain ⟨q, hq, e⟩ := hyi
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun h => hne.1 (by rw [← e, ← h])
  have q1 : q < c.perimeter := lt_of_le_of_ne hq.2 fun h => hne.1 (by rw [← e, h, hJ.2.2.1])
  obtain ⟨a', h, hh, e'⟩ := P.exists_height hy hne.2.1 hne.2.2.1
  obtain ⟨rfl, e2, hU⟩ := (image_eq_point_iff hS hk hneg hj hper hp hc ⟨q0, q1⟩ hh).1 (e.trans e'.symm)
  have e2' : h = post + q := e2
  have hhL : h ∈ L := ⟨⟨by linarith, hh.2⟩, by linarith, hU⟩
  have hlt : h < sSup L := lt_of_le_of_ne (le_csSup hbd hhL) fun h' => hne.2.2.2 (by
    rw [← h']; exact e'.symm)
  obtain ⟨m, hm, hhm⟩ := exists_lt_of_lt_csSup ⟨h, hhL⟩ hlt
  obtain ⟨hC, -⟩ := child_spec hg hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  refine ⟨hy, ?_⟩
  rw [← e]
  refine collar_of_arc (P149.noncollapsed_cht hnc).uo (P149.offspring_inside_parent hk hnc).1
    (η := min q (m - h)) hJ.2.1 hJ.2.2.2 hJ.2.2.1 (closure_child hg hk) ⟨q0, q1⟩
    (lt_min q0 (by linarith)) ?_
  intro q' _ hq'
  obtain ⟨g1, g2⟩ := abs_lt.1 hq'
  have m1 := min_le_left q (m - h)
  have m2 := min_le_right q (m - h)
  have := hLimg _ (hLcl m hm (post + q') ⟨by linarith, by linarith⟩)
  rw [add_sub_cancel_left] at this
  rw [this]; exact P.point_mem a' _

lemma frontier_child (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) {y : ℂ} (hy : y ∈ S04.boundaryCircle) :
    y ∈ frontier (c.chart '' IGBlueprint.D) ↔ y ∈ c.image '' Icc 0 c.perimeter := by
  obtain ⟨hC, -⟩ := child_spec hg hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  have ho : IsOpen (c.chart '' IGBlueprint.D) := (P149.noncollapsed_cht hnc).uo
  have hn : y ∉ c.chart '' IGBlueprint.D := fun h => by
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 ((P149.offspring_inside_parent hk hnc).1 h)
    rw [show ‖y‖ = 1 from hy] at this; exact lt_irrefl _ this
  rw [frontier, ho.interior_eq, closure_child hg hk]
  exact ⟨fun h => h.1.resolve_left hn, fun h => ⟨.inr h, hn⟩⟩

/-- An open arc in the turns from x is a relatively open piece of the circle. -/
lemma arc_open {x : ℂ} (hx : x ∈ S04.boundaryCircle) {α β t : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (ht : t ∈ Ioo α β) {O : Set ℂ} (hO : IsOpen O) (hm : S04.circleFrom x t ∈ O) :
    ∃ O' ⊆ O, IsOpen O' ∧ S04.circleFrom x t ∈ O' ∧
      ∀ y ∈ O' ∩ S04.boundaryCircle, y ≠ x → S04.turn x y ∈ Ioo α β := by
  have ht01 : t ∈ Ico (0 : ℝ) 1 := ⟨hα.trans ht.1.le, ht.2.trans_le hβ⟩
  have e := P91.turn_circleFrom hx ht01
  have hw : S04.circleFrom x t ∈ S04.boundaryCircle := by
    change ‖x * _‖ = 1
    rw [norm_mul, show ‖x‖ = 1 from hx, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hne : S04.circleFrom x t ≠ x := by
    intro h
    have h1 : S04.turn x x = 0 := by simp [S04.turn, div_self (P91.circle_ne hx)]
    rw [h, h1] at e; linarith [ht.1]
  obtain ⟨u, hu, hu'⟩ := (continuousOn_iff'.1 (continuousOn_turn hx)) (Ioo α β) isOpen_Ioo
  have hin : S04.circleFrom x t ∈ u :=
    ((Set.ext_iff.1 hu' _).1 ⟨by rw [mem_preimage, e]; exact ht, hw, hne⟩).1
  refine ⟨O ∩ u, inter_subset_left, hO.inter hu, ⟨hm, hin⟩, fun y hy hyx => ?_⟩
  exact ((Set.ext_iff.1 hu' _).2 ⟨hy.1.2, hy.2, hyx⟩).1

/-- **No inherited length is the same as no inherited open arc.** -/
theorem null_iff_empty (hS : Start p z) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) :
    (cutReadout 2 p).parent.boundary (S11.originalTargets c) = 0 ↔
      S10.originalTargets p.1.1.2 (S10.childDomain c) = ∅ := by
  have hg := hS.toGood
  have P := hS.parent
  set ν : Measure ℂ := ((p.1.1.1.2.2 : FiniteMeasure ℂ) : Measure ℂ)
  change ν (S11.originalTargets c) = 0 ↔ _
  have hna : ∀ y, ν {y} = 0 := P.length.2.2.1
  have hfull : ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → 0 < ν O :=
    P.length.2.2.2
  have hcirc : ν S04.boundaryCircleᶜ = 0 := P.length.1
  have hx := P.source
  have hmem : ∀ t, S04.circleFrom p.1.1.2 t ∈ S04.boundaryCircle := fun t => by
    change ‖p.1.1.2 * _‖ = 1
    rw [norm_mul, show ‖p.1.1.2‖ = 1 from hx, Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · intro h0
    by_contra hne
    obtain ⟨w, α, β, hα, hαβ, hβ, ⟨t, ht, rfl⟩, hsub⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨F, hF, hFt⟩ := boundary_targets hS hk
    obtain ⟨O, -, hO, hmO, hOt⟩ := arc_open hx hα hβ ht isOpen_univ (mem_univ _)
    refine (hfull O hO ⟨_, hmO, hmem t⟩).ne' ?_
    refine measure_mono_null (t := S11.originalTargets c ∪ (F ∪ {p.1.1.2}) ∪ S04.boundaryCircleᶜ)
      (fun y hy => ?_) (measure_union_null (measure_union_null h0
        (fin_null hna (hF.union (finite_singleton _)))) hcirc)
    by_cases hyc : y ∈ S04.boundaryCircle
    · by_cases hyF : y ∈ F ∪ {p.1.1.2}
      · exact .inl (.inr hyF)
      · simp only [mem_union, mem_singleton_iff, not_or] at hyF
        have h1 := hOt y ⟨hy, hyc⟩ hyF.2
        have h2 := hsub ⟨_, h1, P91.circleFrom_turn hx hyc⟩
        exact .inl (.inl (hFt y hyc ((frontier_child hg hk hyc).1 h2) hyF.1))
    · exact .inr hyc
  · intro he
    by_contra h0
    obtain ⟨I, -, -, hlt, hae, -⟩ := exists_interval hS hk (pos_iff_ne_zero.2 h0)
    have h1 := P91.turn_mem p.1.1.2 I.left
    have h2 := P91.turn_mem p.1.1.2 I.right
    obtain ⟨t, ht⟩ := exists_between hlt
    have hmem' : S04.circleFrom p.1.1.2 t ∈ S10.originalTargets p.1.1.2 (S10.childDomain c) := by
      refine ⟨_, _, h1.1, hlt, h2.2.le, ⟨t, ht, rfl⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [← isClosed_frontier.closure_eq, mem_closure_iff]
      intro O hO hsO
      obtain ⟨O', hO', hOo, hsO', hturn⟩ := arc_open hx h1.1 h2.2.le hs hO hsO
      by_contra hem
      refine (hfull O' hOo ⟨_, hsO', hmem s⟩).ne' ?_
      have hbad : ν {y | ¬ (y ∈ S11.originalTargets c ↔ y ∈ inheritedTargets
          (S04.turn (cutReadout 2 p).parent.source) (some I))} = 0 := by
        exact ae_iff.1 hae
      refine measure_mono_null (t := {y | ¬ (y ∈ S11.originalTargets c ↔ y ∈ inheritedTargets
          (S04.turn (cutReadout 2 p).parent.source) (some I))} ∪ {p.1.1.2} ∪ S04.boundaryCircleᶜ)
        (fun y hy => ?_) (measure_union_null (measure_union_null hbad (hna _)) hcirc)
      by_cases hyc : y ∈ S04.boundaryCircle
      · by_cases hyx : y = p.1.1.2
        · exact .inl (.inr hyx)
        · refine .inl (.inl fun hiff => hem ⟨y, hO' hy, ?_⟩)
          have hyo := hiff.2 (hturn y ⟨hy, hyc⟩ hyx)
          exact (frontier_child hg hk hyc).2 (target_closure hg hk hyo)
      · exact .inr hyc
    rw [he] at hmem'; exact hmem'

/-- A child whose closure is in the open parent inherits nothing. -/
theorem inside_no_targets (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c)
    (h : closure (S10.childDomain c) ⊆ IGBlueprint.D) : S11.originalTargets c = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨q, hq, e⟩ := target_closure hg hk hy
  have h1 : y ∈ closure (c.chart '' IGBlueprint.D) := by
    rw [closure_child hg hk]; exact .inr ⟨q, hq, e⟩
  have : ‖y‖ < 1 := mem_ball_zero_iff.1 (h h1)
  rw [show ‖y‖ = 1 from hy.1] at this; exact lt_irrefl _ this

end CriticalFK.P228
