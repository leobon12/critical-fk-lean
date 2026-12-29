import CriticalFK.P228Original
import CriticalFK.P228Arc
import CriticalFK.S11DefsReadouts

/-! U6.birthAttachments, geometry: the original targets of a child form one open interval
modulo length-null ends, whenever they have positive length. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07 S11

variable {p : CutSample} {z : ℝ × ℝ}

lemma fin_null {ν : Measure ℂ} (h : ∀ y, ν {y} = 0) {S : Set ℂ} (hS : S.Finite) : ν S = 0 := by
  rw [← biUnion_of_singleton S]
  exact (measure_biUnion_null_iff hS.countable).2 fun y _ => h y

/-- A radial collar puts the point in the closure of the child, but not in the child. -/
lemma target_closure (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) {y : ℂ} (hy : y ∈ originalTargets c) :
    ∃ q ∈ Icc 0 c.perimeter, c.image q = y := by
  obtain ⟨hC, -⟩ := child_spec hg hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  obtain ⟨hyc, ε, hε, hr⟩ := hy
  have hcl : y ∈ closure (c.chart '' IGBlueprint.D) := by
    have hlim : Tendsto (fun r : ℝ => (r : ℂ) * y) (𝓝[<] 1) (𝓝 y) := by
      have : Continuous fun r : ℝ => (r : ℂ) * y := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using h
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith : 1 - ε < 1))] with r h
    exact hr r h
  rw [closure_child hg hk] at hcl
  rcases hcl with h | h
  · have h1 := (P149.offspring_inside_parent hk hnc).1 h
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 h1
    rw [show ‖y‖ = 1 from hyc] at this; exact absurd this (lt_irrefl _)
  · exact h

/-- A positive child has no original targets. -/
theorem positive_no_targets (hg : Good p) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) (hpos : c.positive = true) :
    originalTargets c = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨q, hq, e⟩ := target_closure hg hk hy
  refine disjoint_left.1 ((hg.jumps k c hk).2 hpos) ⟨q, hq, e⟩ ?_
  exact ⟨y, mem_sphere_zero_iff_norm.2 hy.1, rfl⟩

/-- **The original targets of a child are one open interval modulo null ends.** -/
theorem exists_interval (hS : Start p z) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c)
    (h0 : 0 < (cutReadout 2 p).parent.boundary (originalTargets c)) :
    ∃ I, InheritedIntervalSpec (cutReadout 2 p) c I := by
  have hg := hS.toGood
  have P := hS.parent
  set v := branchPath (cutReadout 2 p) with hv
  set ν : Measure ℂ := ((p.1.1.1.2.2 : FiniteMeasure ℂ) : Measure ℂ)
  change 0 < ν (originalTargets c) at h0
  have hneg : c.positive = false := by
    by_contra h
    rw [positive_no_targets hg hk (by simpa using h), measure_empty] at h0
    exact lt_irrefl _ h0
  obtain ⟨a, -, hj, hper, hp, hc⟩ := jump_child hg.matched hk
  have hn : sideJump v a c.time < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) hj.2.2
    rw [hp.2 h'] at hneg; exact absurd hneg (by simp)
  have hJ := (hg.jumps k c hk).1
  set post := sidePath v a c.time
  have hpost : 0 < post := P142.sidePath_pos hg.regular hj.2.1
  have hzc := P.coordinate_lt a
  let pnt : ℝ → ℂ := fun h => (parentComponent p.1).point (toBool a) h
  -- the untouched heights below the aperture
  let L : Set ℝ := {h | h ∈ Ioo post (coordinate a z) ∧ h < post + c.perimeter ∧
    Untouched v a c.time (coordinate a z) h}
  have hLimg : ∀ h ∈ L, c.image (h - post) = pnt h := fun h hh =>
    (image_eq_point_iff hS hk hneg hj hper hp hc (q := h - post)
      ⟨by linarith [hh.1.1], by linarith [hh.2.1]⟩ ⟨by linarith [hh.1.1], hh.1.2⟩).2
      ⟨rfl, by ring, hh.2.2⟩
  have hLcl : ∀ h ∈ L, ∀ h' ∈ Ioc post h, h' ∈ L := fun h hh h' hh' =>
    ⟨⟨hh'.1, hh'.2.trans_lt hh.1.2⟩, hh'.2.trans_lt hh.2.1, hh.2.2.mono hS hh'.2 hh.1.2⟩
  -- original targets are untouched points, up to three points
  have hcover : ∀ y ∈ originalTargets c, y ∉ ({c.image 0, p.1.1.2, p.1.2} : Set ℂ) →
      ∃ h ∈ L, y = pnt h := by
    intro y hy hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    obtain ⟨q, hq, e⟩ := target_closure hg hk hy
    have q0 : 0 < q := lt_of_le_of_ne hq.1 fun h => hne.1 (by rw [← e, ← h])
    have q1 : q < c.perimeter := lt_of_le_of_ne hq.2 fun h => hne.1 (by rw [← e, h, hJ.2.2.1])
    obtain ⟨a', h, hh, e'⟩ := P.exists_height hy.1 hne.2.1 hne.2.2
    obtain ⟨rfl, e2, hU⟩ := (image_eq_point_iff hS hk hneg hj hper hp hc ⟨q0, q1⟩ hh).1 (e.trans e'.symm)
    have e2' : h = post + q := e2
    exact ⟨h, ⟨⟨by linarith, hh.2⟩, by linarith, hU⟩, e'.symm⟩
  have hna : ∀ y, ν {y} = 0 := P.length.2.2.1
  have hLne : L.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    refine h0.ne' (measure_mono_null (t := {c.image 0, p.1.1.2, p.1.2}) (fun y hy => ?_) ?_)
    · by_contra hne
      obtain ⟨h, hh, _⟩ := hcover y hy hne
      rw [hem] at hh; exact hh
    · exact fin_null hna (Set.toFinite _)
  have hbd : BddAbove L := ⟨coordinate a z, fun h hh => hh.1.2.le⟩
  set M := sSup L
  obtain ⟨h1, hh1⟩ := hLne
  have hpM : post < M := hh1.1.1.trans_le (le_csSup hbd hh1)
  have hin : ∀ h ∈ Ioo post M, h ∈ L := fun h hh => by
    obtain ⟨h', hh', hlt⟩ := exists_lt_of_lt_csSup ⟨h1, hh1⟩ hh.2
    exact hLcl h' hh' h ⟨hh.1, hlt.le⟩
  have hMz : M < coordinate a z := by
    refine lt_of_le_of_ne (csSup_le ⟨h1, hh1⟩ fun h hh => hh.1.2.le) fun e => ?_
    have hz' : post < coordinate a z := hh1.1.1.trans hh1.1.2
    exact not_untouched_top hS hj.1 hj.2.1 hz' hpost fun h hh => (hin h (e ▸ hh)).2.2
  have hIoo : Icc post M ⊆ Ioo 0 (coordinate a z) := fun h hh =>
    ⟨hpost.trans_le hh.1, hh.2.trans_lt hMz⟩
  obtain ⟨l, r, hlr, hturn, hcar⟩ := arc_interval P.source (f := pnt) hpM (P.point_cont a).continuousOn
    (fun h _ => P.point_mem a h) (fun h hh => P.point_ne_source a (hIoo hh))
    ((P.point_inj a).mono (show Icc post M ⊆ Ioo 0 (z.1 + z.2) from
      fun h hh => ⟨(hIoo hh).1, (hIoo hh).2.trans hzc⟩))
  -- each inner point has a radial collar
  obtain ⟨hC, -⟩ := child_spec hg hk
  have hnc : Noncollapsed c.chart := ⟨hC.cont, hC.diff, hC.bij.injOn⟩
  have hcollar : ∀ h ∈ Ioo post M, pnt h ∈ originalTargets c := by
    intro h hh
    refine ⟨P.point_mem a h, ?_⟩
    have hL := hin h hh
    rw [← hLimg h hL]
    refine collar_of_arc (P149.noncollapsed_cht hnc).uo (P149.offspring_inside_parent hk hnc).1
      (η := min (h - post) (M - h)) hJ.2.1 hJ.2.2.2 hJ.2.2.1 (closure_child hg hk)
      ⟨by linarith [hh.1], by linarith [hL.2.1]⟩ (lt_min (by linarith [hh.1]) (by linarith [hh.2])) ?_
    intro q' _ hq'
    obtain ⟨g1, g2⟩ := abs_lt.1 hq'
    have m1 := min_le_left (h - post) (M - h)
    have m2 := min_le_right (h - post) (M - h)
    have hL' := hin (post + q') ⟨by linarith, by linarith⟩
    have := hLimg _ hL'
    rw [add_sub_cancel_left] at this
    rw [this]; exact P.point_mem a _
  have hl : l ∈ S04.boundaryCircle ∧ r ∈ S04.boundaryCircle := by
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨P.point_mem a _, P.point_mem a _⟩
  refine ⟨⟨l, r⟩, hl.1, hl.2, hturn, ?_, fin_null hna (Set.toFinite _)⟩
  have h1 : ∀ᵐ y ∂ν, y ∈ S04.boundaryCircle := P.length.1
  have h2 : ∀ᵐ y ∂ν, y ∉ ({c.image 0, p.1.1.2, p.1.2, pnt M} : Set ℂ) :=
    measure_eq_zero_iff_ae_notMem.1 (fin_null hna (Set.toFinite _))
  change ∀ᵐ y ∂ν, _
  filter_upwards [h1, h2] with y hy hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  change y ∈ originalTargets c ↔ (S04.turn p.1.1.2 l < S04.turn p.1.1.2 y ∧
    S04.turn p.1.1.2 y < S04.turn p.1.1.2 r)
  rw [hcar y hy]
  constructor
  · intro ht
    obtain ⟨h, hh, e⟩ := hcover y ht (by simp [hne.1, hne.2.1, hne.2.2.1])
    refine ⟨h, ⟨hh.1.1, lt_of_le_of_ne (le_csSup hbd hh) fun h' => hne.2.2.2 ?_⟩, e⟩
    rw [e, h']
  · rintro ⟨h, hh, rfl⟩
    exact hcollar h hh

/-- The whole statement on one good sample. -/
theorem geometry_of_start (hS : Start p z) :
    let b := cutReadout 2 p
    ∀ k ch, b.exploration.offspring k = some ch →
      b.exploration.geometry.trunk ch.time = ch.root ∧
      (ch.positive = true → ∀ t < ch.time,
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (ch.positive = false → ∀ t > ch.time, (t : ℝ≥0∞) < b.exploration.lifetime →
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (0 < b.parent.boundary (originalTargets ch) →
        ∃ I, inheritedInterval b ch = some I ∧ InheritedIntervalSpec b ch I) := by
  intro b k ch hk
  obtain ⟨h1, h2, h3⟩ := root_and_avoid hS.toGood hk
  refine ⟨h1, h2, h3, fun h0 => ?_⟩
  have hI := exists_interval hS hk h0
  exact ⟨hI.choose, by rw [inheritedInterval, ite_eq_right h0.ne', dite_eq_left hI], hI.choose_spec⟩

end CriticalFK.P228
