import CriticalFK.P227SlotDisc
import CriticalFK.P227NearReadout

/-! P227: the fan of one slot on the sphere: the paths in the disk are moved by the chart of the caller. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {e : CallerEndpoints} {h : Fld dWin} {F : SphereMap} {back : Sph → ℂ}

/-- The clock of the image of a curve. -/
theorem map_clock (hF : CallerMap F) {c : Curve} (hc : c.trace ⊆ closure disc) (hs : c.Simple) :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ unitInterval ∧ (∀ u ∈ unitInterval, Φ u ∈ unitInterval) ∧ (∀ t ∈ unitInterval, ∃ u ∈ unitInterval, Φ u = t) ∧
      Φ 0 = 0 ∧ Φ 1 = 1 ∧ (∀ u ∈ unitInterval, (c.map F).run (Φ u) = F (c.run u)) ∧
      (∀ u ∈ unitInterval, (c.part 0 u).map F = (c.map F).part 0 (Φ u)) := by
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : ¬ c.trace.Subsingleton := fun hh => zero_ne_one (α := ℝ) (hs m0 m1 (hh (mem_image_of_mem _ m0) (mem_image_of_mem _ m1)))
  obtain ⟨h1, -, h2, h3, h4, h5, h6⟩ := N5_4.mapped_prefix_clock compact_cdisc hc hF.cont hF.inj hne
  set p := N17_2Chart.comp F c.rep hF.cont (fun u => hc (N17_2Chart.rep_mem_trace c u))
  let Φ : ℝ → ℝ := fun r => (N4_3Rep.Phi p (projIcc 0 1 zero_le_one r) : ℝ)
  have hΦ : ∀ (r : ℝ) (hr : r ∈ unitInterval), Φ r = N4_3Rep.Phi p ⟨r, hr⟩ := fun r hr => by simp only [Φ, projIcc_of_mem _ hr]
  refine ⟨Φ, fun a ha b hb hab => ?_, fun u hu => ?_, fun t ht => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hΦ a ha, hΦ b hb]; exact h1 (show (⟨a, ha⟩ : unitInterval) < ⟨b, hb⟩ from hab)
  · rw [hΦ u hu]; exact (N4_3Rep.Phi p ⟨u, hu⟩).2
  · obtain ⟨u, hu⟩ := h2 ⟨t, ht⟩
    exact ⟨u, u.2, by rw [hΦ u u.2, hu]⟩
  · rw [hΦ 0 m0]; exact congrArg Subtype.val h3
  · rw [hΦ 1 m1]; exact congrArg Subtype.val h4
  · rw [hΦ u hu]; exact h5 ⟨u, hu⟩
  · rw [hΦ u hu]; exact h6 ⟨u, hu⟩

theorem map_trace' (hF : CallerMap F) {c : Curve} (hc : c.trace ⊆ closure disc) : (c.map F).trace = F '' c.trace :=
  N4_1.trace_map_compact compact_cdisc hc hF.cont

theorem map_part' (hF : CallerMap F) {c : Curve} (hc : c.trace ⊆ closure disc) (hs : c.Simple) {Φ : ℝ → ℝ} (h1 : StrictMonoOn Φ unitInterval)
    (h2 : ∀ u ∈ unitInterval, Φ u ∈ unitInterval) (h3 : ∀ t ∈ unitInterval, ∃ u ∈ unitInterval, Φ u = t)
    (h4 : ∀ u ∈ unitInterval, (c.map F).run (Φ u) = F (c.run u)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (c.map F).part (Φ s) (Φ t) = (c.part s t).map F := by
  have sI : s ∈ unitInterval := ⟨hs0, hst.le.trans ht⟩
  have tI : t ∈ unitInterval := ⟨hs0.trans hst.le, ht⟩
  have hsub : (c.part s t).trace ⊆ closure disc := by
    rw [N15_1.trace_part _ hs0 hst.le ht]; exact (image_mono (Icc_subset_Icc hs0 ht)).trans hc
  have s1 := simple_part' hs hs0 hst ht
  have lt := h1 sI tI hst
  refine N6_4.eq_of_trace (simple_part' (N9_3Fin.simple_map' compact_cdisc hs hc hF.cont hF.inj) (h2 s sI).1 lt (h2 t tI).2)
    (N9_3Fin.simple_map' compact_cdisc s1 hsub hF.cont hF.inj) ?_ ?_ ?_
  · rw [N15_1.trace_part _ (h2 s sI).1 lt.le (h2 t tI).2, map_trace' hF hsub, N15_1.trace_part _ hs0 hst.le ht, image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := h3 x ⟨(h2 s sI).1.trans hx.1, hx.2.trans (h2 t tI).2⟩
      exact ⟨u, ⟨(h1.le_iff_le sI hu).1 hx.1, (h1.le_iff_le hu tI).1 hx.2⟩, (h4 u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have uI : u ∈ unitInterval := ⟨hs0.trans hu.1, hu.2.trans ht⟩
      exact ⟨Φ u, ⟨h1.monotoneOn sI uI hu.1, h1.monotoneOn uI tI hu.2⟩, h4 u uI⟩
  · rw [N31_6.start_part, h4 s sI, N62_6Fin.start_map' (hF.cont.mono hsub), N31_6.start_part]
  · rw [N31_6.finish_part, h4 t tI, N62_6Fin.finish_map' (hF.cont.mono hsub), N31_6.finish_part]

theorem map_open (hF : CallerMap F) {c : Curve} (hc : c.trace ⊆ closure disc) (hs : c.Simple) : (c.map F).openTrace = F '' c.openTrace := by
  obtain ⟨Φ, h1, h2, h3, h0, h1', h4, -⟩ := map_clock hF hc hs
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h3 x ⟨hx.1.le, hx.2.le⟩
    exact ⟨_, ⟨u, ⟨(h1.lt_iff_lt m0 hu).1 (by rw [h0]; exact hx.1), (h1.lt_iff_lt hu m1).1 (by rw [h1']; exact hx.2)⟩, rfl⟩, (h4 u hu).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have uI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
    exact ⟨Φ u, ⟨h0 ▸ h1 m0 uI hu.1, h1' ▸ h1 uI m1 hu.2⟩, h4 u uI⟩

theorem map_meets' (hF : CallerMap F) {c d : Curve} (hc : c.trace ⊆ closure disc) (hs : c.Simple) (hd : d.trace ⊆ closure disc) (hs' : d.Simple)
    (H : Meets c d) : Meets (c.map F) (d.map F) := by
  obtain ⟨Φ, -, -, h3, -, -, h4, h5⟩ := map_clock hF hc hs
  obtain ⟨Ψ, -, -, k3, -, -, k4, k5⟩ := map_clock hF hd hs'
  intro r hr q hq he
  obtain ⟨u, hu, rfl⟩ := h3 r hr
  obtain ⟨v, hv, rfl⟩ := k3 q hq
  rw [h4 u hu, k4 v hv] at he
  rw [← h5 u hu, ← k5 v hv, H u hu v hv (hF.inj (hc (mem_image_of_mem _ hu)) (hd (mem_image_of_mem _ hv)) he)]

theorem frontier_region (hF : CallerMap F) : frontier (F '' disc) = rimOf F ∧ ∀ z ∈ closure disc, (F z ∈ frontier (F '' disc) ↔ z ∉ disc) := by
  have hcl : closure (F '' disc) = F '' closure disc :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) (compact_cdisc.image_of_continuousOn hF.cont).isClosed) hF.cont.image_closure
  have h2 : ∀ z ∈ closure disc, (F z ∈ frontier (F '' disc) ↔ z ∉ disc) := fun z hz => by
    rw [hF.isOpen.frontier_eq, hcl]
    constructor
    · exact fun hh hzd => hh.2 (mem_image_of_mem _ hzd)
    · refine fun hh => ⟨mem_image_of_mem _ hz, ?_⟩
      rintro ⟨w, hw, e1⟩
      exact hh (hF.inj (subset_closure hw) hz e1 ▸ hw)
  refine ⟨Subset.antisymm (fun z hz => ?_) ?_, h2⟩
  · have hz' : z ∈ F '' closure disc := hcl ▸ frontier_subset_closure hz
    obtain ⟨w, hw, rfl⟩ := hz'
    obtain ⟨v, hv, rfl⟩ := circle_of_not_disc hw ((h2 w hw).1 hz)
    exact ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (h2 _ (circle_sub ⟨v, hv, rfl⟩)).2 (not_disc_of_circle (mem_sphere_zero_iff_norm.1 hv))

/-- The fan of a slot on the sphere; `back` reads the point of the circle. -/
def mkFan (F : SphereMap) (e : CallerEndpoints) (h : Fld dWin) (back : Sph → ℂ) : SFan where
  R := F '' disc
  x := F (pt e.1)
  Y := (fun y => F (pt y)) '' GoodT e h
  P := fun z => (pathTo e h (back z)).map F
  chart := fun z => F ∘ discChord e.1 (back z)
  E := {g | ∃ a ∈ S10.fanExcursions dWin (fan0 e h), g = a.map F}
  T := fun z => S04.turn e.1 (back z)
  pos := fun t => F (pt (S04.circleFrom e.1 t))

section ok
variable (hF : CallerMap F) (H : SlotDisc e h) (hb : ∀ y : ℂ, ‖y‖ = 1 → back (F (pt y)) = y)
include hF H hb

theorem fan_path {y : ℂ} (hy : y ∈ GoodT e h) : (mkFan F e h back).P (F (pt y)) = (pathTo e h y).map F := by
  show (pathTo e h (back (F (pt y)))).map F = _
  rw [hb y (path_facts H hy).2.2.2.2.1]

theorem rim_point {w : Sph} (hw : w ∈ frontier (F '' disc)) : ∃ z : ℂ, ‖z‖ = 1 ∧ w = F (pt z) ∧ (mkFan F e h back).T w = S04.turn e.1 z := by
  rw [(frontier_region hF).1] at hw
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hw
  have h1 := mem_sphere_zero_iff_norm.1 hz
  exact ⟨z, h1, rfl, by show S04.turn e.1 (back _) = _; rw [hb z h1]⟩

theorem ok_paths {y : ℂ} (hy : y ∈ GoodT e h) :
    let c := (pathTo e h y).map F
    c.Simple ∧ c.start = F (pt e.1) ∧ c.finish = F (pt y) ∧ (∀ z ∈ c.trace, z ∈ F '' disc ∨ z ∈ frontier (F '' disc)) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Ioo s t, c.run u ∈ F '' disc) ∧
    ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ c.run t ∈ frontier (F '' disc) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := path_facts H hy
  obtain ⟨Φ, h1, h2, h3, h0, h1', h4, h5⟩ := map_clock hF p4 p1
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  refine ⟨N9_3Fin.simple_map' compact_cdisc p1 p4 hF.cont hF.inj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N62_6Fin.start_map' (hF.cont.mono p4), p2]
  · rw [N62_6Fin.finish_map' (hF.cont.mono p4), p3]
  · intro z hz
    rw [map_trace' hF p4] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_cases hd : w ∈ disc
    · exact Or.inl (mem_image_of_mem _ hd)
    · exact Or.inr (((frontier_region hF).2 w (p4 hw)).2 hd)
  · intro s t hs hst ht
    obtain ⟨u, hu, rfl⟩ := h3 s ⟨hs, hst.le.trans ht⟩
    obtain ⟨v, hv, rfl⟩ := h3 t ⟨hs.trans hst.le, ht⟩
    obtain ⟨r, hr, hrd⟩ := p7 u v hu.1 ((h1.lt_iff_lt hu hv).1 hst) hv.2
    have rI : r ∈ unitInterval := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    exact ⟨Φ r, ⟨h1 hu rI hr.1, h1 rI hv hr.2⟩, by rw [h4 r rI]; exact mem_image_of_mem _ hrd⟩
  · intro ε hε
    obtain ⟨u, hu, hue⟩ := h3 (min ε 1 / 2) ⟨by positivity, by linarith [min_le_right ε 1]⟩
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e0 => by
      rw [← e0, h0] at hue
      have : 0 < min ε 1 := lt_min hε one_pos
      linarith
    obtain ⟨t, ht, ht1, htd⟩ := p8 u hu0
    have tI : t ∈ unitInterval := ⟨ht.1.le, ht1.le⟩
    have k1 := h1 m0 tI ht.1
    have k2 := h1 tI hu ht.2
    rw [h0] at k1
    rw [hue] at k2
    have : 0 < min ε 1 := lt_min hε one_pos
    refine ⟨Φ t, ⟨k1, by linarith [min_le_left ε 1]⟩, by linarith [min_le_right ε 1], ?_⟩
    rw [h4 t tI]
    exact ((frontier_region hF).2 _ (p4 (mem_image_of_mem _ tI))).2 htd

theorem ok_gap {y : ℂ} (hy : y ∈ GoodT e h) {τ : ℝ} (hτ : τ ∈ unitInterval) (hu : ((pathTo e h y).map F).run τ ∈ F '' disc) :
    let c := (pathTo e h y).map F
    let S := mkFan F e h back
    ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r < 1 ∧
    (∀ y' ∈ S.Y, c.run τ ∈ (S.P y').trace ↔ l < S.T y' ∧ S.T y' < r) ∧
    (∀ ρ ∈ Icc 0 τ, c.run ρ ∈ frontier S.R → ¬ (l < S.T (c.run ρ) ∧ S.T (c.run ρ) < r)) ∧
    (∃ ρ ∈ Icc 0 τ, c.run ρ = S.pos l) ∧ (∃ ρ ∈ Icc 0 τ, c.run ρ = S.pos r) ∧
    ∃ ρ ∈ Ico 0 τ, (c.run ρ = S.pos l ∨ c.run ρ = S.pos r) ∧ ∀ ρ' ∈ Ioc ρ τ, c.run ρ' ∈ S.R := by
  intro c S
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := path_facts H hy
  obtain ⟨Φ, h1, h2, h3, h0, h1', h4, h5⟩ := map_clock hF p4 p1
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht, rfl⟩ := h3 τ hτ
  have inD : ∀ {u : ℝ}, u ∈ unitInterval → (c.run (Φ u) ∈ F '' disc ↔ (pathTo e h y).run u ∈ disc) := fun {u} hu => by
    show ((pathTo e h y).map F).run (Φ u) ∈ _ ↔ _
    rw [h4 u hu]
    constructor
    · rintro ⟨w, hw, e1⟩
      exact hF.inj (subset_closure hw) (p4 (mem_image_of_mem _ hu)) e1 ▸ hw
    · exact mem_image_of_mem _
  obtain ⟨l, r, G, hY⟩ := disc_gap H hy ht ((inD ht).1 hu)
  have up : ∀ {u : ℝ}, u ∈ Icc 0 t → Φ u ∈ Icc 0 (Φ t) := fun {u} hu =>
    ⟨(h2 u ⟨hu.1, hu.2.trans ht.2⟩).1, h1.monotoneOn ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2⟩
  have down : ∀ {ρ : ℝ}, ρ ∈ Icc 0 (Φ t) → ∃ u ∈ Icc 0 t, Φ u = ρ := fun {ρ} hρ => by
    obtain ⟨u, hu, rfl⟩ := h3 ρ ⟨hρ.1, hρ.2.trans (h2 t ht).2⟩
    exact ⟨u, ⟨hu.1, (h1.le_iff_le hu ht).1 hρ.2⟩, rfl⟩
  have hit : ∀ {a : ℝ}, (∃ ρ ∈ Icc 0 t, (pathTo e h y).run ρ = pt (S04.circleFrom e.1 a)) → ∃ ρ ∈ Icc 0 (Φ t), c.run ρ = S.pos a := by
    rintro a ⟨ρ, hρ, e1⟩
    exact ⟨Φ ρ, up hρ, (h4 ρ ⟨hρ.1, hρ.2.trans ht.2⟩).trans (congrArg F e1)⟩
  refine ⟨l, r, G.nonneg, G.lt, G.lt_one, ?_, ?_, hit G.left, hit G.right, ?_⟩
  · rintro _ ⟨y', hy', rfl⟩
    have q := path_facts H hy'
    have e1 : S.P (F (pt y')) = (pathTo e h y').map F := fan_path hF H hb hy'
    have e2 : S.T (F (pt y')) = S04.turn e.1 y' := by show S04.turn e.1 (back _) = _; rw [hb y' q.2.2.2.2.1]
    show ((pathTo e h y).map F).run (Φ t) ∈ (S.P (F (pt y'))).trace ↔ l < S.T (F (pt y')) ∧ S.T (F (pt y')) < r
    rw [e1, e2, h4 t ht, map_trace' hF q.2.2.2.1, ← hY y' hy']
    constructor
    · rintro ⟨w, hw, e3⟩
      exact hF.inj (q.2.2.2.1 hw) (p4 (mem_image_of_mem _ ht)) e3 ▸ hw
    · exact mem_image_of_mem _
  · intro ρ hρ hc
    obtain ⟨u, hu, rfl⟩ := down hρ
    have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans ht.2⟩
    have e1 : c.run (Φ u) = F ((pathTo e h y).run u) := h4 u uI
    rw [e1] at hc ⊢
    obtain ⟨w, hw, hwe⟩ := circle_of_not_disc (p4 (mem_image_of_mem _ uI)) (((frontier_region hF).2 _ (p4 (mem_image_of_mem _ uI))).1 hc)
    have e2 : S.T (F ((pathTo e h y).run u)) = S04.turn e.1 w := by
      show S04.turn e.1 (back _) = _; rw [hwe, hb w hw]
    rw [e2]
    exact G.free u hu w hw hwe
  · obtain ⟨ρ, hρ, hc, hl⟩ := G.last
    have ρI : ρ ∈ unitInterval := ⟨hρ.1, hρ.2.le.trans ht.2⟩
    refine ⟨Φ ρ, ⟨(h2 ρ ρI).1, h1 ρI ht hρ.2⟩, hc.imp (fun e1 => (h4 ρ ρI).trans (congrArg F e1)) (fun e1 => (h4 ρ ρI).trans (congrArg F e1)), ?_⟩
    intro ρ' hρ'
    obtain ⟨u, hu, rfl⟩ := down ⟨(h2 ρ ρI).1.trans hρ'.1.le, hρ'.2⟩
    have uI : u ∈ unitInterval := ⟨hu.1, hu.2.trans ht.2⟩
    exact (inD uI).2 (hl u ⟨(h1.lt_iff_lt ρI uI).1 hρ'.1, hu.2⟩)

/-- **The fan of a slot has all facts.** -/
theorem fan_ok : (mkFan F e h back).Ok := by
  have hx : ‖e.1‖ = 1 := H.all.fan.disk.source
  have hxc : pt e.1 ∈ closure disc := circle_sub ⟨_, mem_sphere_zero_iff_norm.2 hx, rfl⟩
  have hfr := frontier_region hF
  have exc : ∀ {a : Curve}, a ∈ S10.fanExcursions dWin (fan0 e h) → (a.map F).trace = F '' a.trace ∧ (a.map F).openTrace = F '' a.openTrace :=
    fun ha => ⟨map_trace' hF (disc_cross H ha).2.2.2.2, map_open hF (disc_cross H ha).2.2.2.2 (disc_cross H ha).1⟩
  have hT : ∀ {z : ℂ}, ‖z‖ = 1 → (mkFan F e h back).T (F (pt z)) = S04.turn e.1 z := fun {z} hz => by
    show S04.turn e.1 (back _) = _; rw [hb z hz]
  refine
    { isOpen := hF.isOpen
      simple := ?_, start := ?_, finish := ?_, inside := ?_, source := ?_, target := ?_, enters := ?_, meet := ?_, off := ?_, pre := ?_
      cross := ?_, onE := ?_, runs := ?_, offE := ?_, conn := ?_, acc := ?_, sign := ?_, zero := ?_, turn := ?_, place := ?_, arcs := ?_
      charted := ?_, gap := ?_ }
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).1
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).2.1
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).2.2.1
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).2.2.2.1
  · exact (hfr.2 _ hxc).2 (not_disc_of_circle hx)
  · rintro _ ⟨y, hy, rfl⟩
    have q := path_facts H hy
    have hyc : pt y ∈ closure disc := circle_sub ⟨_, mem_sphere_zero_iff_norm.2 q.2.2.2.2.1, rfl⟩
    exact ⟨(hfr.2 _ hyc).2 (not_disc_of_circle q.2.2.2.2.1), fun hh => q.2.2.2.2.2.1 (OnePoint.coe_injective (hF.inj hyc hxc hh)).symm⟩
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).2.2.2.2.1
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [fan_path hF H hb hy, fan_path hF H hb hy']
    exact map_meets' hF (path_facts H hy).2.2.2.1 (path_facts H hy).1 (path_facts H hy').2.2.2.1 (path_facts H hy').1 (disc_meet H hy hy')
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hne hin
    have q := path_facts H hy
    have q' := path_facts H hy'
    have hyc : pt y ∈ closure disc := circle_sub ⟨_, mem_sphere_zero_iff_norm.2 q.2.2.2.2.1, rfl⟩
    rw [fan_path hF H hb hy', map_trace' hF q'.2.2.2.1] at hin
    obtain ⟨w, hw, e1⟩ := hin
    exact disc_off H hy hy' (fun hh => hne (by rw [hh])) (hF.inj (q'.2.2.2.1 hw) hyc e1 ▸ hw)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [fan_path hF H hb hy, fan_path hF H hb hy']
    obtain ⟨a, ha, ⟨s, hs, hsa⟩, ⟨t, ht, hta⟩⟩ := disc_pre H hy hy'
    have q := path_facts H hy
    have q' := path_facts H hy'
    obtain ⟨Φ, h1, h2, -, h0, -, h4, h5⟩ := map_clock hF q.2.2.2.1 q.1
    obtain ⟨Ψ, -, k2, -, -, -, k4, k5⟩ := map_clock hF q'.2.2.2.1 q'.1
    refine ⟨a.map F, ?_, ⟨Φ s, h2 s hs, ?_⟩, ⟨Ψ t, k2 t ht, ?_⟩⟩
    · have hac : a.trace ⊆ closure disc := (prefix_trace_subset ⟨s, hs, hsa⟩).trans q.2.2.2.1
      show (a.map F).trace.Nontrivial
      rw [map_trace' hF hac]
      exact Set.Nontrivial.image_of_injOn ha (hF.inj.mono hac)
    · rw [← h5 s hs, hsa]
    · rw [← k5 t ht, hta]
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := disc_cross H ha
    refine ⟨N9_3Fin.simple_map' compact_cdisc c1 c5 hF.cont hF.inj, ?_, ?_, ?_⟩
    · rw [N62_6Fin.start_map' (hF.cont.mono c5)]
      exact (hfr.2 _ (c5 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)).2 c2
    · rw [N62_6Fin.finish_map' (hF.cont.mono c5)]
      exact (hfr.2 _ (c5 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)).2 c3
    · rw [(exc ha).2]; exact image_mono c4
  · rintro _ ⟨y, hy, rfl⟩ u hu huR
    have q := path_facts H hy
    rw [fan_path hF H hb hy, map_trace' hF q.2.2.2.1] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', e1⟩ := huR
    have hwd : w ∈ disc := hF.inj (subset_closure hw') (q.2.2.2.1 hw) e1 ▸ hw'
    obtain ⟨g, hg, hwg⟩ := disc_onE H hy hw hwd
    exact ⟨_, ⟨g, hg, rfl⟩, by rw [(exc hg).2]; exact mem_image_of_mem _ hwg⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨a, ha, rfl⟩ ⟨u, hu, hua⟩
    have q := path_facts H hy
    have c := disc_cross H ha
    rw [fan_path hF H hb hy, map_trace' hF q.2.2.2.1] at hu
    rw [(exc ha).2] at hua
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', e1⟩ := hua
    obtain ⟨s, t, hs, hst, ht, e2⟩ := disc_runs H hy ha ⟨w, hw, hF.inj (subset_closure (c.2.2.2.1 hw')) (q.2.2.2.1 hw) e1 ▸ hw'⟩
    obtain ⟨Φ, h1, h2, h3, h0, -, h4, -⟩ := map_clock hF q.2.2.2.1 q.1
    have sI : s ∈ unitInterval := ⟨hs, hst.le.trans ht⟩
    have tI : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
    refine ⟨Φ s, Φ t, (h2 s sI).1, h1 sI tI hst, (h2 t tI).2, ?_⟩
    rw [fan_path hF H hb hy, map_part' hF q.2.2.2.1 q.1 h1 h2 h3 h4 hs hst ht, e2]
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨a, ha, rfl⟩ hin
    have q := path_facts H hy
    rw [(exc ha).1] at hin
    obtain ⟨w, hw, e1⟩ := hin
    exact disc_offE H hy ha (hF.inj ((disc_cross H ha).2.2.2.2 hw) (circle_sub ⟨_, mem_sphere_zero_iff_norm.2 q.2.2.2.2.1, rfl⟩) e1 ▸ hw)
  · rintro T hTp hT' _ ⟨a, ha, rfl⟩ ⟨z, hz, hza⟩
    have hTs : T ⊆ F '' closure disc := fun w hw => by
      obtain ⟨_, ⟨b, hb', rfl⟩, h1⟩ := hT' w hw
      rw [(exc hb').2] at h1
      exact image_mono ((disc_cross H hb').2.2.2.1.trans subset_closure) h1
    let G := Function.invFunOn F (closure disc)
    have hG : ∀ w ∈ closure disc, G (F w) = w := fun w hw =>
      hF.inj (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw (Function.invFunOn_eq ⟨w, hw, rfl⟩)
    have hGc := (N14_1FinTrcPok.cont_invFunOn compact_cdisc hF.cont hF.inj).mono hTs
    rw [(exc ha).2] at hza ⊢
    obtain ⟨w, hw, rfl⟩ := hza
    have hwc := subset_closure ((disc_cross H ha).2.2.2.1 hw)
    have key := piece_in H.all.geo (S := G '' T) (hTp.image _ hGc) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨b, hb', rfl⟩, h1⟩ := hT' v hv
      rw [(exc hb').2] at h1
      obtain ⟨v', hv', rfl⟩ := h1
      have hvd := (disc_cross H hb').2.2.2.1 hv'
      rw [hG v' (subset_closure hvd), dWin_sphere]
      exact ⟨hvd, b, hb', hv'⟩) ha (z := w) ⟨_, hz, hG w hwc⟩ hw
    intro v hv
    obtain ⟨v', hv', rfl⟩ := hTs hv
    exact ⟨v', key ⟨_, hv, hG v' hv'⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; rw [fan_path hF H hb hy]; exact (ok_paths hF H hb hy).2.2.2.2.2
  · rintro _ ⟨y, hy, rfl⟩ w hw hwy
    have q := path_facts H hy
    obtain ⟨z, hz, rfl, hTz⟩ := rim_point hF H hb hw
    have hzy : z ≠ y := fun hh => hwy (by rw [hh])
    rw [hTz, hT q.2.2.2.2.1]
    show 0 < (value (InverseOn (F ∘ discChord e.1 (back (F (pt y)))) (closure half) (F (pt z)))).re ↔ _
    rw [hb y q.2.2.2.2.1, inverseOn_caller hF hx q.2.2.2.2.1 q.2.2.2.2.2.1 hzy hz]
    exact chordCoord_turn hx q.2.2.2.2.1 hz q.2.2.2.2.2.1 hzy
  · show (mkFan F e h back).T (F (pt e.1)) = 0
    rw [hT hx]
    have := P91.turn_circleFrom hx (u := 0) ⟨le_rfl, one_pos⟩
    rwa [circle_zero] at this
  · intro w hw
    obtain ⟨z, hz, rfl, hTz⟩ := rim_point hF H hb hw
    rw [hTz]
    exact ⟨P91.turn_mem _ _, by show F (pt (S04.circleFrom e.1 _)) = _; rw [P91.circleFrom_turn hx hz]⟩
  · intro t ht
    have h1 := P91.circleFrom_mem hx t
    refine ⟨(hfr.2 _ (circle_sub ⟨_, mem_sphere_zero_iff_norm.2 h1, rfl⟩)).2 (not_disc_of_circle h1), ?_⟩
    show (mkFan F e h back).T (F (pt _)) = t
    rw [hT h1, P91.turn_circleFrom hx ht]
  · intro l r hl hlr hr
    have h1 := turnArc_rim hF hx hl hlr hr
    have h2 : {z | z ∈ frontier (mkFan F e h back).R ∧ l < (mkFan F e h back).T z ∧ (mkFan F e h back).T z < r} = turnArc F e.1 l r := by
      ext w
      constructor
      · rintro ⟨hw, k1, k2⟩
        obtain ⟨z, hz, rfl, hTz⟩ := rim_point hF H hb hw
        rw [hTz] at k1 k2
        exact ⟨z, hz, k1, k2, rfl⟩
      · rintro ⟨z, hz, k1, k2, rfl⟩
        refine ⟨(hfr.2 _ (circle_sub ⟨_, mem_sphere_zero_iff_norm.2 hz, rfl⟩)).2 (not_disc_of_circle hz), ?_⟩
        rw [hT hz]; exact ⟨k1, k2⟩
    rw [h2]
    show RimArc (frontier (F '' disc)) _ _ _
    rw [hfr.1]; exact h1
  · show Charted (frontier (F '' disc)); rw [hfr.1]; exact rim_charted hF hx
  · rintro _ ⟨y, hy, rfl⟩ τ hτ hu
    have := ok_gap hF H hb hy hτ (by rw [← fan_path hF H hb hy]; exact hu)
    rw [fan_path hF H hb hy]
    exact this

end ok

end CriticalFK.P227
#print axioms CriticalFK.P227.fan_ok
