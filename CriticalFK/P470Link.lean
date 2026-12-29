import CriticalFK.P470Len
import CriticalFK.P155Same
import CriticalFK.S44StatementsField

/-! P470, part 14: the picture at a separation time gives two links: before it the two views are the same path, after it the view of `y` is
the exploration of the child disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts)

section Collar
variable {d : MarkedD} {g : Geometry}

/-- The component whose closure contains the target is the target component. -/
theorem target_of (hd : Marks d) (hg : P103.Tame g) {s : ℝ≥0} {U : Set ℂ} (hU : IsComp (complementAt d g s) U) (hy : d.2 ∈ closure U) :
    targetComponent d g s = U := by
  have hK : IsCompact (parentTrace d g '' Icc 0 s) := isCompact_Icc.image (P103.parentTrace_continuous d hg)
  have h2 : ‖d.2‖ = 1 := hd.2.1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl d.2 (by
    rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg t ht)
  have hD : (IGBlueprint.D : Set ℂ) = Metric.ball 0 1 := rfl
  set S : Set ℂ := Metric.ball d.2 ε ∩ IGBlueprint.D with hS
  have hSc : IsPreconnected S := ((convex_ball _ _).inter (by rw [hD]; exact convex_ball _ _)).isPreconnected
  have hSs : S ⊆ complementAt d g s := fun z hz => ⟨hz.2, hb hz.1⟩
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 hy _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hSU : S ⊆ U := P112.comp_max hU hSc hSs (z := z) ⟨hz, (P112.comp_sub hU hzU).1⟩ hzU
  obtain ⟨hW, δ, hδ, hr⟩ := P112.target_spec hd hg s
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, max (max 0 (1 - ε)) (max 0 (1 - δ)) < r ∧ r < 1 :=
    exists_between (max_lt (max_lt one_pos (by linarith)) (max_lt one_pos (by linarith)))
  have h0 : 0 < r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hr1
  have h3 : 1 - ε < r := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hr1
  have h4 : ((r : ℂ) * d.2) ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, show (r : ℂ) * d.2 - d.2 = ((r - 1 : ℝ) : ℂ) * d.2 by push_cast; ring, norm_mul, h2, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · rw [hD, mem_ball_zero_iff, norm_mul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact hr2
  exact P112.comp_eq hW hU (hr r ⟨lt_of_le_of_lt (le_max_right _ _) hr1, hr2⟩) (hSU h4)

/-- The target is in the closure of its component. -/
theorem target_close (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) : d.2 ∈ closure (targetComponent d g s) := by
  obtain ⟨-, δ, hδ, hr⟩ := P112.target_spec hd hg s
  have h1 : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝[<] 1) (𝓝 d.2) := by
    have : ContinuousAt (fun r : ℝ => (r : ℂ) * d.2) 1 := by fun_prop
    have h := this.tendsto; simp only [Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 from max_lt one_pos (by linarith))] with r h using hr r h

end Collar

theorem chg_id_dWin (h : Fld dWin) : chg 2 dWin id h = h := MoT.chg_id 2 h

/-- **The picture at a separation time**: the view of `y'` cuts off, at its raw time `ch.time`, a component with `y` on its boundary; the view of
`y` is the same path up to its raw time `t`, and afterwards it explores this component. -/
structure Fork (D : S04.DiskState) (x y y' : ℂ) (J : Fld dWin) (n : ℕ) (ch : PinchDisk S05.D) (t : ℝ≥0) : Prop where
  cut : rawCut 2 ((D, x), y') (geo 0 x y' J) n = some ch
  neg : ch.positive = false
  gap : ZeroGap (geo 0 x y' J) ch.time
  start : ¬ StartsTour (geo 0 x y' J) ch.time
  same : SameUntil x y' y (geo 0 x y' J) (geo 0 x y J) ch.time t
  cont : Continues 0 J x y (geo 0 x y J) t ch.chart (incomingPrime ((D, x), y') (geo 0 x y' J) ch) (primePreimage ch.chart y)

/-- The disk cut off, with the root of the pinch and the second mark `y`. -/
def Fork.disk (D : S04.DiskState) (x y y' : ℂ) (J : Fld dWin) (ch : PinchDisk S05.D) : MarkedD :=
  ((ch.disk.1, incomingPrime ((D, x), y') (geo 0 x y' J) ch), primePreimage ch.chart y)
/-- The field in the disk cut off. -/
def Fork.fld (J : Fld dWin) (ch : PinchDisk S05.D) : Fld dWin := pullAdd dWin ch.chart (fun _ => 0) J
/-- The exploration of the disk cut off. -/
def Fork.geom (D : S04.DiskState) (x y y' : ℂ) (J : Fld dWin) (ch : PinchDisk S05.D) : Geometry :=
  geo 0 (Fork.disk D x y y' J ch).1.2 (Fork.disk D x y y' J ch).2 (Fork.fld J ch)

variable {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n : ℕ} {ch : PinchDisk S05.D} {t : ℝ≥0}

/-- From the statement of S44, whose marks carry no field. -/
theorem fork_of (h : ∃ n ch, rawCut 2 (geometricMarks x y') (geo 0 x y' J) n = some ch ∧ ch.positive = false ∧
    Free (S44.signedExploration 0 x y' J) ch.time ∧ ∃ t, SameUntil x y' y (geo 0 x y' J) (geo 0 x y J) ch.time t ∧
      Continues 0 J x y (geo 0 x y J) t ch.chart (incomingPrime (geometricMarks x y') (geo 0 x y' J) ch) (primePreimage ch.chart y)) (D : S04.DiskState) :
    ∃ n ch t, Fork D x y y' J n ch t := by
  obtain ⟨n, ch, h1, h2, h3, t, h4, h5⟩ := h
  obtain ⟨a1, a2, a3⟩ := P100.raw_iff.1 h1
  set d₀ := geometricMarks x y' with hd₀
  set d' : MarkedD := ((D, x), y') with hd'
  set g' := geo 0 x y' J with hg'
  have r : bornRegion d' g' = bornRegion d₀ g' := by rw [P155.s_region (0, 0, 0) D]; rfl
  have b : birthTime d' g' = birthTime d₀ g' := by rw [P155.s_birth (0, 0, 0) D]; rfl
  have T : parentTrace d' g' = parentTrace d₀ g' := by rw [P155.s_trace (0, 0, 0) D]; rfl
  have c : Cuts d' g' = Cuts d₀ g' := by rw [P155.s_cuts (0, 0, 0) D]; rfl
  have e1 : (P100.recd 2 d' g' (rationalPoint n)).chart = ch.chart := by
    rw [a3]; show componentChart (bornRegion d' g' _) = componentChart (bornRegion d₀ g' _); rw [r]
  have e2 : (P100.recd 2 d' g' (rationalPoint n)).time = ch.time := by
    rw [a3]; show (birthTime d' g' _).toNNReal = (birthTime d₀ g' _).toNNReal; rw [b]
  have e3 : (P100.recd 2 d' g' (rationalPoint n)).root = ch.root := by
    rw [a3]; show parentTrace d' g' (birthTime d' g' _).toNNReal = parentTrace d₀ g' (birthTime d₀ g' _).toNNReal; rw [b, T]
  have e4 : (P100.recd 2 d' g' (rationalPoint n)).positive = ch.positive := by
    rw [a3]; show decide (isPositiveBirth g' (birthTime d' g' _).toNNReal) = decide (isPositiveBirth g' (birthTime d₀ g' _).toNNReal)
    rw [b]
  have e5 : incomingPrime d' g' (P100.recd 2 d' g' (rationalPoint n)) = incomingPrime d₀ g' ch := by
    unfold incomingPrime incomingTimes; rw [e1, e2, e3, T]
  refine ⟨n, P100.recd 2 d' g' (rationalPoint n), t, ⟨P100.raw_iff.2 ⟨by rw [c]; exact a1, by rw [r]; exact a2, rfl⟩, e4.trans h2, ?_, ?_, ?_, ?_⟩⟩
  · rw [e2]; exact h3.1
  · rw [e2]; exact h3.2
  · rw [e2]; exact h4
  · rw [e1, ← hd', ← hg', e5]; exact h5

/-- The facts of the two views which do not see the lengths. -/
structure Views (D : S04.DiskState) (x y y' : ℂ) (J : Fld dWin) : Prop where
  marks : Marks ((D, x), y)
  marks' : Marks ((D, x), y')
  fin : Fine2 (geo 0 x y J)
  fin' : Fine2 (geo 0 x y' J)

theorem same_trace (D : S04.DiskState) (x y : ℂ) (g : Geometry) : parentTrace ((D, x), y) g = parentTrace (geometricMarks x y) g := by
  rw [P155.s_trace (0, 0, 0) D]; rfl

/-- The region cut off, its time and its chart. -/
theorem Fork.region (F : Fork D x y y' J n ch t) (V : Views D x y y' J) :
    ∃ q, Cuts ((D, x), y') (geo 0 x y' J) q ∧ birthTime ((D, x), y') (geo 0 x y' J) q = ch.time ∧
      ch.chart = componentChart (bornRegion ((D, x), y') (geo 0 x y' J) q) ∧ Cht (bornRegion ((D, x), y') (geo 0 x y' J) q) ch.chart ∧
      ch.disk.1 = pulledDisk 2 D ch.chart ∧ q = rationalPoint n := by
  obtain ⟨a1, a2, a3⟩ := P100.raw_iff.1 F.cut
  refine ⟨rationalPoint n, a1, ?_, by rw [a3]; rfl, ?_, by rw [a3]; rfl, rfl⟩
  · rw [a3]; exact (ENNReal.coe_toNNReal a1.2.1.ne).symm
  · rw [a3]; exact a1.chart V.marks' V.fin'.fair

/-- The time change up to the separation. -/
theorem Fork.clockA (F : Fork D x y y' J n ch t) :
    ∃ φ : ℝ≥0 → ℝ≥0, φ 0 = 0 ∧ φ ch.time = t ∧ (∀ r r', r < r' → r' ≤ ch.time → φ r < φ r') ∧ (∀ s' ≤ t, ∃ s ≤ ch.time, φ s = s') ∧
      ∀ r ≤ ch.time, parentTrace ((D, x), y') (geo 0 x y' J) r = parentTrace ((D, x), y) (geo 0 x y J) (φ r) ∧
        (InTour (geo 0 x y' J) r ↔ InTour (geo 0 x y J) (φ r)) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := F.same
  refine ⟨φ, h3, h4, fun r r' h h' => h2 ⟨zero_le, h.le.trans h'⟩ ⟨zero_le, h'⟩ h, fun s' hs' => ?_, fun r hr => ?_⟩
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ ch.time from zero_le) h1 (show s' ∈ Icc (φ 0) (φ ch.time) by
      rw [h3, h4]; exact ⟨zero_le, hs'⟩)
    exact ⟨s, hs.2, e⟩
  · rw [same_trace, same_trace]; exact ⟨(h5 r hr).1.symm, (h5 r hr).2⟩

/-- The complements agree. -/
theorem Fork.compl {φ : ℝ≥0 → ℝ≥0} (h1 : ∀ r r', r < r' → r' ≤ ch.time → φ r < φ r')
    (h2 : ∀ s' ≤ t, ∃ s ≤ ch.time, φ s = s') (ht : φ ch.time = t)
    (h3 : ∀ r ≤ ch.time, parentTrace ((D, x), y') (geo 0 x y' J) r = parentTrace ((D, x), y) (geo 0 x y J) (φ r)) {s : ℝ≥0} (hs : s ≤ ch.time) :
    complementAt ((D, x), y') (geo 0 x y' J) s = complementAt ((D, x), y) (geo 0 x y J) (φ s) := by
  have mono : ∀ r r', r ≤ r' → r' ≤ ch.time → φ r ≤ φ r' := fun r r' h h' => by
    rcases h.lt_or_eq with k | k
    · exact (h1 r r' k h').le
    · rw [k]
  unfold complementAt
  congr 1
  ext w
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨φ r, ⟨zero_le, mono r s hr.2 hs⟩, (h3 r (hr.2.trans hs)).symm⟩
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨r, hr, rfl⟩ := h2 r' (hr'.2.trans (ht ▸ mono s ch.time hs le_rfl))
    refine ⟨r, ⟨zero_le, ?_⟩, h3 r hr⟩
    by_contra hc
    exact absurd (h1 s r (not_le.1 hc) hr) (not_lt.2 hr'.2)

/-- **At the separation the component of `y` is the region cut off.** -/
theorem Fork.target (F : Fork D x y y' J n ch t) (V : Views D x y y' J) : Cht (targetComponent ((D, x), y) (geo 0 x y J) t) ch.chart := by
  obtain ⟨q, c, hb, -, hC, -, -⟩ := F.region V
  obtain ⟨φ, h0, ht, h1, h2, h3⟩ := F.clockA
  have hcomp := c.comp
  rw [hb, ENNReal.toNNReal_coe] at hcomp
  change IsComp (complementAt ((D, x), y') (geo 0 x y' J) ch.time) _ at hcomp
  rw [Fork.compl h1 h2 ht (fun r hr => (h3 r hr).1) le_rfl, ht] at hcomp
  have hy : y ∈ closure (bornRegion ((D, x), y') (geo 0 x y' J) q) := by
    have := F.cont.2.1
    rw [← this]; exact hC.bdry F.cont.1.2.1
  rw [target_of V.marks V.fin.fair.1 hcomp hy]
  exact hC

/-- **Link A**: up to the separation the two views are the same exploration. -/
theorem Fork.linkA (F : Fork D x y y' J n ch t) (V : Views D x y y' J) :
    ∃ φ, φ ch.time = t ∧ (∀ s ≤ ch.time, complementAt ((D, x), y') (geo 0 x y' J) s = complementAt ((D, x), y) (geo 0 x y J) (φ s)) ∧
      Par id φ ((D, x), y') ((D, x), y) (geo 0 x y' J) (geo 0 x y J) 0 ch.time t := by
  obtain ⟨q, c, hb, -, hC, -, -⟩ := F.region V
  obtain ⟨φ, h0, ht, h1, h2, h3⟩ := F.clockA
  have hco := fun s hs => Fork.compl (s := s) h1 h2 ht (fun r hr => (h3 r hr).1) hs
  have hy : y ∈ closure (bornRegion ((D, x), y') (geo 0 x y' J) q) := by
    have := F.cont.2.1
    rw [← this]; exact hC.bdry F.cont.1.2.1
  have hpos : 0 < ch.time := by
    have := (c.cut V.marks' V.fin'.fair).pos
    rwa [hb, ENNReal.toNNReal_coe] at this
  have hdom : ∀ s < ch.time, targetComponent ((D, x), y') (geo 0 x y' J) s = targetComponent ((D, x), y) (geo 0 x y J) (φ s) := by
    intro s hs
    have hW := (P112.target_spec V.marks' V.fin'.fair.1 s).1
    rw [hco s hs.le] at hW
    refine (target_of V.marks V.fin.fair.1 hW (closure_mono ?_ hy)).symm
    exact c.early V.marks' V.fin'.fair (by rw [hb, ENNReal.toNNReal_coe]; exact hs)
  refine ⟨φ, ht, hco, ⟨V.marks', V.marks, V.fin', V.fin, ?_, ENNReal.coe_lt_coe.2 hpos, h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : targetComponent ((D, x), y') (geo 0 x y' J) 0 = Metric.ball 0 1 := by
      refine target_of V.marks' V.fin'.fair.1 ?_ ?_
      · have hc0 : complementAt ((D, x), y') (geo 0 x y' J) 0 = Metric.ball 0 1 := by
          unfold complementAt
          refine (sdiff_eq_left.2 ?_)
          rw [Set.disjoint_left]
          rintro z hz ⟨r, hr, rfl⟩
          obtain rfl : r = 0 := le_antisymm hr.2 hr.1
          have := P112.trace_zero V.marks' V.fin'.fair.1 V.fin'.fair.2
          exact absurd (mem_ball_zero_iff.1 hz) (by rw [this]; exact lt_irrefl _)
        rw [hc0]
        exact ⟨0, Metric.mem_ball_self one_pos, ((convex_ball _ _).isPreconnected.connectedComponentIn (Metric.mem_ball_self one_pos)).symm⟩
      · rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right]; exact (V.marks'.2.1 : ‖y'‖ = 1).le
    rw [e]
    exact ⟨continuousOn_id, differentiableOn_id, bijOn_id _, by rw [image_id, closure_ball _ one_ne_zero]⟩
  · exact fun r r' _ h h' => h1 r r' h (ENNReal.coe_lt_coe.1 h').le
  · exact fun s _ hs => ENNReal.coe_lt_coe.2 (ht ▸ h1 s _ (ENNReal.coe_lt_coe.1 hs) le_rfl)
  · intro s' hs'
    obtain ⟨s, hs, e⟩ := h2 s' (ENNReal.coe_lt_coe.1 hs').le
    refine ⟨s, zero_le, ENNReal.coe_lt_coe.2 (lt_of_le_of_ne hs ?_), e⟩
    rintro rfl
    exact absurd (ENNReal.coe_lt_coe.1 hs') (by rw [← e, ht]; exact lt_irrefl _)
  · exact fun s _ hs => (h3 s (ENNReal.coe_lt_coe.1 hs).le).1
  · exact fun s _ hs => by rw [image_id]; exact hdom s (ENNReal.coe_lt_coe.1 hs)
  · exact fun s _ hs => (h3 s (ENNReal.coe_lt_coe.1 hs).le).2
  · exact (chg_id_dWin _).symm

end CriticalFK.P470
