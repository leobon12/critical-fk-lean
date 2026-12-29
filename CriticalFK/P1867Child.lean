import CriticalFK.P1867Name
import CriticalFK.P1867Central
import CriticalFK.P1867Part
import CriticalFK.P1483
import CriticalFK.P1819Coords
import CriticalFK.P1514Letter

/-! P1867: the child of the jump which a face or chunk request selects has a fixed address from some size on; the ring of the request
is a `RingRun` over it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1377 P1153 P1819 P1311
open P1481 (FaceLike)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

theorem asks_face {r : MosaicRequest} {n : S12.Address} {κ : ℚ} (hr : FaceLike r n κ) : asks r = some (n, κ, true) := by
  rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl

/-- The panel of the request r with number i. -/
abbrev panelAt (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h i : ℕ) (r : MosaicRequest) (j : ℕ) :
    RingPanel (ST1.representative (p.finite j ω).2.1.1.1) := (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).panel

/-- **The selected child.** -/
theorem child_ev (g : Fit p ω m) (hl : Legal p ω m h) {i : ℕ} {r n κ} (hi : (mosaicRequests h)[i]? = some r) (hr : FaceLike r n κ) :
    ∃ (a b : S12.Address) (ρ : ℝ), 0 < ρ ∧ (∀ᶠ j in atTop, childCode κ n i (p.scale j) (p.finite j ω, m) = Encodable.encode b) ∧
      (∀ᶠ j in atTop, StepAt (p.finite j ω) a b (panelAt p ω m h i r j)) ∧
      Tendsto (fun j => ((panelAt p ω m h i r j).outer : ℝ) / p.scale j) atTop (𝓝 ρ) := by
  have h0 := (hl.at hi).mono fun j hj => P1481.face_read hr hj
  obtain ⟨hκ, -, -, -⟩ := h0.exists.choose_spec
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base n (h0.mono fun j h => h.2.1)
  obtain ⟨τ, k, hτ⟩ := P1819.jump_limit g hv hκ (f := true) (r := m.2[i]?.getD 0) (by
    refine (h0.and hf).frequently.mono ?_
    rintro j ⟨⟨-, -, -, k, z, e, s, runs, h1, -⟩, h2⟩
    rw [← P1311.jumps_same h2, h1]; rfl)
  set b := P873.child a k with hb
  -- one size
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ l z e s runs c, (mosaicJumpIndices (p.finite j ω) n (p.scale j) κ true)[m.2[i]?.getD 0]? = some l ∧
      requestState (p.finite j ω) a l = some z ∧ (requestTrace (p.finite j ω) a)[l]? = some e ∧ e.step = .face s runs ∧
      panelAt p ω m h i r j = facePanel (p.finite j ω).2.1 z e ∧ (panelAt p ω m h i r j).outer = runs.length ∧
      finiteCaller (p.finite j ω) a = some c ∧ mosaicCaller (p.finite j ω) n = some c ∧
      finiteCaller (p.finite j ω) b = some (detachedCaller (p.finite j ω).2.1 c e) ∧
      abs ((stepSize e.step : ℝ) / p.scale j - |G (path v) τ|) ≤ ε := by
    intro ε hε
    filter_upwards [h0, hf, hτ ε hε] with j ⟨_, _, _, l, z, e, s, runs, q1, q2, q3, q4, q5, q6, _⟩ h3 ⟨l', e', c, r1, r2, r3, r4, r5, _⟩
    have q1' := q1
    rw [P1311.jumps_same h3] at q1'
    rw [P1311.trace_same h3] at q3
    cases q1'.symm.trans r1
    cases q3.symm.trans r2
    refine ⟨l, z, e, s, runs, c, q1, ?_, q3, q4, q6, by rw [← q5]; exact congrArg _ q6, r3, h3.trans r3, r4, r5⟩
    simpa only [mosaicState, requestState, h3] using q2
  have hpos : (κ : ℝ) ≤ |G (path v) τ| := by
    by_contra hn
    obtain ⟨j, ⟨l, z, e, s, runs, c, q1, q2, q3, q4, -, -, q7, q8, -, q9⟩, hP⟩ :=
      ((key ((κ - |G (path v) τ|) / 2) (by linarith [not_le.1 hn])).and (g.base.scale.eventually_gt_atTop 0)).exists
    have q := (List.mem_filter.mp (List.mem_of_getElem? q1)).2
    have e1 : (mosaicTrace (p.finite j ω) n)[l]? = some e := by rw [P1311.trace_same (q8.trans q7.symm)]; exact q3
    rw [e1] at q
    simp only [Option.map_some, q4, true_and, decide_eq_true_eq] at q
    have q' : (κ : ℝ) * p.scale j < stepSize e.step := by rw [q4]; simpa [stepSize] using q
    have := (abs_le.1 q9).2
    rw [← lt_div_iff₀ hP] at q'
    linarith [not_le.1 hn]
  refine ⟨a, b, _, hκ'.trans_le hpos, ?_, ?_, tendsto_of_close fun ε hε => ?_⟩
  · filter_upwards [key 1 one_pos, P1483.names_ev (p := p) (ω := ω) g.full b] with j ⟨l, z, e, s, runs, c, q1, q2, q3, q4, q5, q6, q7, q8, q9, _⟩ hn
    have k1 : (kids (p.finite j ω) n)[l]? = some (detachedCaller (p.finite j ω).2.1 c e) := by
      have q3' : (callerTrace (p.finite j ω).2.1 c)[l]? = some e := by simpa [requestTrace, q7] using q3
      simp [kids, q8, q3']
    refine childCode_eq ⟨l, _, q1, k1, q9⟩ ?_
    rintro b' ⟨l', d, r1, r2, r3⟩
    cases q1.symm.trans r1
    cases k1.symm.trans r2
    exact hn b' _ q9 r3
  · filter_upwards [key 1 one_pos, g.full b] with j ⟨l, z, e, s, runs, c, q1, q2, q3, q4, q5, q6, q7, q8, q9, _⟩ ⟨c', k1, k2⟩
    have hd : detachedCaller (p.finite j ω).2.1 c e = freshCaller (p.finite j ω).2.1 e.child true := by simp [detachedCaller, q4]
    rw [hd] at q9
    cases q9.symm.trans k1
    exact ⟨l, z, e, s, runs, q2, q3, q4, q9, q5, q6, k2⟩
  · filter_upwards [key (ε / 2) (by positivity), g.base.ring a (ε / 2) (by positivity), g.base.scale.eventually_gt_atTop 0]
      with j ⟨l, z, e, s, runs, c, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ h5 hP
    rw [q4] at q10
    have := P1481.outer_near hP q10 (h5 e (List.mem_of_getElem? q3) s runs q4)
    rw [q6]; linarith

/-- **Outer ends** of the slice of a face or chunk request. -/
theorem outer_ends (hl : Legal p ω m h) {i : ℕ} {r n κ} (hi : (mosaicRequests h)[i]? = some r) (hr : FaceLike r n κ) :
    ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerStart =
        ⌊((panelAt p ω m h i r j).outer : ℝ) * (P1514.cuts m r).1⌋₊ ∧
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).outerStop =
        ⌊((panelAt p ω m h i r j).outer : ℝ) * (P1514.cuts m r).2⌋₊ := by
  filter_upwards [hl.at hi] with j hj
  obtain ⟨-, -, -, k, z, e, s, runs, q1, q2, q3, q4, q5, q6, -⟩ := P1481.face_read hr hj
  have hfirst : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).first = k := by
    have hjump : mosaicJump (p.finite j ω) n (p.scale j) κ true (m.2[i]?.getD 0) = some (k, e) := by simp [mosaicJump, q1, q3]
    rcases hr with rfl | ⟨t, u, rfl⟩ <;> simp [readMosaicPiece, MosaicRequest.address, hjump]
  have ha : r.address = n := by rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl
  have hring : P865.isRing r = true := by rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl
  have := P1514.ring_outer hring hj (e := e) (side := s) (runs := runs) (by rw [ha, hfirst]; exact q3) q4
  rw [show (panelAt p ω m h i r j).outer = runs.length from (congrArg _ q6).trans q5]
  exact this

end CriticalFK.P1867
#print axioms CriticalFK.P1867.child_ev
#print axioms CriticalFK.P1867.outer_ends
