import CriticalFK.P1649Jump
import CriticalFK.P1649Arcs
import CriticalFK.P1648Outer

/-! P1649: whole rims, the two sides of the central slices and the inner sides of the other slices are good. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1374
open P1645 (Here)

theorem rimM_of {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {y : ℕ → ℤ} (H : Mark X P h m n none y)
    (hb : ∀ᶠ j in atTop, 0 ≤ y j ∧ y j ≤ rimLen (X j) n) : RimM X P h m n y :=
  ⟨y, 0, H, .of_forall fun j => by simp, 0, hb.mono fun j h => by simpa using h⟩

theorem arc_whole (B : List ℕ) : P965.arc B id 0 B.length = B := by
  apply List.ext_getElem
  · simp [P965.arc]
  · intro k h1 h2
    simp [P965.arc, List.getElem?_eq_getElem h2]

theorem rim_length {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) : c.disk.boundary.length = rimLen x n := by
  simp [rimLen, hc]

theorem child_fresh {k : ℕ} {x : FiniteSample k} {c} {a : PeelEvent (ST1.representative x.1.1)} {s runs} (h : a.step = .face s runs) :
    (detachedCaller x c a).fresh = true := by
  unfold detachedCaller; rw [h]; rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}
local notation "XX" => fun j => p.finite j ω

/-- An output of an unknown number. -/
theorem lab_read (i : ℕ) (b : Bool) (k j : ℕ) (hi : (mosaicRequests h)[i]? = none) : lab p ω h m i b k j = [] := by
  have : chartInterface (p.finite j ω) (p.scale j) h m (i, b, k) = [] := by
    have hget : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = none := by
      simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hi, Option.map_none]
    unfold chartInterface
    dsimp only
    rw [hget]
  rw [lab, this]; rfl

/-- **All terminals.** -/
theorem Env.terminal (E : Env p ω m h) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i false k) := by
  have hb : Base0 h n := .of hi (by rintro ⟨_, _, h⟩; cases h) (by simp)
  have hn : n ∈ Names p ω h m := .inl hb
  have C := E.ctx
  have ct : IsCut h n t := .stop (List.mem_of_getElem? hi)
  obtain ⟨g, hg⟩ := P1647.fresh_fixed E.seen hb.named
  by_cases h1 : g
  swap
  · exact E.stop hi k (hg.mono fun j hj h2 => h1 (hj.1 h2.2))
  by_cases h2 : ∀ᶠ j in atTop, stp XX p.scale h m n t j ≠ 0
  · exact E.stop hi k (h2.mono fun j hj h3 => hj h3.1)
  have h3 : ∀ᶠ j in atTop, stp XX p.scale h m n t j = 0 := by
    rcases E.late.order (E.late.here0 hb) .start ct with o | o
    · exact absurd (o.mono fun j hj => (Nat.zero_le _ |>.trans_lt hj).ne') h2
    · exact o.mono fun j hj => by have : stp XX p.scale h m n .start j = 0 := rfl
                                  omega
  have e : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ lab p ω h m i false k j = (([c.disk.boundary.zipIdx][k]?).getD []).map Prod.fst := by
    filter_upwards [h3, hg, C.alive n hn] with j h4 h5 ⟨⟨c, hc⟩, _⟩
    obtain ⟨z, hz, hd⟩ := P1648.zero_state hc
    refine ⟨c, hc, ?_⟩
    rw [lab, stop_ports hi k _ _ (z := z) (by rw [← hz]; exact congrArg _ h4), ite_eq_left ⟨h4, h5.2 h1⟩, hd]
  have r0 : ∀ j, (0 : ℤ) ≤ rimLen (p.finite j ω) n := fun j => by unfold rimLen; cases mosaicCaller (p.finite j ω) n <;> simp
  rcases k with - | k
  · refine Good.arc C hn (A := fun _ => 0) (B := fun j => rimLen (p.finite j ω) n) ⟨rimM_of (.zero n) (.of_forall fun j => ⟨le_rfl, r0 j⟩), rimM_of (.full n) (.of_forall fun j => ⟨r0 j, le_rfl⟩),
      .of_forall fun j => ⟨le_rfl, by omega, by omega, .inl le_rfl⟩⟩ ?_
    filter_upwards [e] with j ⟨c, hc, h4⟩
    have := arc_forward hc (lo := 0) le_rfl (Nat.zero_le _)
    rw [arc_whole, rim_length hc] at this
    rw [h4]
    simpa using this
  · exact Good.nil.congr (e.mono fun j ⟨c, _, h4⟩ => by rw [h4]; rfl)

/-- **Slices of the central ring.** -/
theorem Env.central (E : Env p ω m h) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b)) (k : ℕ) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i true k) := by
  have C := E.ctx
  have hm := List.mem_of_getElem? hi
  have n0 : [] ∈ Names p ω h m := .inl (.inl rfl)
  have n1 : [0] ∈ Names p ω h m := .inl (.inr (.inl rfl))
  have hP := P1645.palm_blue E.seen.set.ready
  have e : ∀ᶠ j in atTop, ∃ pair c c', embeddedCut (markedLoop (p.finite j ω)) = some pair ∧ mosaicCaller (p.finite j ω) [] = some c ∧ c.disk = pair.1 ∧
      mosaicCaller (p.finite j ω) [0] = some c' ∧ c'.disk = pair.2 ∧ c'.fresh = true := by
    filter_upwards [P1648.central_ev E.seen hi] with j ⟨pair, c, c', h1, h2, h3, _, h4, h5, _⟩
    refine ⟨pair, c, c', h1, h2, h3, h4, h5, ?_⟩
    obtain ⟨pair', hp, hc⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller (p.finite j ω) [0] = some c' from h4)
    obtain rfl := Option.some.inj hc
    rfl
  have cr : ∀ᶠ j in atTop, ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ < ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmBlue (p.finite j ω) ∧ ∀ k, chartInterface (p.finite j ω) (p.scale j) h m (i, true, k + 2) = [] := by
    filter_upwards [e, E.late.legal.at hi] with j ⟨pair, c, c', hp, _⟩ hv
    obtain ⟨k1, k2, -, -, k3⟩ := P1648.central_read hi hv hp
    exact ⟨k1, k2, k3⟩
  rcases k with - | - | k
  · refine Good.arc C n0 (A := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊) (B := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)
      ⟨rimM_of (.blue hm (.inl rfl)) ?_, rimM_of (.blue hm (.inr rfl)) ?_, ?_⟩ ?_
    · filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3; omega
    · filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3; omega
    · filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3; omega
    · filter_upwards [e, E.late.legal.at hi, hP] with j ⟨pair, c, c', hp, h1, h2, _⟩ hv h3
      obtain ⟨k1, k2, k3, -⟩ := P1648.central_read hi hv hp
      have := arc_forward h1 (lo := ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊) (hi := ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)
        (by have h4 := rim_length h1; rw [h3.1] at h4; omega) k1.le
      rw [lab, k3, List.zipIdx_map_fst, ← h2]; exact this
  · have fs := (E.late.fresh_source (E.here n1) (e.mono fun j ⟨_, _, c', _, _, _, h, _, h'⟩ => ⟨c', h, h'⟩)).1.eventually_gt_atTop 0
    have in1 : ∀ᶠ j in atTop, innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ ≤
        innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
        innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmRed (p.finite j ω) := by
      filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3
      exact ⟨P1648.inner_mono _ h1.le, (P1648.inner_mono _ h2).trans h3.2.2.le⟩
    have G : Good XX p.scale h m (Names p ω h m) fun j => (lab p ω h m i true 1 j).reverse := by
      refine Good.arc C n1 (A := fun j => (palmRed (p.finite j ω) : ℤ) - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ + 1)
        (B := fun j => (palmRed (p.finite j ω) : ℤ) - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ + 1)
        ⟨(rimM_of (.red hm (.inr rfl)) ?_).add 1, (rimM_of (.red hm (.inl rfl)) ?_).add 1, ?_⟩ ?_
      · filter_upwards [in1, hP] with j h1 h3; omega
      · filter_upwards [in1, hP] with j h1 h3; omega
      · filter_upwards [in1, hP, fs] with j h1 h3 h4; omega
      · filter_upwards [e, E.late.legal.at hi, hP, in1] with j ⟨pair, c, c', hp, _, _, h1, h2, _⟩ hv h3 h4
        obtain ⟨k1, k2, -, k3, -⟩ := P1648.central_read hi hv hp
        have := arc_backward h1 (R := palmRed (p.finite j ω)) (by have h5 := rim_length h1; rw [h3.2.1] at h5; exact_mod_cast h5) h4.2 h4.1
        rw [lab, k3, List.zipIdx_map_fst, ← h2]; exact this
    exact G.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)
  · exact Good.nil.congr (cr.mono fun j ⟨_, _, h⟩ => by rw [lab, h]; rfl)

/-- **The inner sides of the other slices.** -/
theorem Env.inner (E : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i true 1) := by
  have hj := (ring_jump hr).1
  have C := E.ctx
  have hb : Base0 h r.address := Base0.of hi (by rintro ⟨_, _, rfl⟩; cases hr) (by rintro a rfl; cases hr)
  set n' := P873.child r.address (kid p ω h m r.address i)
  have hn' : n' ∈ Names p ω h m := .inr ⟨i, r, hi, hj, hb, rfl⟩
  obtain ⟨s, hs⟩ := P1648.ring_side E.seen hi hr
  obtain ⟨c1, c2, hcut⟩ := P1648.ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs c, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (P1648.ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (P1648.ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ mosaicCaller (p.finite j ω) n' = some c ∧ c.fresh = true ∧ c.disk.boundary.length = q.1 ∧
      lab p ω h m i true 1 j = P965.arc c.disk.boundary (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1) := by
    filter_upwards [(E.kid_ok hi hj hb).born, hs, E.late.legal.at hi] with j ⟨z, e, h1, _⟩ h2 hv
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := P1648.face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    have h1' := h1
    obtain ⟨-, c0, hc0, hc⟩ := h1
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((P1645.step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, _, h1', h5, rfl, rfl, rfl, P1648.inner_mono _ k4.le, (P1648.inner_mono _ k5).trans hall.le, hc, child_fresh h5, ?_, ?_⟩
    · rw [P656.boundary_length, hd, hsum]
    · rw [lab, k6, List.zipIdx_map_fst, hd]; rfl
  obtain ⟨q, G⟩ := G.choice
  have fs := (E.late.fresh_source (E.here hn') (G.mono fun j ⟨_, _, _, c, _, _, _, _, _, _, _, h, h', _⟩ => ⟨c, h, h'⟩)).1.eventually_gt_atTop 0
  have hR : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = (q j).1 := G.mono fun j ⟨_, _, _, c, _, _, _, _, _, _, _, h, _, h', _⟩ => by rw [← rim_length h, h']
  have hq : ∀ᶠ j in atTop, (q j).2.1 ≤ (q j).2.2 ∧ (q j).2.2 ≤ (q j).1 := G.mono fun j ⟨_, _, _, c, _, _, _, _, _, h, h', _⟩ => ⟨h, h'⟩
  have m1 : RimM XX p.scale h m n' (fun j => ((q j).1 : ℤ) - (q j).2.1) := rimM_of (.ring c1 (G.mono fun j ⟨z, e, runs, c, a1, a2, a3, a4, a5, _⟩ =>
    ⟨z, e, s, runs, a1, a2, by rw [a3, a4]⟩)) (by filter_upwards [hR, hq] with j a b; omega)
  have m2 : RimM XX p.scale h m n' (fun j => ((q j).1 : ℤ) - (q j).2.2) := rimM_of (.ring c2 (G.mono fun j ⟨z, e, runs, c, a1, a2, a3, a4, a5, _⟩ =>
    ⟨z, e, s, runs, a1, a2, by rw [a3, a5]⟩)) (by filter_upwards [hR, hq] with j a b; omega)
  have m3 : RimM XX p.scale h m n' (fun j => ((q j).2.1 : ℤ)) := rimM_of (.inner c1 (G.mono fun j ⟨z, e, runs, c, a1, a2, a3, a4, a5, _⟩ =>
    ⟨z, e, s, runs, a1, a2, by rw [a4]⟩)) (by filter_upwards [hR, hq] with j a b; omega)
  have m4 : RimM XX p.scale h m n' (fun j => ((q j).2.2 : ℤ)) := rimM_of (.inner c2 (G.mono fun j ⟨z, e, runs, c, a1, a2, a3, a4, a5, _⟩ =>
    ⟨z, e, s, runs, a1, a2, by rw [a5]⟩)) (by filter_upwards [hR, hq] with j a b; omega)
  have K : Good XX p.scale h m (Names p ω h m) fun j => (lab p ω h m i true 1 j).reverse := by
    by_cases h0 : s = .left
    · refine Good.arc C hn' ⟨m2.add 1, m1.add 1, ?_⟩ ?_
      · filter_upwards [hR, hq, fs] with j a b c; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_left h0, ite_eq_left h0]
        exact arc_backward b3 b4 b2 b1
    · refine Good.arc C hn' ⟨m3.add 1, m4.add 1, ?_⟩ ?_
      · filter_upwards [hR, hq, fs] with j a b c; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_right h0, ite_eq_right h0]
        have := arc_backward b3 b4 (lo := (q j).1 - (q j).2.2) (hi := (q j).1 - (q j).2.1) (Nat.sub_le _ _) (by omega)
        convert this using 1 <;> omega
  exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P1649
