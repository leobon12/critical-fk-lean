import CriticalFK.P1338Cut
import CriticalFK.P1648Outer

/-! P1338: **the inner side of a slice of a ring, and the two sides of a slice of the central ring**, are runs on the rim of a fresh caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680
open P1681 (ringNum ringLen Legit Cuts Reach ringNum_chunk ringNum_central)

/-- Places on the unrolled rim, read forwards. -/
theorem fwd_mod {B : List ℕ} {S : List (ℕ × ℕ)} (hB : B.Nodup) {N : ℤ} (hN : (B.length : ℤ) = N) (h0 : 0 < N) {u w : ℕ} (hw : w ≤ B.length)
    (hS : S = (arc B id u w).zipIdx) (k : ℤ) : (∃ d, Rel B S (k % N) d) ↔ ∃ i : ℤ, (u : ℤ) ≤ k + i * N ∧ k + i * N < w := by
  simp only [fwd_rel hB hw hS]
  have b := Int.emod_nonneg k h0.ne'
  have b' := Int.emod_lt_of_pos k h0
  have e := Int.emod_add_mul_ediv k N
  constructor
  · rintro ⟨d, h1, h2, -⟩
    exact ⟨-(k / N), by rw [neg_mul, mul_comm]; omega, by rw [neg_mul, mul_comm]; omega⟩
  · rintro ⟨i, h1, h2⟩
    have h3 : k + i * N = k % N := by
      rw [← Int.emod_eq_of_lt (a := k + i * N) (b := N) (by omega) (by omega), Int.add_mul_emod_self_right]
    exact ⟨_, by omega, by omega, rfl⟩

/-- Places on the unrolled rim, read backwards. -/
theorem back_mod {B : List ℕ} {S : List (ℕ × ℕ)} (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (h0 : 0 < N) (hw : w ≤ N)
    (hS : S = (arc B (fun r => (N - r) % N) u w).zipIdx) (k : ℤ) :
    (∃ d, Rel B S (k % N) d) ↔ ∃ i : ℤ, (N : ℤ) - w + 1 ≤ k + i * N ∧ k + i * N < (N : ℤ) - u + 1 := by
  simp only [back_rel hB hN hw hS]
  have h0' : (0 : ℤ) < N := by exact_mod_cast h0
  have b := Int.emod_nonneg k h0'.ne'
  have b' := Int.emod_lt_of_pos k h0'
  have e := Int.emod_add_mul_ediv k N
  constructor
  · rintro ⟨d, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
    · exact ⟨-(k / N), by rw [neg_mul, mul_comm]; omega, by rw [neg_mul, mul_comm]; omega⟩
    · exact ⟨-(k / N) + 1, by rw [add_mul, neg_mul, mul_comm, one_mul]; omega, by rw [add_mul, neg_mul, mul_comm, one_mul]; omega⟩
  · rintro ⟨i, h1, h2⟩
    have h4 : (k + i * N) % N = k % N := Int.add_mul_emod_self_right ..
    rcases lt_or_ge (k + i * N) N with h5 | h5
    · rw [Int.emod_eq_of_lt (by omega) h5] at h4
      exact ⟨_, .inl ⟨by omega, by omega, rfl⟩⟩
    · have h6 : k + i * N = N := by omega
      rw [h6, Int.emod_self] at h4
      exact ⟨_, .inr ⟨by omega, by omega, rfl⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

theorem onRim_iff {S : ℕ → List (ℕ × ℕ)} {j : ℕ} {c} (hc : mosaicCaller (p.finite j ω) n = some c) {k d : ℤ} :
    OnRim p ω S n j k d ↔ Rel c.disk.boundary (S j) k d :=
  ⟨fun ⟨c', h1, h2⟩ => by cases hc.symm.trans h1; exact h2, fun h => ⟨c, hc, h⟩⟩

theorem floor_time {N : ℕ} {a b : ℝ} (h : ⌊(N : ℝ) * a⌋₊ < ⌊(N : ℝ) * b⌋₊) : a < b := by
  by_contra hab
  exact absurd (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hab) (Nat.cast_nonneg N))) (not_le.2 h)

/-- **An inner number** at the inside of the ring. -/
theorem inner_cut (G : Good p ω h m) {i : ℕ} {t : MosaicTime} (hc : RingCut h i n t) {l : ℝ}
    (hlim : Tendsto (fun j => (rimLen (p.finite j ω) n' : ℝ) / p.scale j) atTop (𝓝 l)) {q : Sq}
    (hq : ∀ᶠ j in atTop, ∃ z e s runs, BornAt (p.finite j ω) (p.scale j) h m n n' i z e ∧ e.step = .face s runs ∧ (runs.sum : ℤ) = rimLen (p.finite j ω) n' ∧
      innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum ∧
      q j = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) :
    InCut p ω h m n' l q (mosaicTime m t) := by
  have Z := G.env.set
  have K := cls Z n'
  have hn' : Here p ω n' := hq.mono fun j ⟨z, e, s, runs, ⟨h1, c, _, hc⟩, _⟩ => ⟨_, hc⟩
  have kq : KK p ω h m n' q := by
    refine K.congr (K.sub (seen_rim Z hn') (seen_ring Z hc (y := fun j => rimLen (p.finite j ω) n' - q j) ?_)) (.of_forall fun j => by ring)
    filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, h3, h4, h5⟩
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, h5]⟩
  rcases ring_ends Z.legal hc with rfl | rfl | ⟨ε, a, b, hr, ht, hneu⟩
  · refine InCut.zero.congr ?_
    filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, h3, h4, h5⟩
    rw [h5]; simp [mosaicTime, innerBefore]
  · refine (G.full hn' hlim).congr ?_
    filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, h3, h4, h5⟩
    rw [h5, ← h3]; simp [mosaicTime, h4]
  · have hl : Legit p ω h n' (1, true, i, t) := by
      refine ⟨⟨_, hr, .inr ⟨_, _, _, _, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, Reach.inside G.line.ready hr ?_⟩
      filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, _⟩
      exact ⟨z, e, h1, by rw [h2]; rfl⟩
    have e1 : ∀ᶠ j in atTop, (ringNum (p.finite j ω) (p.scale j) h m true i t : ℤ) = q j := by
      filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, h3, h4, h5⟩
      rw [ringNum_chunk hr h1.1 h2, h5]
    refine (G.mark hl ?_ hlim (K.congr kq (e1.mono fun j hj => hj.symm))).congr e1
    filter_upwards [hq] with j ⟨z, e, s, runs, h1, h2, h3, h4, h5⟩
    rw [ringNum_chunk hr h1.1 h2, ← h3]; simp [mosaicTime, h4]

/-- **The inner side of a slice.** -/
theorem inner_fat (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    FatF p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have E := G.env
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ok := inner_rim E hi hr hn' hb
  obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready ok.here
  have A : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ, ∃ z e runs c, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧
      mosaicCaller (p.finite j ω) n' = some c ∧ c.fresh = true ∧
      (runs.sum : ℤ) = rimLen (p.finite j ω) n' ∧ innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum ∧
      q.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      mosaicTime m (ringTimes r).1 < mosaicTime m (ringTimes r).2 ∧ q.2 ≤ runs.sum ∧ q.1 ≤ q.2 ∧ c.disk.boundary.Nodup ∧ c.disk.boundary.length = runs.sum ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc c.disk.boundary (fun k => (runs.sum - k) % runs.sum)
        (if s = .left then q.1 else runs.sum - q.2) (if s = .left then q.2 else runs.sum - q.1)).zipIdx := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(_, _), z, e, runs, _, ⟨k1, c0, hc0, hc⟩, h5, hc, ?_, ?_, hall, rfl, rfl, floor_time k4, (inner_mono _ k5).trans hall.le, inner_mono _ k4.le, ?_, ?_, ?_⟩
    · unfold detachedCaller; rw [h5]; rfl
    · rw [rimLen_eq hc, hd, hsum]
    · exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [P656.boundary_length, hd, hsum]
    · rw [hd]; exact k6
  obtain ⟨q, A⟩ := A.choice
  have C1 : InCut p ω h m n' l (fun j => ((q j).1 : ℤ)) (mosaicTime m (ringTimes r).1) := inner_cut G c1 hlim (by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact ⟨z, e, s, runs, h1, h2, h5, h6, by rw [h7]⟩)
  have C2 : InCut p ω h m n' l (fun j => ((q j).2 : ℤ)) (mosaicTime m (ringTimes r).2) := inner_cut G c2 hlim (by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact ⟨z, e, s, runs, h1, h2, h5, h6, by rw [h8]⟩)
  have hθ : mosaicTime m (ringTimes r).1 < mosaicTime m (ringTimes r).2 := by
    obtain ⟨j, z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := A.exists; exact h9
  have hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n' = some d ∧ d.fresh = true := by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, _⟩; exact ⟨c, h3, h4⟩
  have top := G.rim_top ok.here 1
  have hq : ∀ᶠ j in atTop, (0 : ℤ) ≤ (q j).1 ∧ ((q j).2 : ℤ) ≤ rimLen (p.finite j ω) n' := by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩; rw [← h5]; omega
  by_cases h0 : s = .left
  · refine FatF.arc G ok hfr hl hlim C1 C2 hθ (a := fun j => rimLen (p.finite j ω) n' - (q j).2 + 1) (b := fun j => rimLen (p.finite j ω) n' - (q j).1 + 1)
      (c := 1) (by norm_num) (.inr ⟨.of_forall fun _ => rfl, .of_forall fun _ => rfl⟩) hq ?_
    filter_upwards [A, top] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ht k
    simp only [h0, ite_true] at h14
    simp only [onRim_iff h3, ← h5]
    exact back_mod h12 h13 (by omega) h10 h14 k
  · refine FatF.arc G ok hfr hl hlim C1 C2 hθ (a := fun j => (q j).1 + 1) (b := fun j => (q j).2 + 1)
      (c := 1) (by norm_num) (.inl ⟨.of_forall fun _ => rfl, .of_forall fun _ => rfl⟩) hq ?_
    filter_upwards [A, top] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ht k
    simp only [h0, ite_false] at h14
    simp only [onRim_iff h3, ← h5]
    rw [back_mod h12 h13 (by omega) (by omega) h14 k, Nat.cast_sub h10, Nat.cast_sub (h11.trans h10)]
    refine exists_congr fun i => ?_
    omega

/-- **The two sides of a slice of the central ring.** -/
theorem central_fat (G : Good p ω h m) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b)) :
    FatF p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] ∧
    FatF p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  have E := G.env
  have Z := E.set
  have hm := List.mem_of_getElem? hi
  have hh := here_root Z.ready
  have pb := palm_blue Z.ready
  have K0 := cls Z []
  have K1 := cls Z [0]
  have cut : ∀ t, t = a ∨ t = b → (∀ l, Tendsto (fun j => (rimLen (p.finite j ω) [] : ℝ) / p.scale j) atTop (𝓝 l) →
      InCut p ω h m [] l (fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊) (mosaicTime m t)) ∧
      ∀ l, Tendsto (fun j => (rimLen (p.finite j ω) [0] : ℝ) / p.scale j) atTop (𝓝 l) →
      InCut p ω h m [0] l (fun j => innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊) (mosaicTime m t) := by
    intro t ht
    have kr : KK p ω h m [0] fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) :=
      K1.congr (K1.sub ((seen_rim Z hh.2).congr (pb.mono fun j hj => hj.2.1)) (seen_red Z hm ht)) (.of_forall fun j => by ring)
    rcases central_ends Z.legal hm ht with rfl | rfl | hneu
    · exact ⟨fun l hl => InCut.zero.congr (.of_forall fun j => by simp [mosaicTime]),
        fun l hl => InCut.zero.congr (.of_forall fun j => by simp [mosaicTime, innerBefore])⟩
    · exact ⟨fun l hl => (G.full hh.1 hl).congr (pb.mono fun j hj => by simp [mosaicTime, hj.1]),
        fun l hl => (G.full hh.2 hl).congr (pb.mono fun j hj => by simp [mosaicTime, hj.2.1, hj.2.2])⟩
    · have R := Reach.root (p := p) (ω := ω) hi
      have T : ∃ r, (mosaicRequests h)[i]? = some r ∧ Cuts r ∧ t ∈ r.times := ⟨_, hi, .inl ⟨_, _, rfl⟩, by simpa [MosaicRequest.times] using ht⟩
      have e0 : ∀ t j, (ringNum (p.finite j ω) (p.scale j) h m false i t : ℤ) = ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun t j => by
        simp [ringNum, P1681.ringLen_central hi]
      have e1 : ∀ t j, (ringNum (p.finite j ω) (p.scale j) h m true i t : ℤ) =
          innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun t j => by rw [ringNum_central hi]
      constructor
      · intro l hl
        refine (G.mark (b := false) (i := i) (t := t) ⟨T, hneu, R.1⟩ (pb.mono fun j hj => ?_) hl (K0.congr (seen_blue Z hm ht) (.of_forall fun j => (e0 t j).symm))).congr
          (.of_forall fun j => e0 t j)
        rw [e0, hj.1]; simp [mosaicTime]
      · intro l hl
        refine (G.mark (b := true) (i := i) (t := t) ⟨T, hneu, R.2⟩ (pb.mono fun j hj => ?_) hl (K1.congr kr (.of_forall fun j => (e1 t j).symm))).congr
          (.of_forall fun j => e1 t j)
        rw [e1, hj.2.1]; simp [mosaicTime, hj.2.2]
  have A : ∀ᶠ j in atTop, ∃ c c', mosaicCaller (p.finite j ω) [] = some c ∧ c.fresh = true ∧ mosaicCaller (p.finite j ω) [0] = some c' ∧ c'.fresh = true ∧
      c.disk.boundary.Nodup ∧ c'.disk.boundary.Nodup ∧ c.disk.boundary.length = palmBlue (p.finite j ω) ∧ c'.disk.boundary.length = palmRed (p.finite j ω) ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ < ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmBlue (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) = (arc c.disk.boundary id ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊
        ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊).zipIdx ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc c'.disk.boundary (fun r => (palmRed (p.finite j ω) - r) % palmRed (p.finite j ω))
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)).zipIdx := by
    filter_upwards [trace_pos E (n := []) (.inl rfl), trace_pos E (n := [0]) (.inr (.inl rfl)), E.set.legal.at hi] with j ⟨c, h1, h2⟩ ⟨c', h3, h4⟩ hv
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller (p.finite j ω) [] = some c from h1)
    obtain ⟨k1, k2, k3, k4, -⟩ := central_read hi hv hp
    have q1 : mosaicCaller (p.finite j ω) [] = some (freshCaller (p.finite j ω).2.1 pair.1 true) := by unfold mosaicCaller; rw [hp]; rfl
    have q2 : mosaicCaller (p.finite j ω) [0] = some (freshCaller (p.finite j ω).2.1 pair.2 true) := by unfold mosaicCaller; rw [hp]; rfl
    cases h1.symm.trans q1; cases h3.symm.trans q2
    refine ⟨_, _, q1, rfl, q2, rfl, P656.boundary_nodup _ (disk_inj h1 h2), P656.boundary_nodup _ (disk_inj h3 h4), ?_, ?_, k1, k2, k3, k4⟩
    · rw [P656.boundary_length]; exact (P874.central_split _ hp).2.1
    · rw [P656.boundary_length]; exact (P874.central_split _ hp).2.2.1
  have hθ : mosaicTime m a < mosaicTime m b := by
    obtain ⟨j, c, c', _, _, _, _, _, _, _, _, h1, _⟩ := A.exists; exact floor_time h1
  constructor
  · obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready hh.1
    refine FatF.arc G (blue_rim E hi).1 (A.mono fun j ⟨c, c', h1, h2, _⟩ => ⟨c, h1, h2⟩) hl hlim ((cut a (.inl rfl)).1 l hlim) ((cut b (.inr rfl)).1 l hlim) hθ
      (a := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊) (b := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)
      (c := 0) (by norm_num) (.inl ⟨.of_forall fun _ => by simp, .of_forall fun _ => by simp⟩) ?_ ?_
    · filter_upwards [A, pb] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hj; rw [hj.1]; omega
    · filter_upwards [A, pb, G.rim_top hh.1 1] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hj ht k
      simp only [onRim_iff h1]
      exact fwd_mod h5 (by rw [h7, hj.1]) (by omega) (by omega) h11 k
  · obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready hh.2
    refine FatF.arc G (red_rim E hi).1 (A.mono fun j ⟨c, c', h1, h2, h3, h4, _⟩ => ⟨c', h3, h4⟩) hl hlim ((cut a (.inl rfl)).2 l hlim) ((cut b (.inr rfl)).2 l hlim) hθ
      (a := fun j => rimLen (p.finite j ω) [0] - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ + 1)
      (b := fun j => rimLen (p.finite j ω) [0] - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ + 1)
      (c := 1) (by norm_num) (.inr ⟨.of_forall fun _ => rfl, .of_forall fun _ => rfl⟩) ?_ ?_
    · filter_upwards [A, pb] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hj
      have := (inner_mono (centralPanel (p.finite j ω)) h10).trans hj.2.2.le
      rw [hj.2.1]; omega
    · filter_upwards [A, pb, G.rim_top hh.2 1] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hj ht k
      have := (inner_mono (centralPanel (p.finite j ω)) h10).trans hj.2.2.le
      simp only [onRim_iff h3, hj.2.1]
      rw [hj.2.1] at ht
      exact back_mod h6 h8 (by omega) this h12 k

end CriticalFK.P1338
