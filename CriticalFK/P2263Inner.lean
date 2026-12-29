import CriticalFK.P2263Rings

/-! P2263, part 6: the inner side of a slice of a designated ring, on the rim of the inside: one arc, read backwards from the root, empty or long. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647
open P2254 (Clear Wn lw)
open P1681 (Piece Legit ringNum ringLen ring_limits ringNum_chunk ringLen_chunk Reach)
open P1648 (rimB rimB_eq disk_inj inner_mono face_read ring_side ring_times ringTimes back_rel)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}
variable (E : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- **The inner side of a slice** on the rim of the inside. -/
theorem inner_long (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    Rimmed p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have T := E.gen.env.set
  have C := E.kk n'
  have RO := P1648.inner_rim E.gen.env hi hr hn' hb
  have hh : Here p ω n' := RO.here
  obtain ⟨s, hs⟩ := ring_side E.gen.env hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  obtain ⟨o1, o2, o3⟩ := ring_order E.marks hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length ∧
      q.2.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ ∃ c, mosaicCaller (p.finite j ω) n' = some c ∧ c.disk.boundary.Nodup ∧ c.disk.boundary.length = q.1 ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc c.disk.boundary (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1)).zipIdx := by
    filter_upwards [hb, hs, T.legal.at hi, trace_pos E.gen.env hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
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
    refine ⟨(runs.sum, _, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, rfl, hall.symm, rfl, rfl, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le, _, hc, ?_, ?_, ?_⟩
    · exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [P656.boundary_length, hd, hsum]
    · rw [hd]; exact k6
  obtain ⟨q, G⟩ := G.choice
  have eN : ∀ᶠ j in atTop, ((q j).1 : ℤ) = rimLen (p.finite j ω) n' := by
    filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, _, _, _, c, h2, _, h3, _⟩
    rw [rimLen_eq h2, ← P656.boundary_length, h3]
  have kN : KK p ω h m n' fun j => ((q j).1 : ℤ) := C.congr (seen_rim T hh) (eN.mono fun j hj => hj.symm)
  have k1 : KK p ω h m n' fun j => ((q j).2.1 : ℤ) := by
    refine C.congr (C.sub kN (seen_ring T c1 (y := fun j => ((q j).1 : ℤ) - (q j).2.1) ?_)) (.of_forall fun j => by ring)
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, _, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, h4]⟩
  have k2 : KK p ω h m n' fun j => ((q j).2.2 : ℤ) := by
    refine C.congr (C.sub kN (seen_ring T c2 (y := fun j => ((q j).1 : ℤ) - (q j).2.2) ?_)) (.of_forall fun j => by ring)
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, _, _, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, h4]⟩
  -- one end
  have ab : ∀ (y : ℕ → ℕ) (t : MosaicTime), RingCut h i r.address t → KK p ω h m n' (fun j => (y j : ℤ)) →
      (∀ᶠ j in atTop, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ (q j).1 = innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length ∧
        y j = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) → Ab p ω h m n' fun j => (y j : ℤ) := by
    intro y t hc hk H
    refine ab_num hk ?_
    rcases ring_ends E.marks.legal hc with rfl | rfl | ⟨ε, a, b, hr', ht, hneu⟩
    · exact .inl (H.mono fun j ⟨z, e, runs, _, _, _, h4⟩ => by simp [h4, mosaicTime, innerBefore])
    · refine .inr (.inl ?_)
      filter_upwards [H, eN] with j ⟨z, e, runs, _, _, h3, h4⟩ h5
      rw [← h5, h4, h3]; simp [mosaicTime]
    · refine .inr (.inr ⟨true, i, t, ⟨⟨_, hr', .inr ⟨_, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu,
        .inside E.marks.ready hr' (H.mono fun j ⟨z, e, runs, h1, h2, _⟩ => ⟨z, e, h1, by rw [h2]; rfl⟩)⟩, ?_⟩)
      filter_upwards [H] with j ⟨z, e, runs, h1, h2, _, h4⟩
      rw [ringNum_chunk hr' h1.1 h2, h4]
  have a1 := ab (fun j => (q j).2.1) _ c1 k1 (G.mono fun j ⟨z, e, runs, h1, h2, _, h3, h4, _⟩ => ⟨z, e, runs, h1, h2, h3, h4⟩)
  have a2 := ab (fun j => (q j).2.2) _ c2 k2 (G.mono fun j ⟨z, e, runs, h1, h2, _, h3, _, h4, _⟩ => ⟨z, e, runs, h1, h2, h3, h4⟩)
  have Q : Cutn p.scale (fun j => rimLen (p.finite j ω) n') (fun j => ((q j).2.1 : ℤ)) fun j => ((q j).2.2 : ℤ) := by
    refine ⟨?_, ?_⟩
    · cases r with
      | face n ε =>
        obtain ⟨y, hy, l1⟩ := rim_limit E.marks.ready hh
        refine ⟨y, 0, 1, hy, le_rfl, one_pos, le_rfl, l1, ?_, ?_⟩
        · rw [mul_zero]
          refine tendsto_const_nhds.congr' (G.mono fun j ⟨z, e, runs, _, _, _, _, h4, _⟩ => ?_)
          simp [h4, ringTimes, mosaicTime, innerBefore]
        · rw [mul_one]
          refine l1.congr' ?_
          filter_upwards [G, eN] with j ⟨z, e, runs, _, _, _, h3, _, h4, _⟩ h5
          rw [← h5, h4, h3]; simp [ringTimes, mosaicTime]
      | chunk n ε a b =>
        obtain ⟨y, hy, l1, l2⟩ := ring_limits E.marks.ready E.marks.slice E.marks.legal hi (.inr ⟨n, ε, a, b, rfl⟩)
        refine ⟨y, _, _, hy, o1, o2, o3, ?_, (l2 true a o1 (o2.le.trans o3)).congr' ?_, (l2 true b (o1.trans o2.le) o3).congr' ?_⟩
        · have := l2 true .stop (by simp [mosaicTime]) (by simp [mosaicTime])
          rw [show mosaicTime m .stop = 1 from rfl, mul_one] at this
          refine this.congr' ?_
          filter_upwards [G, eN] with j ⟨z, e, runs, h1, h2, _, h3, _⟩ h5
          rw [← h5, h3, ringNum_chunk hi h1.1 h2]; simp [mosaicTime]
        · filter_upwards [G] with j ⟨z, e, runs, h1, h2, _, _, h3, _⟩
          rw [h3, ringNum_chunk hi h1.1 h2]; rfl
        · filter_upwards [G] with j ⟨z, e, runs, h1, h2, _, _, _, h3, _⟩
          rw [h3, ringNum_chunk hi h1.1 h2]; rfl
      | _ => simp [isRing] at hr
    · filter_upwards [G, eN] with j ⟨z, e, runs, _, _, _, _, _, _, h1, h2, _⟩ h3
      omega
  by_cases h0 : s = .left
  · refine rim_back E Q a1 a2 RO ?_
    filter_upwards [G, eN] with j ⟨z, e, runs, _, _, _, _, _, _, h1, h2, c, h3, h4, h5, h6⟩ h7 c' h8 k d
    cases h3.symm.trans h8
    simp only [h0, ite_true] at h6
    rw [← h7]
    exact back_rel h4 h5 h2 h6 k d
  · have neg : ∀ {A : ℕ → ℤ}, Ab p ω h m n' A → Ab p ω h m n' fun j => rimLen (p.finite j ω) n' - A j := fun hA => (neg_ab E hh hA 1).congr (.of_forall fun j => by ring)
    refine rim_back E Q.flip (neg a2) (neg a1) RO ?_
    filter_upwards [G, eN] with j ⟨z, e, runs, _, _, _, _, _, _, h1, h2, c, h3, h4, h5, h6⟩ h7 c' h8 k d
    cases h3.symm.trans h8
    simp only [h0, ite_false] at h6
    rw [← h7, ← Nat.cast_sub h2, ← Nat.cast_sub (h1.trans h2)]
    exact back_rel h4 h5 (Nat.sub_le _ _) h6 k d

end CriticalFK.P2263
#print axioms CriticalFK.P2263.inner_long
