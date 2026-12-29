import CriticalFK.P1939Slice
import CriticalFK.P1939Long

/-! P1939 (`P1885.Gap8`): **the inner side of a slice of a designated ring** (`inner_case`). It lies on the rim of the disk behind the ring, which is a fresh caller, and it is read backwards. The
consumers which see it lie below this disk (`P1933.under_inner`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1648 P1338 P1680 P1885 P1935
open P1884 (Smp Op)
open P1801 (Work prts IsEnd)
open P866 (rim)
open P873 (child)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named birthStep cuts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i u : ℕ} {r : MosaicRequest}

/-- The disk behind the ring, with its birth. -/
theorem behind (hS : P866.Steady c) (A : Smp c) (hop : Op c n i r) {z e} (hz : mosaicState A.x n (A.T i) = some z) (he : (mosaicTrace A.x n)[A.T i]? = some e) {w : ℕ}
    (hv : w ∈ e.child.boundary) (ho : w ∉ z.disk.boundary) (ha : Occurs (P865.reqs c) b) (hL : Liv c A.x A.P A.m b w) :
    ∃ u, Under (child n u) b ∧ rim A.x (child n u) = e.child.boundary ∧ A.T i = birthStep A.x n u := by
  obtain ⟨u, h1, h2⟩ := P1933.under_inner hS A hop.occ hz he hv ho ha hL
  refine ⟨u, h1, h2, ?_⟩
  obtain ⟨d, hd, hw⟩ := P1804.caller_of_rim (h2 ▸ hv : w ∈ rim A.x (child n u))
  obtain ⟨e2, c3, hc3, he2, hdisk, -⟩ := P1514.birth_data hd
  rw [hdisk] at hw
  obtain ⟨g, g1, g2⟩ := P1647.slot_of hv
  obtain ⟨g', g3, g4⟩ := P1647.slot_of hw
  obtain rfl := P656.sideNumber_injective (g2.trans g4.symm)
  by_contra hne
  exact Set.disjoint_left.1 (P872.at_disj hc3 hne) (P872.child_at hc3 he g1) (P872.child_at hc3 he2 g3)

/-- **A consumer below the disk behind the ring.** -/
theorem inner_use (Z : Site p ω m c) (hi0 : (P865.reqs c)[i]? = some r) (hr : isRing r = true) (hu : Under (child r.address u) b) (hB : Occurs (P865.reqs c) b) :
    ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, (Z.smp hj).T i = birthStep (p.finite j ω) r.address u → ∀ y, CEnd c (p.finite j ω) (p.scale j) m b y →
      ((y, 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y true) ∧
      ((y, ((Z.smp hj).I (i, true, 1)).length - 1 - 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y false) := by
  by_cases hf : ∃ᶠ j in atTop, ∃ hj : c.Realized (p.finite j ω) (p.scale j) m, (Z.smp hj).T i = birthStep (p.finite j ω) r.address u
  swap
  · exact (not_frequently.1 hf).mono fun j hj h1 h2 => (hj ⟨h1, h2⟩).elim
  have hK : Occurs (P865.reqs c) (child r.address u) := hB.up hu
  have hop : Op c r.address i r := ⟨hi0, rfl, .inr (P865.ring_jump hr).1⟩
  have hch := P1629.Normal.chains Z.normal
  obtain ⟨j0, hj0, hT0⟩ := hf.exists
  obtain ⟨i1, r1, hop1, hr1, hborn⟩ := P1884.born_op Z.steady hch hK hop.occ (Z.smp hj0)
  have hT : ∀ B : Smp c, B.T i = birthStep B.x r.address u := fun B => by
    rw [← (hborn B).2]
    exact (P1884.time_eq (A := Z.smp hj0) (B := B) Z.steady hop.1 hop1.1 rfl hop1.2.1 hop.moves hop1.moves).1 (hT0.trans (hborn (Z.smp hj0)).2.symm)
  have hkid : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) c.key.requests m r.address (child r.address u) i z e := by
    filter_upwards [Z.real] with j hj
    obtain ⟨⟨d, hd⟩, -⟩ := hborn (Z.smp hj)
    obtain ⟨c0, e0, k1, k2, rfl⟩ := P1647.birth_full hd
    obtain ⟨z, hz, -⟩ := P872.step_data k1 k2
    have c1 := (jump_cut hi0 rfl (P865.ring_jump hr).1 (Z.smp hj)).1
    rw [← hT (Z.smp hj)] at hz k2
    rw [c1] at hz k2
    exact ⟨z, e0, ⟨hz, k2⟩, c0, k1, hd⟩
  obtain ⟨h, hh0⟩ : ∃ h, h = c.key.requests := ⟨_, rfl⟩
  have G : Good p ω h m := hh0 ▸ Z.good
  have hi : (mosaicRequests h)[i]? = some r := hh0 ▸ hi0
  have hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address (child r.address u) i z e := hh0 ▸ hkid
  obtain ⟨n', hn0⟩ : ∃ n', n' = child r.address u := ⟨_, rfl⟩
  rw [← hn0] at hb hu
  have hn' : Named (mosaicRequests h) n' := .inr (.inr (by rw [hh0, hn0]; exact hK))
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
  have hfr : Fresh p ω n' := by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, _⟩; exact ⟨c, h3, h4⟩
  have E1 := edge_of G hl hlim C1
  have E2 := edge_of G hl hlim C2
  have far := cut_far G hl C1 C2 hθ 3
  have hle : ∀ᶠ j in atTop, (q j).2 ≤ (rim (p.finite j ω) n').length := by
    filter_upwards [A] with j ⟨z, e, runs, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    rw [P1804.rim_eq h3, h13]; exact h10
  subst hh0
  have F1 := E1.flip G ok.here
  have F2 := E2.flip G ok.here
  have U := arc_use Z ok.here hfr hu (o := fun j => if s = .left then (q j).1 else (rim (p.finite j ω) n').length - (q j).2)
    (h := fun j => if s = .left then (q j).2 else (rim (p.finite j ω) n').length - (q j).1) (by
      by_cases h0 : s = .left
      · simpa only [h0, ite_true] using E1
      · simp only [h0, ite_false]
        exact F2.congr (by filter_upwards [hle, ok.here] with j k1 k2; rw [len_rim k2]; omega)) (by
      by_cases h0 : s = .left
      · simpa only [h0, ite_true] using E2
      · simp only [h0, ite_false]
        exact F1.congr (by filter_upwards [hle, far, ok.here] with j k1 k3 k2; rw [len_rim k2]; omega)) false
  filter_upwards [A, U, far, hle] with j ⟨z, e, runs, c0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ k1 k2 k3 hj _ y hy
  have hI : (Z.smp hj).I (i, true, 1) = _ := h14
  rw [← P1804.rim_eq h3] at h13 h14 hI
  rw [← h13] at h14 hI
  have h15 := k1 _ rfl (by split_ifs <;> omega) (by split_ifs <;> omega) y hy
  have hlen : ((Z.smp hj).I (i, true, 1)).length = (if s = .left then (q j).2 else (rim (p.finite j ω) n').length - (q j).1) -
      if s = .left then (q j).1 else (rim (p.finite j ω) n').length - (q j).2 := by rw [hI]; simp [arc]
  rw [hlen, hI]
  exact h15

/-- **The inner side of a slice of a ring.** -/
theorem inner_case (Z : Site p ω m c) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) (hs : (i, true, 1) ∈ prts c) : ∀ᶠ j in atTop, Goal8 p ω m c (i, true, 1) j := by
  have hop : Op c r.address i r := ⟨hi, rfl, .inr (P865.ring_jump hr).1⟩
  have E := ends_ev (c := c) (m := m) (p := p) (ω := ω) (Q := fun b j y => ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ u, Under (child r.address u) b →
      (Z.smp hj).T i = birthStep (p.finite j ω) r.address u → ((y, 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y true) ∧
      ((y, ((Z.smp hj).I (i, true, 1)).length - 1 - 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y false)) fun b => by
    by_cases hB : Occurs (P865.reqs c) b
    swap
    · filter_upwards [cend_occ Z] with j h1 y hy; exact (hB (h1 b y hy).1).elim
    have H : ∀ ρ ∈ b.inits.toFinset, ∀ᶠ j in atTop, ∀ y, CEnd c (p.finite j ω) (p.scale j) m b y → ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ u, ρ = child r.address u → Under (child r.address u) b →
        (Z.smp hj).T i = birthStep (p.finite j ω) r.address u → ((y, 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y true) ∧
        ((y, ((Z.smp hj).I (i, true, 1)).length - 1 - 1) ∈ (Z.smp hj).I (i, true, 1) → Ty c (p.finite j ω) (p.scale j) m y false) := by
      intro ρ _
      by_cases h : ∃ u, ρ = child r.address u ∧ Under (child r.address u) b
      · obtain ⟨u, rfl, hu⟩ := h
        filter_upwards [inner_use Z hi hr hu hB] with j h1 y hy hj u' hu' _ hT
        obtain rfl := P865.child_inj hu'
        exact h1 hj hT y hy
      · exact .of_forall fun j y _ hj u h1 h2 => (h ⟨u, h1, h2⟩).elim
    filter_upwards [(Filter.eventually_all_finset _).2 H] with j h1 y hy hj u hu hT
    exact h1 _ (List.mem_toFinset.2 ((List.mem_inits _ _).2 (P1804.prefix_of_under hu))) y hy hj u rfl hu hT
  filter_upwards [Z.real, E, ring_long Z.good hi hr 3, cend_occ Z] with j hj h1 h2 h3
  let A := Z.smp hj
  obtain ⟨z, e, s, runs, k1, k2, k3, k4, k5⟩ := P1884.inner_slot A hi hr
  obtain ⟨z', e', s', runs', l1, -, l3, l4, l5, -, l6, -⟩ := P1648.face_read hi hr (A.valid hi)
  have hsum := (P1646.Gap5_of.2 _ _ _ z' e' s' runs' l1.1 l1.2 l3).2.1
  have hle := (P1648.inner_mono (facePanel A.x.2.1 z' e') l5).trans hsum.le
  have hlong := (h2 z' e' s' runs' l1 l3).2
  change _ ≤ runs'.sum at hle
  have hI : A.I (i, true, 1) = _ := l6
  have hlen : 3 ≤ (A.I (i, true, 1)).length := by
    rw [hI]
    simp only [List.length_zipIdx, arc, List.length_map, List.length_range']
    change innerBefore (facePanel A.x.2.1 z' e') ⌊(runs'.length : ℝ) * (cuts A.m r).1⌋₊ + 3 ≤ innerBefore (facePanel A.x.2.1 z' e') ⌊(runs'.length : ℝ) * (cuts A.m r).2⌋₊ at hlong
    split_ifs <;> omega
  have S : Span A (i, true, 1) 0 ((A.I (i, true, 1)).length - 1) := fun d => by
    have hI' := hI
    have h4 := zip_span hI' (by have := congrArg List.length hI; rw [List.length_zipIdx] at this; omega) d
    rwa [← List.length_zipIdx, ← hI] at h4
  have key : ∀ {y b d}, (y, d) ∈ A.I (i, true, 1) → CEnd c A.x A.P A.m b y → ∃ u, Under (child r.address u) b ∧ A.T i = birthStep A.x r.address u := fun hy hb => by
    obtain ⟨hB, hL⟩ := h3 _ _ hb
    have h5 := (k5 _ _ hy).mem
    obtain ⟨u, q1, -, q2⟩ := behind Z.steady A hop k1 k2 h5 (k4 _ h5) hB hL
    exact ⟨u, q1, q2⟩
  refine pair_of Z.normal Z.joint S hs rfl (by omega) (fun y b hy hb => ?_) (fun y b hy hb => ?_)
  · obtain ⟨u, q1, q2⟩ := key hy hb
    exact (h1 b y hb hj u q1 q2).1 hy
  · obtain ⟨u, q1, q2⟩ := key hy hb
    exact (h1 b y hb hj u q1 q2).2 hy

end CriticalFK.P1939
#print axioms CriticalFK.P1939.inner_case
