import CriticalFK.P1790Jump
import CriticalFK.P1695Plan
import CriticalFK.P1696
import CriticalFK.P1192Root
import CriticalFK.P1589Tree
import CriticalFK.P1311Slices
import CriticalFK.P1587Limit

/-! P1790: `P1695.Gap4`: a designated face is the same jump in both runs. Size: the axes `.outer` of the slices of the ring. Side: the direction of
the disk which the ring cuts off. The tree of this disk is given by the cut or by a named caller below (`P1696.give`), so it stands somewhere in the
other run (`P1696.take`), and there is only one address with this perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1790
open I01 S08 P1153 P1159 P1163 P560 P1695

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

/-- The step of a ring slice is the step at a jump of the limit. -/
theorem slice_at (S : Spot c P x m t C e a v) {H : ∀ j, Placement (x j)} (g : P1374.Base (seqData P x t H) ()) {i : ℕ}
    (hi : i ∈ P865.rings (reqs c) e) : ∃ (I : ℕ → ℕ) (τ : ℝ≥0), P1374.At (seqData P x t H) () a v I τ ∧
      ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n) ∧ P865.firstAt (x n) (P n) (m n) (reqs c) i = I n := by
  obtain ⟨r, hr, hg, ha⟩ := P865.mem_rings.1 hi
  obtain ⟨u, hu, -, -⟩ := S.run.marks
  have d := fun n => desig (x := x n) (P := P n) (m := m n) hr (P865.ring_jump hg).1 ha (valid_at S.run.run.real hr n)
  obtain ⟨I, τ, -, -, h2, h3⟩ := P1374.designated_limit (p := seqData P x t H) (ω := ()) g (n := e) S.node S.spot
    (positive_of S.run.run.real) (m := u) (i := i) (by
      filter_upwards [hu] with n hn
      have := d n
      rw [designated_congr hn] at this
      exact Option.isSome_iff_exists.2 ⟨_, this⟩)
  refine ⟨I, τ, h2, ?_⟩
  filter_upwards [hu, h3] with n hn h5
  have h6 : designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n) := by rw [designated_congr hn]; exact h5
  exact ⟨h6, by rw [P865.firstAt_eq hr]; exact Option.some.inj ((d n).symm.trans h6)⟩

/-- The slices of one ring are the same from some size on. -/
theorem ring_fixed (S : Spot c P x m t C e a v) {i : ℕ} (hi : i ∈ P865.rings (reqs c) e) :
    ∀ᶠ n in atTop, (P865.rings (reqs c) e).filter (fun i' => P865.firstAt (x n) (P n) (m n) (reqs c) i' = P865.firstAt (x n) (P n) (m n) (reqs c) i) =
      (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i') := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  obtain ⟨I, τ, h1, h2⟩ := slice_at S g hi
  have key : ∀ᶠ n in atTop, ∀ i' ∈ P865.rings (reqs c) e, (P865.firstAt (x n) (P n) (m n) (reqs c) i' = P865.firstAt (x n) (P n) (m n) (reqs c) i ↔
      OneJump c P x m e i i') := by
    refine (Filter.eventually_all_finset _).2 fun i' hi' => ?_
    obtain ⟨I', τ', h1', h2'⟩ := slice_at S g hi'
    have lim := P1374.at_tendsto g (a := a) (v := v) S.node h1
    have lim' := P1374.at_tendsto g (a := a) (v := v) S.node h1'
    have ne : (∀ᶠ n in atTop, I n ≠ I' n) → ∀ᶠ n in atTop, (P865.firstAt (x n) (P n) (m n) (reqs c) i' =
        P865.firstAt (x n) (P n) (m n) (reqs c) i ↔ OneJump c P x m e i i') := fun hne => by
      have h3 : ¬ OneJump c P x m e i i' := fun h => by
        obtain ⟨n, ⟨k, h4, h5⟩, h6, h7, h8⟩ := (h.and (h2.and (h2'.and hne))).exists
        exact h8 (Option.some.inj (h6.1.symm.trans (h4.trans (h5.symm.trans h7.1))))
      filter_upwards [h2, h2', hne] with n q1 q2 q3
      exact ⟨fun h => absurd (by rw [← q1.2, ← q2.2, h]) q3, fun h => absurd h h3⟩
    rcases lt_trichotomy τ τ' with h | rfl | h
    · exact ne ((P1374.lt_ev g tendsto_id lim lim' (NNReal.coe_lt_coe.2 h)).mono fun n h => ne_of_lt h)
    · have h3 := P1374.At.same (p := seqData P x t H) (ω := ()) g S.node h1 h1'
      have h4 : OneJump c P x m e i i' := by
        filter_upwards [h2, h2', h3] with n q1 q2 q3 using ⟨I n, q1.1, by rw [q2.1, q3]⟩
      filter_upwards [h2, h2', h3] with n q1 q2 q3
      exact ⟨fun _ => h4, fun _ => by rw [q1.2, q2.2, q3]⟩
    · exact ne ((P1374.lt_ev g tendsto_id lim' lim (NNReal.coe_lt_coe.2 h)).mono fun n h => (ne_of_lt h).symm)
  filter_upwards [key] with n hn
  exact Finset.filter_congr hn

/-- The axis of a slice. -/
def axis (c : FiniteChartCode) (C : ChartCut c) (i : ℕ) : ℝ := P1192.coordinate c (.outer (chunkRank (reqs c) i)) C.1

theorem axis_limit (S : Spot c P x m t C e a v) {i : ℕ} (hi : i ∈ P865.rings (reqs c) e) :
    Tendsto (fun n => (P865.outerAt (x n) (P n) (m n) (reqs c) i : ℝ) / P n) atTop (𝓝 (axis c C i)) := by
  obtain ⟨r, hr, hg, -⟩ := P865.mem_rings.1 hi
  have hch : r.isChunk = true := by cases r <;> simp_all [P865.isRing, MosaicRequest.isChunk]
  have hk : S12.CoordinateKey.outer (chunkRank (reqs c) i) ∈ c.key.schema.first :=
    P881.key_mem hr (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)
  refine (((P1192.coordinate_continuous c _).tendsto _).comp S.run.run.cut.fst_nhds).congr fun n => ?_
  change P1192.coordinate c _ (finiteScales c (x n) (P n) (m n)) = _
  rw [P1192.coordinate_read hk]
  simp only [mosaicFirstValue, P1192.chunk_value hr hch]
  simp [P865.outerAt, P865.pieceAt, hr]

/-- **A designated face in one run.** The disk which it cuts off stands at the child number k; its perimeter is the size L of the jump, its direction
the side of the jump, and L is read from the axes. -/
theorem face_run (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} {r : MosaicRequest} (hu : Uses (reqs c) e (.beforeJump i))
    (hr : (reqs c)[i]? = some r) (hg : P865.isRing r = true) (ha : r.address = e) :
    ∃ (k : ℕ) (w : S12.PrimaryNode), t (P873.child a k) = .inr w ∧ 0 < P594.perimOf (t (P873.child a k)) ∧
      leap (path v) (val (.beforeJump i)) = on (if w.2.2.1 then .right else .left) (P594.perimOf (t (P873.child a k))) ∧
      P594.perimOf (t (P873.child a k)) = ∑ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'), axis c C i' := by
  have hi : i ∈ P865.rings (reqs c) e := P865.mem_rings.2 ⟨r, hr, hg, ha⟩
  obtain ⟨H, I, hI, h0, hd⟩ := jump_time S T hu (.inl rfl)
  obtain ⟨H₀, g, hF⟩ := S.run.run.base
  have hI : P1374.At (seqData P x t H₀) () a v I (val (.beforeJump i)) := hI
  have ht := S.run.run.fine
  have hv := S.node
  set τ := val (.beforeJump i)
  have hpart : (niceVal t a).2 = P1160.part v := by unfold niceVal; rw [hv]; rfl
  have hlast := (ht.nice a).good.last τ (by rw [hpart]; exact h0)
  rw [hpart] at hlast
  have hlast : (τ : ℝ) < (life v).toReal := hlast
  obtain ⟨I', k, hI', hk⟩ := P1374.jump_kid g (a := a) (v := v) hv (τ := τ) (by
    rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]; linarith) h0
  have hsame := P1374.At.same (p := seqData P x t H₀) (ω := ()) g hv hI hI'
  have hL := P1696.cuts_size g ht hv hI' hk
  set L := P594.perimOf (t (P873.child a k)) with hLd
  obtain ⟨w, hw, -⟩ := ht.good.node (P873.child a k)
  have hsign := P1587.signs_ev (p := seqData P x t H₀) (ω := ()) (a := P873.child a k) (v := w) hw (g.node _)
  have hP : Tendsto P atTop atTop := g.scale
  -- the step of the face
  have data : ∀ᶠ n in atTop, ∃ ev ca runs, finiteCaller (x n) a = some ca ∧ (requestTrace (x n) a)[I n]? = some ev ∧
      ev.step = .face (if w.2.2.1 then .right else .left) runs ∧
      (runs.length : ℤ) = ∑ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'), P865.outerAt (x n) (P n) (m n) (reqs c) i' := by
    filter_upwards [hd, hk, hsame, hsign, S.spot, ring_fixed S hi] with n h1 hk' h5 h6 h7 h8
    obtain ⟨ev, ca, h2, h3, h4⟩ : ∃ (ev : PeelEvent (ST1.representative (x n).2.1.1.1)) (ca : FanCaller (ST1.representative (x n).2.1.1.1)),
        (requestTrace (x n) a)[I' n]? = some ev ∧ finiteCaller (x n) a = some ca ∧
        finiteCaller (x n) (P873.child a k) = some (detachedCaller (x n).2.1 ca ev) := hk'
    rw [← h5] at h2
    have hv' := valid_at S.run.run.real hr n
    have hf : (readMosaicPiece (x n) (P n) (reqs c) (m n) i r).first = I n :=
      Option.some.inj ((desig (x := x n) (P := P n) (m := m n) hr (P865.ring_jump hg).1 ha hv').symm.trans h1)
    obtain ⟨-, ev', -, side, runs, -, q2, -, -, -, q3, -⟩ := P865.ring_read hg hv'
    rw [hf, ha, P1374.trace_same h7, h2] at q2
    obtain rfl := Option.some.inj q2
    have hbit := P1696.Run.bit S.run.run n
    have hca : ev ∈ callerTrace (x n).2.1 ca := by
      have : requestTrace (x n) a = callerTrace (x n).2.1 ca := by simp [requestTrace, h3]
      rw [← this]; exact List.mem_of_getElem? h2
    obtain ⟨z, hz, hev⟩ := P659.caller_event_located (P1311.caller_located hbit h3) hca
    have hside := P1589.face_direction hz hev q3
    have hdir := (h6 _ h4).2
    have hdet : detachedCaller (x n).2.1 ca ev = freshCaller (x n).2.1 ev.child true := by unfold detachedCaller; rw [q3]
    have hdir : callerDirection (x n).2.1 (detachedCaller (x n).2.1 ca ev) = w.2.2.1 := hdir
    rw [hdet] at hdir
    have hdir : (true && physicalDirection (x n).2.1 ev.child.outerFlag) = w.2.2.1 := hdir
    rw [Bool.true_and] at hdir
    rw [hdir] at hside
    refine ⟨ev, ca, runs, h3, h2, by rw [q3, hside], ?_⟩
    rw [← h8]
    exact ((P865.ring_lengths (P865.adm_of (S.run.run.real n).1) hi (by
      rw [P865.firstAt_eq hr, hf, P1374.trace_same h7]; exact h2) q3).1).symm
  -- the length of the ring
  have hlen : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ev side runs, (requestTrace (x n) a)[I n]? = some ev → ev.step = .face side runs →
      |(runs.length : ℝ) / P n - L| ≤ ε := by
    intro ε hε
    filter_upwards [P1374.At.size g (a := a) (v := v) hv hI (half_pos hε), g.ring a (ε / 2) (half_pos hε), hP.eventually_gt_atTop 0]
      with n h1 h2 h3 ev side runs h4 h5
    have h1 : abs ((stepSize ev.step : ℝ) / P n - |G (path v) τ|) ≤ ε / 2 := h1 ev h4
    have h2 : |(runs.length : ℝ) - runs.sum| < ε / 2 * P n := h2 ev (List.mem_of_getElem? h4) side runs h5
    have h6 : |(runs.length : ℝ) - stepSize ev.step| ≤ ε / 2 * P n := by
      rw [h5]; simp only [stepSize, Nat.cast_max]
      have h7 := mul_pos (half_pos hε) h3
      generalize ε / 2 * P n = η at h2 h7 ⊢
      rw [abs_lt] at h2
      rcases max_cases (runs.length : ℝ) runs.sum with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, abs_le] <;> constructor <;> linarith [h2.1, h2.2]
    have h7 : |(runs.length : ℝ) / P n - stepSize ev.step / P n| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos h3, div_le_iff₀ h3]; exact h6
    rw [hL]
    exact (abs_sub_le _ _ _).trans ((add_le_add h7 h1).trans_eq (add_halves ε))
  refine ⟨k, w, hw, lt_of_lt_of_eq (abs_pos.2 h0) hL.symm, ?_, ?_⟩
  · refine eq_of_forall_dist_le fun ε hε => ?_
    have i2 : ∀ᶠ n in atTop, 2 / P n < ε / 3 := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP).eventually_lt_const (by positivity)
    obtain ⟨n, ⟨ev, ca, runs, h1, h2, h3, -⟩, h4, h5, h6, h7⟩ := (data.and ((hlen (ε / 3) (by positivity)).and
      ((leap_limit g hv h0 hlast hI (show 0 < ε / 3 by positivity)).and (i2.and (hP.eventually_gt_atTop 0))))).exists
    have h8 := h5 ca h1 ev h2
    have htr : requestTrace (x n) a = callerTrace (x n).2.1 ca := by simp [requestTrace, h1]
    have h9 := sides_step (x n).2.1 ca (htr ▸ h2)
    rw [h3] at h9
    rw [face_vec h9, dist_comm] at h8
    refine (dist_triangle _ _ _).trans ((add_le_add h8 (on_dist _ _ _).le).trans ?_)
    have h10 := h4 ev _ runs h2 h3
    have h11 : 0 < 2 / P n := by positivity
    rw [sub_div]
    rw [abs_le] at h10
    generalize (runs.length : ℝ) / P n = p at h10 ⊢
    generalize 2 / P n = q at h6 h11 ⊢
    have : |p - q - L| ≤ 2 * (ε / 3) := by rw [abs_le]; constructor <;> linarith [h10.1, h10.2]
    linarith
  · have hsum := tendsto_finsetSum ((P865.rings (reqs c) e).filter fun i' => OneJump c P x m e i i') fun i' hi' =>
      axis_limit S (Finset.mem_filter.1 hi').1
    refine tendsto_nhds_unique (f := fun n => ∑ i' ∈ (P865.rings (reqs c) e).filter (fun i' => OneJump c P x m e i i'),
      (P865.outerAt (x n) (P n) (m n) (reqs c) i' : ℝ) / P n) (Metric.tendsto_nhds.2 fun ε hε => ?_) hsum
    filter_upwards [data, hlen (ε / 2) (half_pos hε)] with n ⟨ev, ca, runs, _, h2, h3, h4⟩ h5
    rw [← Finset.sum_div, ← Int.cast_sum, ← h4, Real.dist_eq, Int.cast_natCast]
    exact (h5 ev _ runs h2 h3).trans_lt (half_lt_self hε)

/-- **A designated face is the same jump in both runs.** -/
theorem Gap4_of : CriticalFK.P1695.Gap4 := by
  intro h1 _ c e P x m P' x' m' t t' C f f' v v' val val' tw S S' T T' i hu r hr hj hch
  have hg : P865.isRing r = true := by cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk, P865.isRing]
  have ha : r.address = e := by
    obtain ⟨r', hr', -, ha⟩ := cut_request (S.run.run.real 0) hu
    cases hr.symm.trans hr'; exact ha
  obtain ⟨k, w, hw, hp, hl, hs⟩ := face_run S T hu hr hg ha
  obtain ⟨k', w', hw', -, hl', hs'⟩ := face_run S' T' hu hr hg ha
  have hL : P594.perimOf (t (P873.child (f e) k)) = P594.perimOf (t' (P873.child (f' e) k')) := by
    rw [hs, hs']
    refine congrArg (fun F : Finset ℕ => ∑ i' ∈ F, axis c C i') (Finset.filter_congr fun i' _ => ?_)
    exact ⟨one_jump S S', one_jump S' S⟩
  -- the tree of the disk stands in the other run
  have hX : P1696.Given c C e (fun g => P1163.subtree (f' g) t') (P1163.subtree (P873.child (f e) k) t) := by
    rcases P1696.give tw.run h1.1 tw.mem tw.at_ k with h | ⟨g, hg, hab, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨g, hg, hab, h.trans (tw.below g hg hab)⟩)
    · exact .inr (.inr h)
  obtain ⟨l, hl2⟩ := P1696.take tw.run' (fun g _ _ => ⟨f' g, rfl⟩) hX (by rw [P1696.perimOf_root]; exact hp)
  have h2 : P873.child (f' e) k' = l := P1696.same_address tw.run'.fine (by
    rw [← hL, ← P1696.perimOf_root, hl2, P1696.perimOf_root])
  have h3 := congrFun hl2 []
  have dir : w.2.2.1 = w'.2.2.1 := by
    rw [← h2] at h3
    simp only [P1163.subtree, below_nil, hw, hw'] at h3
    have h3 : (Sum.inr (Encodable.encode ([] : S12.Address), w.2) : Unit ⊕ S12.PrimaryNode) = .inr (Encodable.encode ([] : S12.Address), w'.2) := h3
    have h4 := congrArg (fun u : S12.PrimaryNode => u.2.2.1) (Sum.inr.inj h3)
    exact h4
  rw [hl, hl', hL, dir]

end CriticalFK.P1790
#print axioms CriticalFK.P1790.Gap4_of
