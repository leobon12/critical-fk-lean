import CriticalFK.P1855Sides
import CriticalFK.P1855Near
import CriticalFK.P1889Read

/-! P1855: **the dictionary holds** (`dict_of`, `worded_of`): J and J' have the loops of the sphere, callers of kind 0 are the sides of the loops off
the central one, the roots have the colours of the map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open S10 S11 P223 P227 P231 K13 P1832 P1864
open P1827 (Painted Good zero4_opp)
open P705 (GoodMarked Zero4 wallBlue_iff side_component gaugeMap_marks)

variable {r : Tour}

theorem centred_of (hr : Realizes r.1 r.2) : Centred r ∧ centreOf r = centre r.1.2.1 := by
  obtain ⟨w, h1, h2, h3⟩ := hr.central
  exact ⟨⟨w, h1, h2⟩, by unfold centreOf wallTrace; rw [show comparisonWalls (signs r) r.2.1.1.2.2.1 = some w from h1]; exact h3⟩

theorem mark_colour {s : S09.SphereMarked} {w : WallSample} (hP : Painted .marks s w) {V W : Wall} (hV : Occurs w.2 V) (hVW : SameWall V W)
    (hLV : V.loop = I01.gaugeLoop .marks s) (ef : I01.gaugeMap .marks s.1 = frame s.1) {e : Side} (he : frame s.1 (s.1.2 0) ∈ W.side e) :
    Zero4 (W.datum e) ↔ K13.markBlue s := by
  have h5 : frame s.1 (s.1.2 0) ∈ V.side e := by rw [P208.sameWall_side hVW]; exact he
  have h1 := wallBlue_iff hP.good.valid hV h5
  have h2 := hP.blue
  rw [ef, ← hLV] at h2
  rw [P208.sameWall_datum hVW] at h1
  exact h1.symm.trans h2

theorem side_root {W : Wall} (hv : W.Valid) (c2 : WallParity false W) {x : Sphered} (ht : centre x = W.loop.trace) {e u : Side}
    (hc : connectedComponentIn (centre x)ᶜ (markAt x) = W.side e) {b : Bool} (hz : Zero4 (W.datum u) ↔ b = true)
    (key : Zero4 (W.datum e) ↔ K13.markBlue x.1) : W.side u = rootSide x b := by
  unfold rootSide
  rw [hc]
  have T := P209.sides hv e
  rcases P209.side_cases e u with h1 | h1
  · subst h1
    rw [ite_eq_left (key.symm.trans hz)]
  · subst h1
    have h3 : ¬(K13.markBlue x.1 ↔ b = true) := fun h4 => by
      have h5 := zero4_opp c2 e
      have h6 : Zero4 (W.datum e) ↔ Zero4 (W.datum e.opp) := key.trans (h4.trans hz.symm)
      exact iff_not_self (h6.symm.trans h5)
    rw [ite_eq_right h3, ht, ← T.union, union_sdiff_left, T.disj.symm.sdiff_eq_left]

/-- **The regions of the roots.** -/
theorem root_side (h : Seen r) (hr : Realizes r.1 r.2) {w : WallSample} (hw : w.1 = signs r) (hP : Painted .marks r.1.2.1.1 w)
    (hG : GoodMarked r.1.2.1.1) (b : Bool) : Met r.2.1 (rootCaller r.2.1 b) ∧ (caller r.2.1 (rootCaller r.2.1 b)).kind = 0 ∧
      region r (rootCaller r.2.1 b) = rootSide r.1.2.1 b := by
  obtain ⟨V, hV, -⟩ := hr.tour
  obtain ⟨m1, m2, m3, m4⟩ := hV.roots b
  refine ⟨m1, m2, ?_⟩
  obtain ⟨⟨W, c1, c2⟩, c3⟩ := centred_of hr
  set n := rootCaller r.2.1 b
  set s := r.1.2.1.1 with hs
  have hW : Occurs (walls false (signs r)) W := occurs_of h.fair c1 c2
  have hv := P202.valid_of (h.nice.valid false) hW
  have ht : W.loop.trace = centre r.1.2.1 := by
    rw [← c3]; unfold centreOf wallTrace; rw [c1]
  -- the root is a side of the central wall
  let u : Side := if (S11.callerIndex n).2.1 then .left else .right
  have hsel : selectedWall (S11.comparisonWalls (signs r)) (S11.callerIndex n).1 = W := by
    rw [m3]; simp only [selectedWall, show comparisonWalls (signs r) r.2.1.1.2.2.1 = some W from c1, Option.getD_some]
  have hroot : (caller r.2.1 n).node = (caller r.2.1 n).root := by
    unfold S11.UnroutedCaller.node
    have : (caller r.2.1 n).address = [] := kind_zero m2
    rw [this]; rfl
  have hdom : (caller r.2.1 n).node.domain = sideWindow W u := by rw [hroot, ← hsel]; rfl
  have hmean : (caller r.2.1 n).node.mean = W.datum u / heightGap := by rw [hroot, ← hsel]; rfl
  have hT := h.tame n m1
  rw [hdom] at hT
  have hreg : region r n = W.side u := image_side hT hv (h.nice.noPole false W hW)
  have hz : Zero4 (W.datum u) ↔ b = true := by
    rw [← m4]
    refine exists_congr fun k => ?_
    rw [hmean, div_eq_iff P705.heightGap_pos.ne']
  -- the first mark
  obtain ⟨⟨-, hg⟩, ⟨i, hi⟩, -⟩ := hG
  have h0 : s.1.2 0 ∉ s.2.1.trace := hi ▸ (hg i).2.2.1
  have hsi : s.2.1.IsSimple := hi ▸ (hg i).1
  have hm : markAt r.1.2.1 ∉ W.loop.trace := by
    rw [ht]; unfold markAt centre
    rw [(frame r.1.2.1.1.1).injective.mem_set_image]; exact h0
  obtain ⟨e, he⟩ : ∃ e, markAt r.1.2.1 ∈ W.side e := by
    rcases (P209.sides hv .left).union.ge hm with h1 | h1
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  obtain ⟨V, hV, hVW⟩ := hP.good.same.2 W (hw ▸ hW)
  have hL : W.loop = s.2.1.map (frame s.1) :=
    P192.simple_eq_of_trace hv.1 (P38.loop_map_simple _ hsi) (ht.trans (P38.loop_map_trace _ _).symm)
  have ef : I01.gaugeMap .marks s.1 = frame s.1 := gaugeMap_marks _
  have hLV : V.loop = I01.gaugeLoop .marks s := by rw [hVW.1, hL, ← ef]; rfl
  have key : Zero4 (W.datum e) ↔ K13.markBlue s := mark_colour hP hV hVW hLV ef he
  have hc : connectedComponentIn (centre r.1.2.1)ᶜ (markAt r.1.2.1) = W.side e := by rw [← ht]; exact side_component hv he
  rw [hreg]
  exact side_root hv c2 ht.symm hc hz key

/-- The other side. -/
theorem side_opp {V W : Wall} (hV : V.Valid) (hW : W.Valid) {s t : Side} (e : V.side s = W.side t) :
    V.loop.trace = W.loop.trace ∧ V.side s.opp = W.side t.opp := by
  have T := P209.sides hV s
  have T' := P209.sides hW t
  have h1 : V.loop.trace = W.loop.trace := by rw [← trace_of T, ← trace_of T', e]
  refine ⟨h1, ?_⟩
  have key : ∀ {V : Wall} {s : Side}, V.Valid → V.side s.opp = V.loop.traceᶜ \ V.side s := fun {V s} hV => by
    have T := P209.sides hV s
    rw [← T.union, union_sdiff_left, (T.disj.symm).sdiff_eq_left]
  rw [key hV, key hW, h1, e]

/-- **The dictionary**, for one sample: J has the loops of J'. -/
theorem dict_of {p : (I01.FieldInput × Data) × Coins} (hr : r = (p.1.1.1, p.1.2)) (h : Seen r) (hs : Realizes r.1 r.2) {w : WallSample}
    (hw : w.1 = signs r) (hP : Painted .marks r.1.2.1.1 w) (hG : GoodMarked r.1.2.1.1) (hJ : ValidSystem false (walls false p.1.1.2.1))
    (l1 : ∀ V, Occurs (walls false (signs r)) V → ∃ W, Occurs (walls false p.1.1.2.1) W ∧ W.loop = V.loop)
    (l2 : ∀ V, Occurs (walls false p.1.1.2.1) V → ∃ W, Occurs (walls false (signs r)) W ∧ W.loop = V.loop) : Dict (castOf p.1) (bitsOf p) (baseOf p.1) := by
  subst hr
  set r : Tour := (p.1.1.1, p.1.2) with hr
  have hJ' := h.nice.valid false
  obtain ⟨hc, hc'⟩ := centred_of hs
  -- the walls of J and J'
  have go : ∀ {V t}, Occurs (walls false (signs r)) V → ∃ n W s, walls false p.1.1.2.1 n = some W ∧ W.side s = V.side t := fun {V t} hV => by
    obtain ⟨W, ⟨n, hn⟩, e⟩ := l1 V hV
    obtain ⟨s, hs⟩ := side_match (P202.valid_of hJ' hV) (P202.valid_of hJ ⟨n, hn⟩) e t
    exact ⟨n, W, s, hn, hs⟩
  have back : ∀ {V t}, Occurs (walls false p.1.1.2.1) V → ∃ W s, Occurs (walls false (signs r)) W ∧ W.side s = V.side t := fun {V t} hV => by
    obtain ⟨W, hn, e⟩ := l2 V hV
    obtain ⟨s, hs⟩ := side_match (P202.valid_of hJ hV) (P202.valid_of hJ' hn) e t
    exact ⟨W, s, hn, hs⟩
  have rt : Rooted (walls false p.1.1.2.1) (centre r.1.2.1) := by
    refine ⟨hJ, ?_⟩
    obtain ⟨m, V, h1, h2⟩ := centred_trace h hc
    obtain ⟨n, W, s, e1, e2⟩ := go (t := .left) ⟨m, h1⟩
    exact ⟨n, W, e1, (side_opp (P202.valid_of hJ ⟨n, e1⟩) (P202.valid_of hJ' ⟨m, h1⟩) e2).1.trans (h2.trans hc')⟩
  refine ⟨rt, fun R => ⟨?_, ?_⟩, fun k n s hk h0 hf => ?_, fun b => root_side h hs hw hP hG b,
    fun b => lead_zero h (root_side h hs hw hP hG b).1 (root_side h hs hw hP hG b).2.1, fun k hk R n s hf hm => ?_⟩
  · rintro ⟨k, k1, k2, rfl⟩
    obtain ⟨-, V, t, -, -, a1, -, a2, -, -, -, a3⟩ := region_side h k1 k2
    obtain ⟨n, W, s, e1, e2⟩ := go (t := t) a1
    exact ⟨n, s, W, e1, e2.trans a2.symm, hc' ▸ a3⟩
  · rintro ⟨n, s, W, e1, rfl, e3⟩
    obtain ⟨V, t, a1, a2⟩ := back (t := s) ⟨n, e1⟩
    obtain ⟨k, k1, k2, k3, -⟩ := side_region h a1 (t := t) (by rw [a2, hc']; exact e3)
    exact ⟨k, k1, k2, k3.trans a2⟩
  · obtain ⟨-, V, t, -, -, a1, av, a2, -, a4, -⟩ := region_side h hk h0
    obtain ⟨W, e1, e2, -⟩ := hf
    have hv := P202.valid_of hJ ⟨n, e1⟩
    have e2 : W.side s = V.side t := e2.trans a2
    obtain ⟨e3, e4⟩ := side_opp hv av e2
    have hag : P1759.agrees (K13.frameOf p.1) n ↔ s = t := by
      constructor
      · rintro ⟨W0, W', b1, b2, b3, b4⟩
        obtain rfl : W0 = W := Option.some.inj (b1.symm.trans e1)
        have b5 : V = W' := by
          by_contra hne
          have hne' : V.loop ≠ W'.loop := fun e => hne (P357.occ_eq hJ' a1 b2 e)
          obtain ⟨x, hx⟩ := (P209.simple_trace_nontrivial av.1).nonempty
          exact disjoint_left.1 (hJ'.2.2.2 V W' a1 b2 hne') hx (by rw [b3, e3]; exact hx)
        subst b5
        have T := P209.sides av t
        rcases P209.side_cases t s with h1 | h1
        · exact h1
        · exfalso
          have c1 : V.side .left = W0.side .left := b4
          have c2 : V.side s = W0.side s := by
            cases s
            · exact c1
            · exact (side_opp av hv c1).2
          obtain ⟨x, hx⟩ := T.connA.nonempty
          exact T.disj.le_bot ⟨hx, by rw [← h1, c2, e2]; exact hx⟩
      · rintro rfl
        refine ⟨W, V, e1, a1, e3.symm, ?_⟩
        cases s
        · exact e2.symm
        · exact e4.symm
    change (caller r.2.1 k).interiorSide = _
    have hb : bitsOf p n = decide (s = t) := by
      unfold bitsOf P1759.bits
      have : (walls false (K13.frameOf p.1).1.1.2 n).isSome = true := by
        rw [show walls false (K13.frameOf p.1).1.1.2 n = some W from e1]; rfl
      rw [ite_eq_left this]
      exact decide_eq_decide.2 hag
    rw [a4, hb]
    cases s <;> cases t <;> rfl
  · obtain ⟨W, e1, rfl, e3⟩ := hf
    obtain ⟨V, t, a1, a2⟩ := back (t := s) ⟨n, e1⟩
    rw [← a2]
    exact no_cross h hc hk a1 (by rw [a2, hc']; exact e3) (by rw [a2]; exact hm)

/-- **The dictionary holds almost surely.** -/
theorem worded_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    {Ω : Type} [MeasurableSpace Ω] {x : I01.RawSurfaceData Ω} (hx : I01.IsSurface .free x) (hP : IsProbabilityMeasure (I01.inputLaw x))
    (hΛ : OnSphere (I01.inputLaw x)) [IsMarkovKernel (P705.paintedKernel .marks)] {q : Kernel Input Data} (hq : IsExploration q (I01.inputLaw x)) :
    Worded (I01.inputLaw x) q := by
  have h1 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨h1, hs, hC, P202.U6_1c_disk_of h1, P200.U6_1c_removal_of, h6⟩
  have hm := hq.markov
  have : IsProbabilityMeasure (trial (I01.inputLaw x) q) := trial_prob hm
  have a1 := trial_ae (Λ := I01.inputLaw x) hm ((seen_ae hC h6 hΛ hq).and (P1889.good_draw H h9 hΛ hq))
  have a2 : ∀ᵐ s ∂trial (I01.inputLaw x) q, (∀ W, Occurs (walls false s.1.2.1) W → W.Valid ∧ ∃ i, W.loop = P1761.chartLoop s.1.1 i) ∧
      (∀ i, ∃ W, Occurs (walls false s.1.2.1) W ∧ W.loop = P1761.chartLoop s.1.1 i) ∧ ValidSystem false (walls false s.1.2.1) := by
    have b1 := (P1761.walls_are_loops H hx).and (P1761.painted_fits H hx)
    have b2 : (trial (I01.inputLaw x) q).map Prod.fst = P1761.painted (I01.inputLaw x) := Measure.fst_compProd _ _
    rw [← b2] at b1
    exact (ae_of_ae_map measurable_fst.aemeasurable b1).mono fun s hs => ⟨hs.1.1, hs.1.2, hs.2.1.1⟩
  have a3 : ∀ᵐ p ∂(trial (I01.inputLaw x) q).prod P1759.coins, _ := Measure.quasiMeasurePreserving_fst.ae (a1.and a2)
  refine a3.mono fun p ⟨⟨c1, c2⟩, c3, c4, c5⟩ => ?_
  obtain ⟨w, w1, w2⟩ := c2.painted
  refine dict_of (r := (p.1.1.1, p.1.2)) rfl c1 c2.shown w1 w2 c2.marked c5 (fun V hV => ?_) fun V hV => ?_
  · obtain ⟨i, hi⟩ := P1827.loop_of_wall w2 (W := V) (by rw [w1]; exact hV)
    obtain ⟨W, hW, e⟩ := c4 i
    exact ⟨W, hW, e.trans hi.symm⟩
  · obtain ⟨-, i, hi⟩ := c3 V hV
    obtain ⟨W, hW, e⟩ := P1827.wall_of_loop w2 i
    have hW := hW; rw [w1] at hW
    exact ⟨W, hW, e.trans hi.symm⟩

end CriticalFK.P1855
#print axioms CriticalFK.P1855.worded_of
