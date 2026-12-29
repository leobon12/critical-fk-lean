import CriticalFK.P2185Plan

/-! P2232: **`P2185.Gap4`**, the rims of the two roots and of the disk inside a ring. An edge of the rim lies over one outer base o of the ring (`P1646.central_ring`, `P1480.slot_over`), the balance of the slices gives o up to a small error,
and `P2185.run_close` gives the point (`sits_run`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2232
open I01 S03 P598 P1867 P2067 P2137 P1645 P2114 P2185
open P2036 (nd)
open P1153 (path)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- **From outer bases to points**: if the edges of the rim of b' near r lie over outer bases o with o/scale near c·ρ, then they are near the point c of the ring. -/
theorem sits_run (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b b' : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) (hφ : Continuous (ringPath (surfaceInput x ω) D V b)) {r c : ℝ}
    (h : ∀ η > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ a, finiteCaller (x.primary.finite j ω) b' = some a → ∀ i v : ℕ, a.disk.boundary[i]? = some v → |(i : ℝ) / x.primary.scale j - r| < δ →
      ∃ o < (R j).outer, |(o : ℝ) / x.primary.scale j - c * ρ| < η ∧ P1312.Lies _ ((R j).slice o (o + 1)) v) :
    Sits x ω b' r (ringPath (surfaceInput x ω) D V b c) := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := run_close S T H hφ c hε
  have hρ := H.pos
  set η := δ * ρ / (4 * (1 + |c|)) with hη
  have hc : 0 < 1 + |c| := by positivity
  have η0 : 0 < η := by positivity
  obtain ⟨δ', hδ', h2⟩ := h η η0
  refine ⟨δ', hδ', ?_⟩
  filter_upwards [h1, h2, Metric.tendsto_nhds.1 H.outer η η0, H.outer.eventually_const_lt (half_lt_self hρ), H.scale.eventually_gt_atTop 0] with j j1 j2 j3 j4 hP a ha i v hv hi
  obtain ⟨o, o1, o2, o3⟩ := j2 a ha i v hv hi
  refine j1 o o1 ?_ v o3
  rw [Real.dist_eq] at j3
  set Q := ((R j).outer : ℝ) / x.primary.scale j with hQ
  have hQ0 : 0 < Q := by linarith
  have e1 : (o : ℝ) / (R j).outer = (o : ℝ) / x.primary.scale j / Q := by
    rw [hQ, div_div_div_cancel_right₀ hP.ne']
  have e2 : (o : ℝ) / x.primary.scale j / Q - c = ((o : ℝ) / x.primary.scale j - c * Q) / Q := by field_simp
  have e3 : |(o : ℝ) / x.primary.scale j - c * Q| ≤ (1 + |c|) * η := by
    have : (o : ℝ) / x.primary.scale j - c * Q = ((o : ℝ) / x.primary.scale j - c * ρ) - c * (Q - ρ) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg c]
  have e4 : (1 + |c|) * η = δ * ρ / 4 := by rw [hη]; field_simp
  rw [e1, e2, abs_div, abs_of_pos hQ0, div_lt_iff₀ hQ0]
  nlinarith

/-- The rims of the finite callers divided by the scale. -/
theorem rim_length (S : P1860.Fit x ω) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt (surfaceInput x ω) b = some p) :
    (∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 (P598.perimOf p)) ∧ ∀ j c, finiteCaller (x.primary.finite j ω) b = some c → F j = (c.disk.filling.1 : ℝ) / x.primary.scale j) ∧ (x.primary.limit ω).perimeter b = P598.perimOf p := by
  have H := S.sam.fine
  have hv : (x.primary.limit ω).tree b = .inr p := by
    unfold nodeAt at hp
    change (match (x.primary.limit ω).tree b with | .inl _ => none | .inr p => some p) = some p at hp
    split at hp
    · cases hp
    · rename_i h3; rw [h3, Option.some.inj hp]
  have e : (x.primary.limit ω).perimeter b = P598.perimOf p := by rw [P594.perimeter_eq, hv]; rfl
  refine ⟨⟨fun j => (P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j, ?_, fun j c hc => by simp [P594.diskPerimeter, hc]⟩, e⟩
  rw [← e]
  exact P874.length_limit H.base.scale hv (H.base.node _) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])

/-- Late stages have the two roots. -/
theorem roots (S' : Seen x.primary ω) : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (x.primary.finite j ω)) = some pair ∧ finiteCaller (x.primary.finite j ω) [] = some (freshCaller (x.primary.finite j ω).2.1 pair.1 true) ∧
    finiteCaller (x.primary.finite j ω) [0] = some (freshCaller (x.primary.finite j ω).2.1 pair.2 true) := by
  filter_upwards [S'.typ.conv.caller []] with j ⟨c, hc, _⟩
  unfold finiteCaller at hc
  obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
  exact ⟨pair, h1, by simp [finiteCaller, h1], by simp [finiteCaller, h1, descendCaller]⟩

/-- An inner base of a ring which is not read backwards lies over an outer base, whose number the balance gives. -/
theorem inner_over {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) (h0 : 0 < palmBlue x) {E : ℝ} (hb : ∀ o ≤ palmBlue x, |(P965.innerBefore (centralPanel x) o : ℝ) - o| ≤ E) {q v : ℕ} (hq : q < palmRed x)
    (hv : pair.2.boundary[(palmRed x - q) % palmRed x]? = some v) : ∃ o < palmBlue x, |(o : ℝ) - q| ≤ E + 1 ∧ P1312.Lies _ ((centralPanel x).slice o (o + 1)) v := by
  obtain ⟨R, W, -, hS, -, hm, hlt, -, hg⟩ := (P1646.central_ring hp).ex
  have key (o : ℕ) := hS.first (Q := fun i => (centralPanel x).baseIndex i < o) fun i j _ _ hij h => lt_of_le_of_lt (by simpa using hm i j hij) h
  simp only [← P1646.before_eq] at key
  obtain ⟨i, i1, i2⟩ := hS.surj q hq
  have ho := hlt i h0
  refine ⟨_, ho, ?_, P1312.central_label x le_rfl (Nat.lt_succ_self _) (by rw [hg i i1, i2, hv]; rfl)⟩
  have k1 := (key ((centralPanel x).baseIndex i)).2 i i1
  have k2 := ((key ((centralPanel x).baseIndex i + 1)).2 i i1).1 (Nat.lt_succ_self _)
  have k1' : P965.innerBefore (centralPanel x) ((centralPanel x).baseIndex i) ≤ q := by
    rw [← i2]; by_contra h; exact lt_irrefl _ (k1.2 (not_le.1 h))
  rw [i2] at k2
  have b1 := abs_le.1 (hb _ ho.le)
  have b2 := abs_le.1 (hb _ (Nat.succ_le_of_lt ho))
  have r1 : (P965.innerBefore (centralPanel x) ((centralPanel x).baseIndex i) : ℝ) ≤ q := by exact_mod_cast k1'
  have r2 : (q : ℝ) + 1 ≤ P965.innerBefore (centralPanel x) ((centralPanel x).baseIndex i + 1) := by exact_mod_cast k2
  push_cast at b2
  rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- Balance of the central ring. -/
theorem central_balance (S' : Seen x.primary ω) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, ∀ o ≤ palmBlue (x.primary.finite j ω), |(P965.innerBefore (centralPanel (x.primary.finite j ω)) o : ℝ) - o| ≤ η * x.primary.scale j := by
  filter_upwards [(S'.slice η hη).1, roots S'] with j j1 ⟨pair, hpair, _⟩ o ho
  have h3 := j1 0 o (Nat.zero_le _) ho
  rw [P1681.inner_central hpair ho] at h3
  push_cast at h3
  refine le_of_eq_of_le ?_ h3.le
  congr 1; ring

theorem blue_sits (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {p : S12.PrimaryNode} {c : ℝ} (hp : nodeAt (surfaceInput x ω) [] = some p) :
    Sits x ω [] (c * P598.perimOf p) (ringPath (surfaceInput x ω) D V [] c) := by
  obtain ⟨run, hB⟩ := central_run S'
  refine sits_run S T run (ring_cont (P2036.facts_of S) T (.inl rfl)) fun η hη => ⟨η, hη, ?_⟩
  rw [(rim_length S hp).2]
  filter_upwards [roots S', hB] with j ⟨pair, h1, h2, _⟩ h3 a ha i v hv hi
  cases h2.symm.trans ha
  change pair.1.boundary[i]? = some v at hv
  have hf : pair.1.filling.1 = palmBlue (x.primary.finite j ω) := P1178.blue_perimeter h2
  have hi' : i < palmBlue (x.primary.finite j ω) := by
    rw [← hf, ← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨R, _, H, -, b1, -, -, b2, -⟩ := P1646.central_ring h1
  obtain ⟨m, m1, m2⟩ := H.surj _ hi'
  have b3 := b2 m m1
  have b4 := b1 m m1
  rw [m2, hv, Option.getD_some] at b3
  rw [m2] at b4
  simp only [Bool.false_eq_true, ite_false] at b4
  exact ⟨i, h3 ▸ hi', hi, P1312.central_label _ b4.ge (by rw [b4]; exact Nat.lt_succ_self _) b3⟩

theorem red_sits (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {p : S12.PrimaryNode} {c : ℝ} (hp : nodeAt (surfaceInput x ω) [0] = some p) (hc : c < 1) :
    Sits x ω [0] ((1 - c) * P598.perimOf p) (ringPath (surfaceInput x ω) D V [] c) := by
  obtain ⟨run, hB⟩ := central_run S'
  obtain ⟨⟨F, F1, F2⟩, -⟩ := rim_length S hp
  have hP := run.scale
  set L := (x.primary.limit ω).perimeter [] with hL
  have hL0 : 0 < L := run.pos
  have red_len : ∀ {j : ℕ} {pair}, embeddedCut (markedLoop (x.primary.finite j ω)) = some pair → 0 < palmBlue (x.primary.finite j ω) → pair.2.filling.1 = palmRed (x.primary.finite j ω) ∧ P965.innerBefore (centralPanel (x.primary.finite j ω)) (palmBlue (x.primary.finite j ω)) = palmRed (x.primary.finite j ω) := by
    intro j pair h1 h0
    refine ⟨?_, (P1646.central_ring h1).before_all h0⟩
    unfold embeddedCut at h1
    obtain ⟨q, -, h1⟩ := Option.bind_eq_some_iff.mp h1
    split_ifs at h1 with h
    cases Option.some.inj h1
    rfl
  have blue_pos : ∀ᶠ j in atTop, 0 < palmBlue (x.primary.finite j ω) := by
    filter_upwards [hB, run.outer_top.eventually_gt_atTop 0] with j h1 h2
    rw [h1] at h2; exact_mod_cast h2
  -- the two roots have the same length
  have eL : P598.perimOf p = L := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨j, j1, j2, ⟨pair, h1, -, h2⟩, j3, j4, j5, j6⟩ := ((Metric.tendsto_nhds.1 F1 (ε / 3) (by positivity)).and ((Metric.tendsto_nhds.1 run.outer (ε / 3) (by positivity)).and ((roots S').and
      (blue_pos.and ((central_balance S' (show 0 < ε / 3 by positivity)).and (hB.and (hP.eventually_gt_atTop 0))))))).exists
    obtain ⟨r1, r2⟩ := red_len h1 j3
    have k := j4 _ le_rfl
    rw [F2 j _ h2, show (freshCaller (x.primary.finite j ω).2.1 pair.2 true).disk.filling.1 = palmRed (x.primary.finite j ω) from r1, Real.dist_eq] at j1
    rw [j5, Real.dist_eq] at j2
    rw [r2] at k
    have k' : |(palmRed (x.primary.finite j ω) : ℝ) / x.primary.scale j - palmBlue (x.primary.finite j ω) / x.primary.scale j| ≤ ε / 3 := by
      rw [← sub_div, abs_div, abs_of_pos j6, div_le_iff₀ j6]; exact k
    rw [Real.dist_eq]
    rw [abs_lt] at j1 j2
    rw [abs_le] at k' ⊢
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2, k'.1, k'.2]
  rw [eL] at F1 ⊢
  have hr : 0 < (1 - c) * L := mul_pos (by linarith) hL0
  refine sits_run S T run (ring_cont (P2036.facts_of S) T (.inl rfl)) fun η hη => ⟨min (η / 4) ((1 - c) * L), lt_min (by positivity) hr, ?_⟩
  filter_upwards [roots S', hB, blue_pos, central_balance S' (show 0 < η / 4 by positivity), Metric.tendsto_nhds.1 F1 (η / 4) (by positivity), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (4 / η)]
    with j ⟨pair, h1, _, h2⟩ j1 j2 j3 j4 j5 j6 a ha i v hv hi
  cases h2.symm.trans ha
  change pair.2.boundary[i]? = some v at hv
  obtain ⟨r1, -⟩ := red_len h1 j2
  have hi' : i < palmRed (x.primary.finite j ω) := by
    rw [← r1, ← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨hi1, hi2⟩ := lt_min_iff.1 hi
  have i0 : 0 < i := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hr] at hi2
    exact lt_irrefl _ hi2
  obtain ⟨o, o1, o2, o3⟩ := inner_over h1 j2 j3 (q := palmRed (x.primary.finite j ω) - i) (v := v) (by omega) (by rw [Nat.sub_sub_self hi'.le, Nat.mod_eq_of_lt hi']; exact hv)
  refine ⟨o, j1 ▸ o1, ?_, o3⟩
  rw [F2 j _ h2, show (freshCaller (x.primary.finite j ω).2.1 pair.2 true).disk.filling.1 = palmRed (x.primary.finite j ω) from r1, Real.dist_eq] at j4
  rw [Nat.cast_sub hi'.le] at o2
  have o4 : |(o : ℝ) / x.primary.scale j - (palmRed (x.primary.finite j ω) / x.primary.scale j - i / x.primary.scale j)| ≤ η / 4 + η / 4 := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos j5, div_le_iff₀ j5]
    rw [div_lt_iff₀ hη] at j6
    linarith
  rw [abs_lt] at j4 hi1 ⊢
  rw [abs_le] at o4
  constructor <;> linarith [j4.1, j4.2, hi1.1, hi1.2, o4.1, o4.2]

/-- **A slot of the disk inside a ring**: the number of its outer base, from the balance of the runs. -/
theorem slot_near {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)} (hz : P872.Exact z.disk) (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) {E : ℝ} (hb : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ E) {i : ℕ} (h0 : 0 < i) {v : ℕ} (hv : a.child.boundary[i]? = some v) :
    ∃ o < runs.length, |(o : ℝ) - (match s with | .left => (a.child.filling.1 : ℝ) - i | .right => (runs.length : ℝ) - a.child.filling.1 + i)| ≤ E + 1 ∧ P1312.Lies _ ((facePanel x z a).slice o (o + 1)) v := by
  have hi : i < a.child.filling.1 := by rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨o, ho, hov, hl⟩ := P1480.slot_over hz ha hs hi hv
  refine ⟨o, ho, ?_, hl⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hov
  have hr : ((a.child.filling.1 - i : ℕ) : ℝ) = (a.child.filling.1 : ℝ) - i := Nat.cast_sub hi.le
  cases s with
  | left =>
    simp only [P1480.Over, ite_true] at hov
    have b1 := hb 0 o (Nat.zero_le _) ho.le
    have b2 := hb 0 (o + 1) (Nat.zero_le _) ho
    simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at b1 b2
    have c1 : (((runs.take o).sum : ℕ) : ℝ) ≤ (a.child.filling.1 : ℝ) - i := by rw [← hr]; exact_mod_cast hov.1
    have c2 : (a.child.filling.1 : ℝ) - i ≤ (((runs.take (o + 1)).sum : ℕ) : ℝ) := by rw [← hr]; exact_mod_cast hov.2.le
    push_cast at b1 b2 c1 c2
    dsimp only
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  | right =>
    simp only [P1480.Over, reduceCtorEq, ite_false] at hov
    have b1 := hb (o + 1) runs.length ho le_rfl
    have b2 := hb o runs.length ho.le le_rfl
    rw [List.take_of_length_le (by simp)] at b1 b2
    have c1 : (((runs.drop (o + 1)).sum : ℕ) : ℝ) ≤ (a.child.filling.1 : ℝ) - i := by rw [← hr]; exact_mod_cast hov.1
    have c2 : (a.child.filling.1 : ℝ) - i ≤ (((runs.drop o).sum : ℕ) : ℝ) := by rw [← hr]; exact_mod_cast hov.2.le
    push_cast at b1 b2 c1 c2
    dsimp only
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- The direction bit of a positive child names the side on which it is born. -/
theorem side_bit (F0 : P2066.Facts (surfaceInput x ω)) {b : S12.Address} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L : ℝ} (h : Kid (surfaceInput x ω) b n s τ true L) :
    s = if (nd (surfaceInput x ω) (P873.child b n)).2.2.1 then .right else .left := by
  have F := F0.tree
  have hn := F.node b
  have hp : nodeAt (surfaceInput x ω) b = some (nd (surfaceInput x ω) b) := by unfold nodeAt; rw [hn]
  have hj := jump_left h hp
  obtain ⟨⟨p', c, h1, h2, h3, h4, h5, h6⟩, c', h7, h8, h9⟩ := h
  cases h2.symm.trans h7
  have ek : P598.kid b n = P873.child b n := P1860.kid_child b n
  have hc : nodeAt (surfaceInput x ω) (P598.kid b n) = some (nd (surfaceInput x ω) (P873.child b n)) := by rw [ek]; unfold nodeAt; rw [F.node]
  cases hc.symm.trans h2
  simp only [ite_true] at hj
  by_contra hs
  have hix : ix s = P2036.restIx (nd (surfaceInput x ω) (P873.child b n)).2.2.1 := by
    revert hs
    cases s <;> cases (nd (surfaceInput x ω) (P873.child b n)).2.2.1 <;> simp [ix, P2036.restIx]
  have hG := F0.jump_of ⟨p', _, h1, h2, h3, h4, h5, h6⟩
  have h10 := F.still b n τ h8 hG.1 hG.2
  rw [← hix] at h10
  change sideVal (path (nd (surfaceInput x ω) b)) s τ - Function.leftLim (sideVal (path (nd (surfaceInput x ω) b)) s) τ = 0 at h10
  rw [hj, ← h9] at h10
  linarith

/-- The ring of the step number I j. -/
def ringAt (x : RawSurfaceData Ω) (ω : Ω) (b : S12.Address) (I : ℕ → ℕ) (j : ℕ) : RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1) :=
  match requestState (x.primary.finite j ω) b (I j), (requestTrace (x.primary.finite j ω) b)[I j]? with
  | some z, some e => facePanel (x.primary.finite j ω).2.1 z e
  | _, _ => emptyPanel _

theorem whole_sits (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L c : ℝ} (h : Kid (surfaceInput x ω) b n s τ true L) (h0 : 0 < c) (h1 : c < 1) :
    Sits x ω (P598.kid b n) (onRing s L c) (ringPath (surfaceInput x ω) D V (P598.kid b n) c) := by
  have F := P2036.facts_of S
  have hs := side_bit (P2066.facts_of S) h
  obtain ⟨hB, q, q1, q2, q3⟩ := id h
  have hL : 0 < L := (alive_of hB.choose_spec.choose_spec.1 h).2.2
  have ek : P598.kid b n = P873.child b n := P1860.kid_child b n
  obtain ⟨⟨I, -, hk⟩, -⟩ := step_of_born S (ready S T) hB
  obtain ⟨⟨Fl, F1, F2⟩, eL⟩ := rim_length S q1
  rw [q3] at F1 eL
  obtain ⟨w, hw, hbit⟩ := S'.bits (P598.kid b n)
  have hw' : w = nd (surfaceInput x ω) (P873.child b n) := by
    have := F.node (P873.child b n)
    rw [ek] at hw
    exact Sum.inr.inj (hw.symm.trans this)
  have hqw : q = w := by
    have : nodeAt (surfaceInput x ω) (P598.kid b n) = some w := by unfold nodeAt; rw [show (surfaceInput x ω).1 (P598.kid b n) = .inr w from hw]
    exact Option.some.inj (q1.symm.trans this)
  have hP := S'.typ.base.scale
  -- one size
  have key : ∀ᶠ j in atTop, ∃ (z : _) (e : _) (runs : List ℕ), requestState (x.primary.finite j ω) b (I j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧ e.step = .face s runs ∧
      finiteCaller (x.primary.finite j ω) (P598.kid b n) = some (freshCaller (x.primary.finite j ω).2.1 e.child true) ∧ ringAt x ω b I j = facePanel (x.primary.finite j ω).2.1 z e ∧ (ringAt x ω b I j).outer = runs.length ∧
      0 < e.child.filling.1 ∧ IsPeelEvent (x.primary.finite j ω).2.1 z e ∧ P872.Exact z.disk := by
    filter_upwards [hk, hbit, F1.eventually_const_lt hL] with j ⟨e, a, e1, e2, e3⟩ ⟨a', c1, c2, c3⟩ hl
    obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before e2 e1
    rw [← ek] at e3
    cases e3.symm.trans c1
    rw [← hqw, q2] at c2
    cases hst : e.step with
    | bridge s' k =>
      exfalso
      unfold detachedCaller at c2
      rw [hst] at c2
      dsimp only at c2
      split_ifs at c2; all_goals cases c2
    | face s' runs =>
      have hdet : detachedCaller (x.primary.finite j ω).2.1 a e = freshCaller (x.primary.finite j ω).2.1 e.child true := by simp [detachedCaller, hst]
      rw [hdet] at e3 c3
      have hpos : 0 < e.child.filling.1 := by
        refine Nat.pos_of_ne_zero fun h => ?_
        rw [F2 j _ e3, show (freshCaller (x.primary.finite j ω).2.1 e.child true).disk.filling.1 = e.child.filling.1 from rfl, h, Nat.cast_zero, zero_div] at hl
        exact lt_irrefl _ hl
      have hR : ringAt x ω b I j = facePanel (x.primary.finite j ω).2.1 z e := by unfold ringAt; rw [z1, e1]
      have hss : s' = s := by
        change (true && physicalDirection (x.primary.finite j ω).2.1 e.child.outerFlag) = _ at c3
        rw [Bool.true_and] at c3
        rw [P1480.face_side z3 z2 hst hpos, hs, ← hw', c3]
      subst hss
      exact ⟨z, e, runs, z1, e1, hst, e3, hR, by rw [hR]; exact P1481.panel_outer z2 hst, hpos, z2, z3⟩
  have ht : turned (surfaceInput x ω) (P598.kid b n) = leftBit (x.primary.limit ω).tree (P598.kid b n) := by
    unfold P2067.turned
    rw [ite_eq_right (by rw [ek]; exact (P1696.child_ne b n).1)]; rfl
  -- the outer length
  have hR : Tendsto (fun j => ((ringAt x ω b I j).outer : ℝ) / x.primary.scale j) atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [key, S'.typ.base.ring b (ε / 2) (half_pos hε), hP.eventually_gt_atTop 0, Metric.tendsto_nhds.1 F1 (ε / 2) (half_pos hε)] with j ⟨z, e, runs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ j2 j3 j4
    have k := j2 e (List.mem_of_getElem? a2) _ runs a3
    rw [(P1172.event_face a8 a3).2.1] at k
    rw [F2 j _ a4, show (freshCaller (x.primary.finite j ω).2.1 e.child true).disk.filling.1 = e.child.filling.1 from rfl, Real.dist_eq] at j4
    have k' : |(runs.length : ℝ) / x.primary.scale j - e.child.filling.1 / x.primary.scale j| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos j3, div_lt_iff₀ j3]; exact k
    rw [a6, Real.dist_eq]
    rw [abs_lt] at k' j4 ⊢
    constructor <;> linarith [k'.1, k'.2, j4.1, j4.2]
  have run := S'.face_run (A := b) hL hR (key.mono fun j ⟨z, e, runs, a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨I j, z, e, s, runs, a1, a2, a3, a4, a5, a6, a7⟩)
  rw [← ht] at run
  have hr : 0 < onRing s L c := by
    cases s <;> simp only [onRing]
    · exact mul_pos (by linarith) hL
    · exact mul_pos h0 hL
  refine sits_run S T run (ring_cont F T (.inr ⟨b, n, _, τ, q, rfl, hB, q1, q2⟩)) fun η hη => ⟨min (η / 8) (onRing s L c), lt_min (by positivity) hr, ?_⟩
  filter_upwards [key, (S'.slice (η / 8) (by positivity)).2 b, Metric.tendsto_nhds.1 F1 (η / 8) (by positivity), Metric.tendsto_nhds.1 hR (η / 8) (by positivity), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (8 / η)]
    with j ⟨z, e, runs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ j2 j3 j4 j5 j6 a ha i v hv hi
  cases a4.symm.trans ha
  change e.child.boundary[i]? = some v at hv
  obtain ⟨hi1, hi2⟩ := lt_min_iff.1 hi
  have i0 : 0 < i := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hr] at hi2
    exact lt_irrefl _ hi2
  obtain ⟨o, o1, o2, o3⟩ := slot_near a9 a8 a3 (fun lo hi g1 g2 => (j2 e (List.mem_of_getElem? a2) _ runs a3 lo hi g1 g2).le) i0 hv
  refine ⟨o, a6 ▸ o1, ?_, a5 ▸ o3⟩
  rw [F2 j _ a4, show (freshCaller (x.primary.finite j ω).2.1 e.child true).disk.filling.1 = e.child.filling.1 from rfl, Real.dist_eq] at j3
  rw [a6, Real.dist_eq] at j4
  rw [div_lt_iff₀ hη] at j6
  have hE : η / 8 * x.primary.scale j + 1 ≤ η / 4 * x.primary.scale j := by linarith
  clear hs hB run hr hi2
  have hP0 := j5.ne'
  cases s with
  | left =>
    dsimp only [onRing] at o2 hi1
    have o4 : |(o : ℝ) / x.primary.scale j - (e.child.filling.1 / x.primary.scale j - i / x.primary.scale j)| ≤ η / 4 := by
      rw [← sub_div, ← sub_div, abs_div, abs_of_pos j5, div_le_iff₀ j5]; exact o2.trans hE
    rw [abs_lt] at j3 j4 hi1 ⊢
    rw [abs_le] at o4
    constructor <;> linarith [j3.1, j3.2, hi1.1, hi1.2, o4.1, o4.2]
  | right =>
    dsimp only [onRing] at o2 hi1
    have o4 : |(o : ℝ) / x.primary.scale j - (runs.length / x.primary.scale j - e.child.filling.1 / x.primary.scale j + i / x.primary.scale j)| ≤ η / 4 := by
      rw [← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos j5, div_le_iff₀ j5]; exact o2.trans hE
    rw [abs_lt] at j3 j4 hi1 ⊢
    rw [abs_le] at o4
    constructor <;> linarith [j3.1, j3.2, j4.1, j4.2, hi1.1, hi1.2, o4.1, o4.2]

/-- **`P2185.Gap4`.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap4 := by
  intro κ Ω _ x hx _
  filter_upwards [P1860.fit_ae hT hF hx] with ω ⟨S, S'⟩ D V T
  exact ⟨fun p c hp _ _ => blue_sits S S' T hp, fun p c hp _ h => red_sits S S' T hp h, fun b n s τ L c h h0 h1 => whole_sits S S' T h h0 h1⟩

end CriticalFK.P2232
#print axioms CriticalFK.P2232.Gap4_of
#check (CriticalFK.P2232.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2185.Gap4)
