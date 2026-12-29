import CriticalFK.P2016Seq
import CriticalFK.P2090

/-! P2016. **The marks can be put, also at the end of a ring.** The proof of `P2090.Gap3_of` with one more case: a mark which stands at the end of its ring in x
has the time 1 there; it gets the time 1 again (`goal1`). All other marks go to the middle of their step, as in `P2090`. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2016
open I01 P1402 P1893 P1987 P2090
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut ringId spotAt timeAt spots Mark useI useA useB use_spec oS dS)
open P1921 (St)

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c}

/-- The place of one use of a mark in the twin: the end of the ring if the mark stands there in x, else the place `P2090.goal`. -/
def goal1 (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (i : ℕ) (r : MosaicRequest) (b : Bool) : ℝ :=
  if (spotAt (pieceOf c x P m i r) b).2 = some (spotAt (pieceOf c x P m i r) b).1 then 1 else goal c P m x P' k' i r b

/-- The new marks. -/
def seeds1 (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) : Seeds := fun q =>
  if h : ∃ κ : Mark c, q = (4, [], κ.1) then
    (goal1 c P m x P' k' (useI h.choose) (useA h.choose) (useB h.choose) - P1752.low h.choose) / ((P1752.high h.choose : ℝ) - P1752.low h.choose) else 0

theorem goal1_same (G : St c P m x) {i j : ℕ} {r r' : MosaicRequest} (h : (requests c)[i]? = some r) (h' : (requests c)[j]? = some r') {b b' : Bool}
    {lo hi lo' hi' : ℚ} {n : ℕ} (hb : timeAt r b = some (.mark lo hi n)) (hb' : timeAt r' b' = some (.mark lo' hi' n)) :
    goal1 c P m x P' k' i r b = goal1 c P m x P' k' j r' b' := by
  unfold goal1
  rw [goal_same G h h' hb hb', (P1752.spot_same G.real h h' hb hb').2.2]

theorem new_time1 (G : St c P m x) (l : List ℕ) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) {b : Bool} {lo hi : ℚ} {n : ℕ}
    (hb : timeAt r b = some (.mark lo hi n)) : mosaicTime (seeds1 c P m x P' k', l) (.mark lo hi n) = goal1 c P m x P' k' i r b := by
  have hn : ∃ κ : Mark c, ((4, [], n) : SeedKey) = (4, [], κ.1) := ⟨⟨n, (i, r, b, lo, hi), h, hb⟩, rfl⟩
  have e : n = hn.choose.1 := by simpa using hn.choose_spec
  obtain ⟨h1, h2⟩ := use_spec hn.choose
  obtain ⟨h3, h4, -⟩ := P1752.spots_use G.real hn.choose h (e ▸ hb)
  have hlt : (lo:ℝ) < hi := by exact_mod_cast (P1752.spot_floor G.real h hb).1.2.1
  have h5 : seeds1 c P m x P' k' (4, [], n) = (goal1 c P m x P' k' i r b - lo) / ((hi:ℝ) - lo) := by
    unfold seeds1
    rw [dite_eq_left hn, h3, h4, goal1_same G h1 h h2 (e ▸ hb)]
  change (lo:ℝ) + ((hi:ℝ) - lo) * seeds1 c P m x P' k' (4, [], n) = _
  rw [h5, mul_div_cancel₀ _ (sub_pos.2 hlt).ne']
  ring

/-- **A mark stands at the end of its ring iff its time is 1.** -/
theorem end_iff (G : St c P m x) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true)
    {b : Bool} {lo hi : ℚ} {n : ℕ} (hb : timeAt r b = some (.mark lo hi n)) :
    (spotAt (pieceOf c x P m i r) b).1 = (P1302.place (pieceOf c x P m i r)).2 ↔ mosaicTime m (.mark lo hi n) = 1 := by
  obtain ⟨-, h2, h3⟩ := P1752.spot_floor G.real h hb
  have hs : (spotAt (pieceOf c x P m i r) b).2 = some (P1302.place (pieceOf c x P m i r)).2 := by rw [P1752.spot_cut hr]
  obtain ⟨h4, -, h5⟩ := h3 _ hs
  have hl : P1752.spotLen P (spotAt (pieceOf c x P m i r) b) = ((P1302.place (pieceOf c x P m i r)).2 : ℝ) := by unfold P1752.spotLen; rw [hs]
  rw [hl] at h2
  constructor
  · intro h6
    rw [h6] at h2
    refine le_antisymm h5 (not_lt.1 fun h8 => ?_)
    have h9 : (0:ℝ) < (P1302.place (pieceOf c x P m i r)).2 := by exact_mod_cast h4
    by_cases h10 : 0 ≤ mosaicTime m (.mark lo hi n)
    · have := (Nat.floor_eq_iff (mul_nonneg h9.le h10)).1 h2.symm
      nlinarith [this.1]
    · rw [Nat.floor_of_nonpos (by nlinarith)] at h2; omega
  · intro h6; rw [h2, h6, mul_one, Nat.floor_natCast]

/-- The goal of a mark on a ring. -/
theorem goal1_cut {i : ℕ} {r : MosaicRequest} (hr : isCut r = true) (b : Bool) : goal1 c P m x P' k' i r b =
    if (spotAt (pieceOf c x P m i r) b).1 = (P1302.place (pieceOf c x P m i r)).2 then 1 else goal c P m x P' k' i r b := by
  have hs : (spotAt (pieceOf c x P m i r) b).2 = some (P1302.place (pieceOf c x P m i r)).2 := by rw [P1752.spot_cut hr]
  unfold goal1
  rw [hs]
  exact if_congr ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩ rfl rfl

theorem goal1_clock {i : ℕ} {r : MosaicRequest} (hr : isCut r = false) {b : Bool} {t : MosaicTime} (hb : timeAt r b = some t) :
    goal1 c P m x P' k' i r b = goal c P m x P' k' i r b := by
  refine ite_eq_right ?_
  cases r with
  | sweep a t u => exact fun h => nomatch h
  | terminal a t => exact fun h => nomatch h
  | chunk | central => simp [isCut] at hr
  | _ => simp [timeAt] at hb

/-- An end of a slice in the twin, also at the two ends of the ring. -/
theorem ring_floor1 {S : Finset ℕ} {n : ℕ} (R : RingOk c P m x S n) {t : MosaicTime} {m' : MosaicMarks} (h0 : 0 < ∑ j ∈ S, outerOf c k' j)
    (h : ∀ lo hi q, t = .mark lo hi q → mosaicTime m' t = if ⌊(n:ℝ) * mosaicTime m t⌋₊ = n then 1 else
      (((∑ j ∈ before c P m x S ⌊(n:ℝ) * mosaicTime m t⌋₊, outerOf c k' j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c k' j : ℕ) : ℝ)) :
    ⌊((∑ j ∈ S, outerOf c k' j : ℕ) : ℝ) * mosaicTime m' t⌋₊ = ∑ j ∈ before c P m x S ⌊(n:ℝ) * mosaicTime m t⌋₊, outerOf c k' j := by
  by_cases h1 : ∃ lo hi q, t = .mark lo hi q
  · obtain ⟨lo, hi, q, h1⟩ := h1
    have h2 := h lo hi q h1
    split_ifs at h2 with h3
    · rw [h2, h3, R.before_all, mul_one, Nat.floor_natCast]
    · exact ring_floor R h0 fun _ _ _ _ => h2
  · exact ring_floor R h0 fun lo hi q h2 => (h1 ⟨lo, hi, q, h2⟩).elim

/-- A mark on a ring stands at the sum of the slices before it. -/
theorem cut_own (G : St c P m x) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true) (b : Bool) :
    ∑ j ∈ before c P m x (ringNamed c P m x (ringId c x P m i r)) (spotAt (pieceOf c x P m i r) b).1, outerOf c (keyOf c P m x) j =
      (spotAt (pieceOf c x P m i r) b).1 := by
  obtain ⟨R, hj⟩ := ring_ok G h hr
  rw [P1752.spot_cut hr]
  cases b with
  | false => have := R.lo_own hj; rwa [loAt_eq h] at this
  | true => have := R.hi_own hj; rwa [hiAt_eq h] at this

/-- In the twin no mark lies behind the end of the ring. -/
theorem goal1_le (G : St c P m x) (ho : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c k' j)
    {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true) {b : Bool} {lo hi : ℚ} {n : ℕ}
    (hb : timeAt r b = some (.mark lo hi n)) : goal1 c P m x P' k' i r b ≤ 1 := by
  rw [goal1_cut hr]
  split_ifs with he
  · exact le_rfl
  have hle := ((P1752.spot_floor G.real h hb).2.2 _ (by rw [P1752.spot_cut hr])).2.1
  obtain ⟨R, -⟩ := ring_ok G h hr
  have hne := R.before_ne (cut_own G h hr b) (lt_of_le_of_ne hle he)
  rw [goal, ite_eq_left hr]
  generalize (spotAt (pieceOf c x P m i r) b).1 = p at hne
  generalize ringNamed c P m x (ringId c x P m i r) = S at hne R
  have hsub : before c P m x S p ⊆ S := Finset.filter_subset _ _
  obtain ⟨j₁, h1, h2⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hne)
  have h3 : ∑ j ∈ before c P m x S p, outerOf c k' j < ∑ j ∈ S, outerOf c k' j :=
    Finset.sum_lt_sum_of_subset hsub h1 h2 (by obtain ⟨r', g1, g2⟩ := R.slices j₁ h1; exact ho j₁ r' g1 g2) fun _ _ _ => Nat.zero_le _
  generalize ∑ j ∈ before c P m x S p, outerOf c k' j = A at h3
  generalize ∑ j ∈ S, outerOf c k' j = B at h3
  have h4 : (A:ℝ) + 1 ≤ B := by exact_mod_cast h3
  have h5 := Nat.cast_nonneg (α := ℝ) A
  rw [div_le_one (by linarith)]; linarith

/-- **The marks of one chart**, if the goals lie in the windows. -/
theorem marked_of (hx : Draft c P m x) (hc : codeAt c P m x = c) (hP' : 1 < P')
    (hd : ∀ j ∈ sweepSet c, 0 < durOf c k' j) (ho : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c k' j)
    (hw : ∀ i r b lo hi n, (requests c)[i]? = some r → timeAt r b = some (.mark lo hi n) → (lo:ℝ) < goal1 c P m x P' k' i r b ∧ goal1 c P m x P' k' i r b < hi) :
    Marked c P m x P' k' (seeds1 c P m x P' k', m.2) := by
  have G := P1921.st_of (hx.whole hc)
  have hT := P1302.peelingTime_pos hP'
  have sum_pos : ∀ {S n j}, RingOk c P m x S n → j ∈ S → 0 < ∑ i ∈ S, outerOf c k' i := fun R hj =>
    Finset.sum_pos (fun i hi => by obtain ⟨r, h1, h2⟩ := R.slices i hi; exact ho i r h1 h2) ⟨_, hj⟩
  -- both ends of a slice
  have ends : ∀ j r t u, (requests c)[j]? = some r → isCut r = true → timeAt r false = some t → timeAt r true = some u →
      (pieceOf c x P m j r).outerStart = ⌊((P1302.place (pieceOf c x P m j r)).2 : ℝ) * mosaicTime m t⌋₊ →
      (pieceOf c x P m j r).outerStop = ⌊((P1302.place (pieceOf c x P m j r)).2 : ℝ) * mosaicTime m u⌋₊ →
      ⌊((∑ i ∈ ringNamed c P m x (ringId c x P m j r), outerOf c k' i : ℕ) : ℝ) * mosaicTime (seeds1 c P m x P' k', m.2) t⌋₊ =
          P1987.cutOf c P m x k' (ringNamed c P m x (ringId c x P m j r)) j ∧
        ⌊((∑ i ∈ ringNamed c P m x (ringId c x P m j r), outerOf c k' i : ℕ) : ℝ) * mosaicTime (seeds1 c P m x P' k', m.2) u⌋₊ =
          P1987.cutOf c P m x k' (ringNamed c P m x (ringId c x P m j r)) j + outerOf c k' j := by
    intro j r t u h hr ht hu e1 e2
    obtain ⟨R, hj⟩ := ring_ok G h hr
    have h0 := sum_pos R hj
    constructor
    · rw [R.lo_cut hj, loAt_eq h, e1]
      refine ring_floor1 R h0 ?_
      rintro lo hi q rfl
      rw [new_time1 G _ h ht, goal1_cut hr, goal, ite_eq_left hr, P1752.spot_cut hr, ← e1]
      rfl
    · rw [R.lo_cut hj, ← R.hi_sum hj, hiAt_eq h, e2]
      refine ring_floor1 R h0 ?_
      rintro lo hi q rfl
      rw [new_time1 G _ h hu, goal1_cut hr, goal, ite_eq_left hr, P1752.spot_cut hr, ← e2]
      rfl
  refine ⟨rfl, G.real.1.1, ?_, hd, ho, ?_, ?_, ?_, ?_⟩
  · -- windows
    intro r hr t ht
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨b, hb⟩ := time_use ht
    cases t with
    | mark lo hi' n =>
      have h1 := (P1752.spot_floor G.real hi hb).1
      have h2 := hw i r b lo hi' n hi hb
      refine ⟨h1.1, h1.2.1, ?_⟩
      rw [new_time1 G _ hi hb]
      exact h2
    | _ => trivial
  · -- clocks
    intro r hr hcut lo hi n ht
    obtain ⟨i, h⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨b, hb⟩ := time_use ht
    have hs : (spotAt (pieceOf c x P m i r) b).1 = stp c P m x r.address (.mark lo hi n) := by
      cases r with
      | sweep a t u => cases b <;> simp only [timeAt, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at hb <;> subst hb <;> rfl
      | terminal a t =>
        cases b with
        | false => simp only [timeAt, Option.some.injEq] at hb; subst hb; rfl
        | true => simp [timeAt] at hb
      | chunk | central => simp [isCut] at hcut
      | _ => simp [timeAt] at hb
    rw [new_time1 G _ h hb, goal1_clock hcut hb, goal, ite_eq_right (by rw [hcut]; simp), hs]
    exact half_floor hT
  · -- rings
    intro j a ε t u h l hl
    have h1 := P1921.piece_desig G h rfl
    rw [show MosaicRequest.address (.chunk a ε t u) = a from rfl, hl] at h1
    obtain ⟨n₁, e, side, runs, -, -, h2, -, h3, h4, -⟩ := P1752.chunk_jump G.real h
    have := ends j _ t u h rfl rfl rfl (by rw [h2]; exact h3) (by rw [h2]; exact h4)
    rw [show ringNamed c P m x (ringId c x P m j (.chunk a ε t u)) = ringAt c P m x a l by rw [Option.some.inj h1]; rfl] at this
    exact this
  · intro j t u h
    have e0 : (P1302.place (pieceOf c x P m j (.central t u))).2 = palmBlue x := rfl
    have e1 : (pieceOf c x P m j (.central t u)).outerStart = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ := rfl
    have e2 : (pieceOf c x P m j (.central t u)).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ := rfl
    have e3 : ringNamed c P m x (ringId c x P m j (.central t u)) = midRing c := rfl
    have := ends j _ t u h rfl rfl rfl (by rw [e0]; exact e1) (by rw [e0]; exact e2)
    rw [e3] at this
    exact this
  · -- the end of a ring
    intro r hr hcut t ht
    obtain ⟨i, h⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨b, hb⟩ := time_use ht
    cases t with
    | mark lo hi n =>
      refine ⟨?_, fun h1 => ?_⟩
      · rw [new_time1 G _ h hb]; exact goal1_le G ho h hcut hb
      · rw [new_time1 G _ h hb, goal1_cut hcut, ite_eq_left ((end_iff G h hcut hb).2 h1)]
    | stop => exact ⟨le_rfl, fun _ => rfl⟩
    | _ => exact ⟨zero_le_one, fun h => h⟩

/-- **The marks can be put.** -/
theorem marks_of : MarksFit := by
  intro c hc bound P hP hlim ok _ s hs J M X J' K H
  have G : ∀ i, St c (P (J i)) (M i) (X i) := fun i => P1921.st_of ((H.chart.good i).2.1.whole (H.code i))
  have hn : c.key.schema.first.Nodup := P1736.schema_nodup (G 0).real
  filter_upwards [outer_ev hP hlim hs H hn, dur_ev hP hlim hs H hn, clock_ev hP hlim hs H hn, ring_ev hP hlim hs H hn] with i a1 a2 a3 a4
  have hx := (H.chart.good i).2.1
  refine ⟨seeds1 c (P (J i)) (M i) (X i) (P (J' i)) (K i), ⟨(H.chart.good i).1.1, (H.chart.good i).1.2⟩,
    marked_of hx (H.code i) (hP _) a2 (fun j r h => a1 j (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1) r h) ?_⟩
  intro j r b lo hi n h hb
  have hj : j ∈ Finset.range (requests c).length := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨hI, hf, -⟩ := P1752.spot_floor (G i).real h hb
  have ht0 : (0:ℝ) ≤ mosaicTime (M i) (.mark lo hi n) := hI.1.trans hI.2.2.1.le
  have hfl := (Nat.floor_eq_iff (mul_nonneg (P1752.spotLen_nonneg (hP (J i)) _) ht0)).1 hf.symm
  by_cases hr : isCut r = true
  · obtain ⟨R, hj'⟩ := ring_ok (G i) h hr
    have hown := cut_own (G i) h hr b
    rw [goal1_cut hr]
    split_ifs with he
    · -- the end of the ring
      have h1 := (end_iff (G i) h hr hb).1 he
      exact ⟨h1 ▸ hI.2.2.1, h1 ▸ hI.2.2.2⟩
    have hlt := lt_of_le_of_ne ((P1752.spot_floor (G i).real h hb).2.2 _ (by rw [P1752.spot_cut hr])).2.1 he
    have hlen : P1752.spotLen (P (J i)) (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b) =
        ((∑ q ∈ ringNamed c (P (J i)) (M i) (X i) (ringId c (X i) (P (J i)) (M i) j r), outerOf c (keyOf c (P (J i)) (M i) (X i)) q : ℕ) : ℝ) := by
      rw [R.total, P1752.spot_cut hr]; rfl
    rw [goal, ite_eq_left hr]
    refine a4 j hj b _ (Finset.mem_powerset.2 fun q hq => ?_) (before c (P (J i)) (M i) (X i) _ (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b).1) (Finset.mem_powerset.2 (Finset.filter_subset _ _)) r lo hi n h hb hI.1 hI.2.1 R.slices
      (R.before_ne hown hlt) _ hI.2.2.1 hI.2.2.2 ?_ ?_
    · obtain ⟨r', g1, -⟩ := R.slices q hq
      exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 g1).1
    · rw [hown, ← hlen]; exact hfl.1
    · rw [hown, ← hlen]; exact hfl.2
  · have hr' : isCut r = false := by simpa using hr
    obtain ⟨T, hT, g, hg, h1⟩ := place_parts c (P (J i)) (M i) (X i) r.address (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b).1
    have hown := place_own hx (H.code i) h hr' hb
    rw [h1] at hown
    have hlen := clock_len (c := c) (P := P (J i)) (m := M i) (x := X i) (i := j) hr' hb
    rw [goal1_clock hr' hb, goal, ite_eq_right hr, h1]
    refine a3 j hj b T (Finset.mem_powerset.2 hT) g (Finset.mem_range.2 (Nat.lt_succ_of_le hg)) r lo hi n h hb hI.1 hI.2.1 _ hI.2.2.1 hI.2.2.2 ?_ ?_
    · rw [hown, ← hlen]; exact hfl.1
    · rw [hown, ← hlen]; exact hfl.2

end CriticalFK.P2016
