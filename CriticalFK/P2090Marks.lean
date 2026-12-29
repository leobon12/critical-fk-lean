import CriticalFK.P2090Place

/-! P2090, third part: the marks of one chart. Each mark goes to the middle of the step (or of the outer edge) at which the key k' has the cut. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2090
open I01 P1402 P1893 P1987
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut ringId spotAt timeAt spots Mark useI useA useB use_spec oS dS)
open P1921 (St)

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c}

/-- The place of one use of a mark in the twin, in the unit of its axis. -/
def goal (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (i : ℕ) (r : MosaicRequest) (b : Bool) : ℝ :=
  if isCut r = true then
    (((∑ j ∈ before c P m x (ringNamed c P m x (ringId c x P m i r)) (spotAt (pieceOf c x P m i r) b).1, outerOf c k' j : ℕ) : ℝ) + 1/2) /
      ((∑ j ∈ ringNamed c P m x (ringId c x P m i r), outerOf c k' j : ℕ) : ℝ)
  else ((placeOf c P m x k' r.address (spotAt (pieceOf c x P m i r) b).1 : ℝ) + 1/2) / F05.peelingTime P'

/-- The new marks. -/
def newSeeds (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) : Seeds := fun q =>
  if h : ∃ κ : Mark c, q = (4, [], κ.1) then
    (goal c P m x P' k' (useI h.choose) (useA h.choose) (useB h.choose) - P1752.low h.choose) / ((P1752.high h.choose : ℝ) - P1752.low h.choose) else 0

/-- Two uses of one mark have one goal. -/
theorem goal_same (G : St c P m x) {i j : ℕ} {r r' : MosaicRequest} (h : (requests c)[i]? = some r) (h' : (requests c)[j]? = some r') {b b' : Bool}
    {lo hi lo' hi' : ℚ} {n : ℕ} (hb : timeAt r b = some (.mark lo hi n)) (hb' : timeAt r' b' = some (.mark lo' hi' n)) :
    goal c P m x P' k' i r b = goal c P m x P' k' j r' b' := by
  have hs := (P1752.spot_same G.real h h' hb hb').2.2
  by_cases hr : isCut r = true
  · obtain ⟨h1, h2, -⟩ := P1752.mark_ring G.real h h' hr hb hb'
    simp only [goal, ite_eq_left hr, ite_eq_left h1, h2, hs]
  · have hr' : ¬ isCut r' = true := fun h1 => hr (P1752.mark_ring G.real h' h h1 hb' hb).1
    have ha : r.address = r'.address := by
      obtain ⟨-, -, hax⟩ := G.real.1.1.2.2 i j r r' h h' _ _ _ _ n (P1752.timeAt_mem hb) (P1752.timeAt_mem hb')
      cases r <;> cases r' <;> simp_all [isCut, timeAt, markAxis, MosaicRequest.address]
    simp only [goal, ite_eq_right hr, ite_eq_right hr', ha, hs]

/-- A mark which the chart uses stands at the goal of the use. -/
theorem new_time (G : St c P m x) (l : List ℕ) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) {b : Bool} {lo hi : ℚ} {n : ℕ}
    (hb : timeAt r b = some (.mark lo hi n)) : mosaicTime (newSeeds c P m x P' k', l) (.mark lo hi n) = goal c P m x P' k' i r b := by
  have hn : ∃ κ : Mark c, ((4, [], n) : SeedKey) = (4, [], κ.1) := ⟨⟨n, (i, r, b, lo, hi), h, hb⟩, rfl⟩
  have e : n = hn.choose.1 := by simpa using hn.choose_spec
  obtain ⟨h1, h2⟩ := use_spec hn.choose
  obtain ⟨h3, h4, -⟩ := P1752.spots_use G.real hn.choose h (e ▸ hb)
  have hlt : (lo:ℝ) < hi := by exact_mod_cast (P1752.spot_floor G.real h hb).1.2.1
  have h5 : newSeeds c P m x P' k' (4, [], n) = (goal c P m x P' k' i r b - lo) / ((hi:ℝ) - lo) := by
    unfold newSeeds
    rw [dite_eq_left hn, h3, h4, goal_same G h1 h h2 (e ▸ hb)]
  change (lo:ℝ) + ((hi:ℝ) - lo) * newSeeds c P m x P' k' (4, [], n) = _
  rw [h5, mul_div_cancel₀ _ (sub_pos.2 hlt).ne']
  ring

theorem time_use {r : MosaicRequest} {t : MosaicTime} (h : t ∈ r.times) : ∃ b, timeAt r b = some t := by
  cases r <;> simp [MosaicRequest.times] at h
  case terminal => exact ⟨false, by simp [timeAt, h]⟩
  all_goals
    rcases h with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

theorem half_floor {n : ℕ} {L : ℝ} (hL : 0 < L) : ⌊L * (((n:ℝ) + 1/2) / L)⌋₊ = n := by
  rw [mul_div_cancel₀ _ hL.ne', Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- An end of a slice in the twin, also at the two ends of the ring. -/
theorem ring_floor {S : Finset ℕ} {n : ℕ} (R : RingOk c P m x S n) {t : MosaicTime} {m' : MosaicMarks} (h0 : 0 < ∑ j ∈ S, outerOf c k' j)
    (h : ∀ lo hi q, t = .mark lo hi q → mosaicTime m' t =
      (((∑ j ∈ before c P m x S ⌊(n:ℝ) * mosaicTime m t⌋₊, outerOf c k' j : ℕ) : ℝ) + 1/2) / ((∑ j ∈ S, outerOf c k' j : ℕ) : ℝ)) :
    ⌊((∑ j ∈ S, outerOf c k' j : ℕ) : ℝ) * mosaicTime m' t⌋₊ = ∑ j ∈ before c P m x S ⌊(n:ℝ) * mosaicTime m t⌋₊, outerOf c k' j := by
  cases t with
  | mark lo hi q => rw [h lo hi q rfl]; exact half_floor (by exact_mod_cast h0)
  | stop => simp only [mosaicTime, mul_one, Nat.floor_natCast, R.before_all]
  | _ => simp only [mosaicTime, mul_zero, Nat.floor_zero, R.before_zero, Finset.sum_empty]

/-- A mark on a ring stands at the sum of the slices before it, and not at the end of the ring. -/
theorem cut_facts (G : St c P m x) (hp : H22.IsProper (spots c x P m)) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true)
    {b : Bool} {lo hi : ℚ} {n : ℕ} (hb : timeAt r b = some (.mark lo hi n)) :
    ∑ j ∈ before c P m x (ringNamed c P m x (ringId c x P m i r)) (spotAt (pieceOf c x P m i r) b).1, outerOf c (keyOf c P m x) j =
      (spotAt (pieceOf c x P m i r) b).1 ∧ (spotAt (pieceOf c x P m i r) b).1 < (P1302.place (pieceOf c x P m i r)).2 := by
  obtain ⟨R, hj⟩ := ring_ok G h hr
  constructor
  · rw [P1752.spot_cut hr]
    cases b with
    | false => have := R.lo_own hj; rwa [loAt_eq h] at this
    | true => have := R.hi_own hj; rwa [hiAt_eq h] at this
  · have h1 := (P1752.spots_use G.real ⟨n, (i, r, b, lo, hi), h, hb⟩ h hb).2.2
    have h2 := hp ⟨n, (i, r, b, lo, hi), h, hb⟩ (P1302.place (pieceOf c x P m i r)).2 (by rw [h1, P1752.spot_cut hr])
    rwa [h1] at h2

/-- The axis of a clock. -/
theorem clock_len {i : ℕ} {r : MosaicRequest} (hr : isCut r = false) {b : Bool} {t : MosaicTime} (hb : timeAt r b = some t) :
    P1752.spotLen P (spotAt (pieceOf c x P m i r) b) = F05.peelingTime P := by
  cases r with
  | sweep => rfl
  | terminal => rfl
  | chunk | central => simp [isCut] at hr
  | _ => simp [timeAt] at hb

/-- In the twin such a mark lies before the end of the ring. -/
theorem goal_le (G : St c P m x) (hp : H22.IsProper (spots c x P m)) (ho : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c k' j)
    {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true) {b : Bool} {lo hi : ℚ} {n : ℕ}
    (hb : timeAt r b = some (.mark lo hi n)) : goal c P m x P' k' i r b ≤ 1 := by
  obtain ⟨hown, hlt⟩ := cut_facts G hp h hr hb
  obtain ⟨R, -⟩ := ring_ok G h hr
  have hne := R.before_ne hown hlt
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

/-- Such a mark is not at 1 in x. -/
theorem time_ne (G : St c P m x) (hp : H22.IsProper (spots c x P m)) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = true)
    {b : Bool} {lo hi : ℚ} {n : ℕ} (hb : timeAt r b = some (.mark lo hi n)) : mosaicTime m (.mark lo hi n) ≠ 1 := by
  intro h1
  have hlt := (cut_facts G hp h hr hb).2
  have h2 := (P1752.spot_floor G.real h hb).2.1
  rw [h1, mul_one] at h2
  have h3 : P1752.spotLen P (spotAt (pieceOf c x P m i r) b) = ((P1302.place (pieceOf c x P m i r)).2 : ℝ) := by rw [P1752.spot_cut hr]; rfl
  rw [h3, Nat.floor_natCast] at h2
  exact hlt.ne h2

/-- **The marks of one chart**, if the goals lie in the windows. -/
theorem marked_of (hx : Draft c P m x) (hc : codeAt c P m x = c) (hp : H22.IsProper (spots c x P m)) (hP' : 1 < P')
    (hd : ∀ j ∈ sweepSet c, 0 < durOf c k' j) (ho : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c k' j)
    (hw : ∀ i r b lo hi n, (requests c)[i]? = some r → timeAt r b = some (.mark lo hi n) → (lo:ℝ) < goal c P m x P' k' i r b ∧ goal c P m x P' k' i r b < hi) :
    Marked c P m x P' k' (newSeeds c P m x P' k', m.2) := by
  have G := P1921.st_of (hx.whole hc)
  have hT := P1302.peelingTime_pos hP'
  have sum_pos : ∀ {S n j}, RingOk c P m x S n → j ∈ S → 0 < ∑ i ∈ S, outerOf c k' i := fun R hj =>
    Finset.sum_pos (fun i hi => by obtain ⟨r, h1, h2⟩ := R.slices i hi; exact ho i r h1 h2) ⟨_, hj⟩
  -- both ends of a slice
  have ends : ∀ j r t u, (requests c)[j]? = some r → isCut r = true → timeAt r false = some t → timeAt r true = some u →
      (pieceOf c x P m j r).outerStart = ⌊((P1302.place (pieceOf c x P m j r)).2 : ℝ) * mosaicTime m t⌋₊ →
      (pieceOf c x P m j r).outerStop = ⌊((P1302.place (pieceOf c x P m j r)).2 : ℝ) * mosaicTime m u⌋₊ →
      ⌊((∑ i ∈ ringNamed c P m x (ringId c x P m j r), outerOf c k' i : ℕ) : ℝ) * mosaicTime (newSeeds c P m x P' k', m.2) t⌋₊ =
          P1987.cutOf c P m x k' (ringNamed c P m x (ringId c x P m j r)) j ∧
        ⌊((∑ i ∈ ringNamed c P m x (ringId c x P m j r), outerOf c k' i : ℕ) : ℝ) * mosaicTime (newSeeds c P m x P' k', m.2) u⌋₊ =
          P1987.cutOf c P m x k' (ringNamed c P m x (ringId c x P m j r)) j + outerOf c k' j := by
    intro j r t u h hr ht hu e1 e2
    obtain ⟨R, hj⟩ := ring_ok G h hr
    have h0 := sum_pos R hj
    constructor
    · rw [R.lo_cut hj, loAt_eq h, e1]
      refine ring_floor R h0 ?_
      rintro lo hi q rfl
      rw [new_time G _ h ht, goal, ite_eq_left hr, P1752.spot_cut hr, ← e1]
      rfl
    · rw [R.lo_cut hj, ← R.hi_sum hj, hiAt_eq h, e2]
      refine ring_floor R h0 ?_
      rintro lo hi q rfl
      rw [new_time G _ h hu, goal, ite_eq_left hr, P1752.spot_cut hr, ← e2]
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
      rw [new_time G _ hi hb]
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
    rw [new_time G _ h hb, goal, ite_eq_right (by rw [hcut]; simp), hs]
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
      refine ⟨?_, fun h1 => absurd h1 (time_ne G hp h hcut hb)⟩
      rw [new_time G _ h hb]
      exact goal_le G hp ho h hcut hb
    | stop => exact ⟨le_rfl, fun _ => rfl⟩
    | _ => exact ⟨zero_le_one, fun h => h⟩

end CriticalFK.P2090
