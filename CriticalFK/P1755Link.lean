import CriticalFK.P1755Late
import CriticalFK.P1341Neutral
import CriticalFK.P1343Limit

/-! P1755: a chart whose requests are not linked is not realized from some size on, at one sample whose nodes converge to good
nodes. If a mark begins a piece, the cut before it lies on the same step or slot at infinitely many sizes; so both have the same
place in the limit, and no other cut has the place of a mark. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1755
open I01 S08 P1153 P1374 P1160 P1302 P1597

/-- Different places give different numbers on every fine enough scale. -/
theorem floor_ne {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : t ≠ u) : ∀ᶠ N : ℝ in atTop, ⌊N * t⌋₊ ≠ ⌊N * u⌋₊ := by
  have lim : ∀ {s : ℝ}, 0 ≤ s → Tendsto (fun N : ℝ => ((⌊N * s⌋₊ : ℕ) : ℝ) / N) atTop (𝓝 s) := fun {s} hs =>
    (tendsto_nat_floor_mul_div_atTop hs).congr fun N => by rw [mul_comm]
  by_contra hn
  exact h (tendsto_nhds_unique_of_frequently_eq (lim ht) (lim hu) ((not_eventually.1 hn).mono fun N hN => by rw [not_not.1 hN]))

/-- The marks stand at different places. -/
def Apart (m : MosaicMarks) : Prop := ∀ (lo hi : ℚ) k (lo' hi' : ℚ) k', lo < hi → lo' < hi' →
  mosaicTime m (.mark lo hi k) = mosaicTime m (.mark lo' hi' k') → MosaicTime.mark lo hi k = .mark lo' hi' k'

/-- The place where a request ends. -/
def endAt (m : MosaicMarks) (r : MosaicRequest) : ℝ := ((P1300.endsAt r).map (mosaicTime m)).getD 0

theorem time_nonneg {m : MosaicMarks} {t : MosaicTime} (h : t.Interior m) : 0 ≤ mosaicTime m t := by
  cases t with
  | mark lo hi k => exact h.1.trans h.2.2.1.le
  | stop => exact zero_le_one
  | _ => exact le_rfl

/-- A cut of a ring at the place of a mark is this mark. -/
theorem same_mark {m : MosaicMarks} (hA : Apart m) {lo hi : ℚ} {k : ℕ} (hlt : lo < hi) {u : MosaicTime} (hu : u.Interior m)
    (h0 : 0 < mosaicTime m (.mark lo hi k)) (h1 : u = .stop → mosaicTime m (.mark lo hi k) < 1)
    (he : mosaicTime m u = mosaicTime m (.mark lo hi k)) : u = .mark lo hi k := by
  cases u with
  | mark lo' hi' k' => exact hA _ _ _ _ _ _ hu.2.1 hlt he
  | stop => exact absurd he (h1 rfl).ne'
  | _ => exact absurd he h0.ne

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- No designated jump stands at the place of a mark. -/
theorem no_jump_mark (g : Base p ω) (hq : Positive (mosaicRequests c.key.requests))
    {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {x₀ : ℝ} (h0 : 0 ≤ x₀)
    (hG0 : G (path v) x₀.toNNReal = 0) {i : ℕ}
    (h : ∃ᶠ j in atTop, ∃ l, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n i = some l ∧
      (⌊T p j * x₀⌋₊ = l ∨ ⌊T p j * x₀⌋₊ = l + 1)) : False := by
  obtain ⟨I, τ, -, h2, h3, h4⟩ := designated_limit g hv hf hq (P1513.designated_persist g hv hf hq (h.mono fun j ⟨l, hl, _⟩ => by rw [hl]; rfl))
  have h5 : Tendsto (fun j => ((⌊T p j * x₀⌋₊ : ℕ) : ℝ) / T p j) atTop (𝓝 x₀) :=
    ((tendsto_nat_floor_mul_div_atTop h0).comp (T_atTop g.scale)).congr fun j => by simp only [Function.comp, mul_comm]
  have key : ∀ e ≤ 1, (∃ᶠ j in atTop, ⌊T p j * x₀⌋₊ = I j + e) → False := by
    intro e he h6
    have h7 : End p ω a v (fun j => I j + e) τ := .inr ⟨h2, I, e, he, h3, .of_forall fun j => rfl⟩
    have h8 : x₀ = τ := same_limit g h5 (h7.tendsto g hv) h6
    rw [h8, Real.toNNReal_coe] at hG0
    exact h2 hG0
  have h9 : ∃ᶠ j in atTop, ⌊T p j * x₀⌋₊ = I j + 0 ∨ ⌊T p j * x₀⌋₊ = I j + 1 :=
    (h.and_eventually h4).mono fun j ⟨⟨l, q1, q2⟩, q3⟩ => by
      cases Option.some.inj (q1.symm.trans q3)
      exact q2
  rcases frequently_or_distrib.1 h9 with h | h
  · exact key 0 zero_le_one h
  · exact key 1 le_rfl h

/-- **Clocks.** A mark at which a sweep or a stop begins is the end of a sweep. -/
theorem clock_mark (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hA : Apart m)
    {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) {lo hi' : ℚ} {k : ℕ}
    (hr : (∃ a u, r = .sweep a (.mark lo hi' k) u) ∨ ∃ a, r = .terminal a (.mark lo hi' k))
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ r' ∈ mosaicRequests c.key.requests, P1300.endsAt r' = some (.mark lo hi' k) := by
  have hq : Positive (mosaicRequests c.key.requests) := by
    obtain ⟨j, hj⟩ := h.exists
    exact P1404.positive_of hj.1.2.1
  have hint : MosaicTime.Interior m (.mark lo hi' k) := by
    obtain ⟨j, hj⟩ := h.exists
    have hv := (P865.adm_of hj.1).valid i r hi
    rcases hr with ⟨a, u, rfl⟩ | ⟨a, rfl⟩
    · exact hv.2.2.2.1.1
    · exact hv.2.2.2.1.1
  have hfirst : ∀ j, (X p ω c m j i r).first = ⌊T p j * mosaicTime m (.mark lo hi' k)⌋₊ := by
    intro j; rcases hr with ⟨a, u, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  generalize hx : mosaicTime m (.mark lo hi' k) = x₀ at hfirst
  have h0 : 0 < x₀ := hx ▸ hint.1.trans_lt hint.2.2.1
  have hbig : ∀ᶠ j in atTop, 0 < ⌊T p j * x₀⌋₊ := by
    filter_upwards [(T_atTop g.scale).eventually_ge_atTop x₀⁻¹] with j hj
    refine Nat.floor_pos.2 ?_
    calc (1 : ℝ) = x₀⁻¹ * x₀ := (inv_mul_cancel₀ h0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hj h0.le
  have h1 : ∃ᶠ j in atTop, ∃ s : Fin (mosaicRequests c.key.requests).length, c.Realized (p.finite j ω) (p.scale j) m ∧
      0 < ⌊T p j * x₀⌋₊ ∧ (mosaicRequests c.key.requests)[s].address = r.address ∧
      ((mosaicRequests c.key.requests)[s].isSweep = true ∨ (mosaicRequests c.key.requests)[s].isJump = true) ∧
      (X p ω c m j s (mosaicRequests c.key.requests)[s]).last = ⌊T p j * x₀⌋₊ := by
    refine (h.and_eventually ((noGap_ev g hG hQ c).and hbig)).mono ?_
    rintro j ⟨h1, h2, h3⟩
    obtain ⟨q, h4, h5, h6, h7⟩ := h2 h1 _ (piece_mem hi) (by rw [← hfirst j] at h3; exact h3)
    obtain ⟨s, h8, h9⟩ := piece_read h4
    obtain ⟨hs, h10⟩ := List.getElem?_eq_some_iff.1 h8
    have h11 : (mosaicRequests c.key.requests)[(⟨s, hs⟩ : Fin _)] = q.request := h10
    refine ⟨⟨s, hs⟩, h1, h3, ?_, ?_, ?_⟩
    · rw [h11, h5, P865.request_eq]
    · rw [h11]; exact h6
    · rw [h11, ← hfirst j]
      exact (congrArg MosaicPiece.last h9).symm.trans h7
  obtain ⟨⟨s, hs⟩, h1⟩ := pigeon h1
  have hr' : (mosaicRequests c.key.requests)[s]? = some (mosaicRequests c.key.requests)[s] := List.getElem?_eq_getElem hs
  have hmem : (mosaicRequests c.key.requests)[s] ∈ mosaicRequests c.key.requests := List.getElem_mem hs
  refine ⟨_, hmem, ?_⟩
  change ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧
      0 < ⌊T p j * x₀⌋₊ ∧ (mosaicRequests c.key.requests)[s].address = r.address ∧
      ((mosaicRequests c.key.requests)[s].isSweep = true ∨ (mosaicRequests c.key.requests)[s].isJump = true) ∧
      (X p ω c m j s (mosaicRequests c.key.requests)[s]).last = ⌊T p j * x₀⌋₊ at h1
  generalize (mosaicRequests c.key.requests)[s] = r' at h1 hr'
  obtain ⟨-, -, -, hra, hs', -⟩ := h1.exists
  have hval : ∀ j, c.Realized (p.finite j ω) (p.scale j) m → (X p ω c m j s r').Valid (p.scale j) (mosaicRequests c.key.requests) m :=
    fun j hj => (P865.adm_of hj.1).valid s r' hr'
  obtain ⟨a, v, hv, hf⟩ := follow g r'.address (P1513.persist g r'.address (h1.mono fun j hj =>
    P865.caller_of (hval j hj.1) (by rintro ⟨t, u, rfl⟩; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hs')))
  have hG0 : G (path v) x₀.toNNReal = 0 := by
    have := (hQ lo hi' k (by exact_mod_cast hint.2.1) a v hv).1
    rwa [hx] at this
  by_cases hj : r'.isJump = true
  · refine (no_jump_mark (c := c) (m := m) (i := s) g hq hv hf h0.le hG0 (h1.mono fun j ⟨q1, _, _, _, q2⟩ => ?_)).elim
    obtain ⟨q3, q4⟩ := jump_first hr' hj (hval j q1)
    exact ⟨_, q3, .inr (q2.symm.trans q4)⟩
  · cases r' with
    | sweep b t u =>
      have h2 : ∃ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m b u ∧ 0 < ⌊T p j * x₀⌋₊ ∧
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m b u = ⌊T p j * x₀⌋₊ :=
        h1.mono fun j hj => ⟨(hval j hj.1).2.2.2.2.1, hj.2.1, hj.2.2.2.2⟩
      obtain ⟨j₀, hj1, hj2, hj3⟩ := h2.exists
      refine congrArg some ?_
      cases u with
      | mark lo₁ hi₁ k₁ =>
        refine hA _ _ _ _ _ _ hj1.1.2.1 hint.2.1 ?_
        by_contra hne
        rw [hx] at hne
        obtain ⟨j, hj, q1⟩ := (h2.and_eventually ((T_atTop g.scale).eventually (floor_ne (time_nonneg hj1.1) h0.le hne))).exists
        exact q1 hj.2.2
      | start => rw [← hj3] at hj2; exact absurd hj2 (lt_irrefl _)
      | stop => exact absurd rfl hj1.2.1
      | beforeJump i' =>
        refine (no_jump_mark (c := c) (m := m) (i := i') g hq hv hf h0.le hG0 (h2.mono fun j ⟨q1, _, q2⟩ => ?_)).elim
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (q1.2.2 i' (.inl rfl))
        simp only [requestStep, hl, Option.getD_some] at q2
        exact ⟨l, hl, .inl q2.symm⟩
      | afterJump i' =>
        refine (no_jump_mark (c := c) (m := m) (i := i') g hq hv hf h0.le hG0 (h2.mono fun j ⟨q1, _, q2⟩ => ?_)).elim
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (q1.2.2 i' (.inr rfl))
        simp only [requestStep, hl, Option.map_some, Option.getD_some] at q2
        exact ⟨l, hl, .inr q2.symm⟩
    | _ => simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hs' hj

/-- On a long ring the places of all ends of slices which are not the place x are seen. -/
theorem ends_ev (q : MosaicRequests) (m : MosaicMarks) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N : ℝ in atTop, 0 < ⌊N * x⌋₊ ∧ ∀ r ∈ q, ∀ u, P1300.endsAt r = some u → u.Interior m → ⌊N * x⌋₊ = ⌊N * mosaicTime m u⌋₊ → mosaicTime m u = x := by
  have h1 : ∀ᶠ N : ℝ in atTop, ∀ s : Fin q.length, ∀ u, P1300.endsAt q[s] = some u → u.Interior m →
      ⌊N * x⌋₊ = ⌊N * mosaicTime m u⌋₊ → mosaicTime m u = x := by
    refine eventually_all.2 fun s => ?_
    cases hs : P1300.endsAt q[s] with
    | none => exact .of_forall fun N u h => by cases h
    | some w =>
      by_cases hw : w.Interior m ∧ mosaicTime m w ≠ x
      · filter_upwards [floor_ne hx.le (time_nonneg hw.1) (Ne.symm hw.2)] with N hN u hu _ he
        cases hu
        exact absurd he hN
      · refine .of_forall fun N u hu hi _ => ?_
        cases hu
        by_contra hne
        exact hw ⟨hi, hne⟩
  filter_upwards [h1, eventually_ge_atTop x⁻¹] with N h2 h3
  refine ⟨Nat.floor_pos.2 ?_, fun r hr => ?_⟩
  · calc (1 : ℝ) = x⁻¹ * x := (inv_mul_cancel₀ hx.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hx.le
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hr
    exact h2 ⟨s, hs⟩

theorem below_one {N : ℕ} {x : ℝ} (h : ⌊(N : ℝ) * x⌋₊ < N) : x < 1 := by
  by_contra hn
  refine absurd (Nat.le_floor ?_) (not_le.2 h)
  nlinarith [not_lt.1 hn, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- **The central ring.** -/
theorem central_mark (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hA : Apart m)
    {i : ℕ} {lo hi' : ℚ} {k : ℕ} {w : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.central (.mark lo hi' k) w))
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ r' ∈ mosaicRequests c.key.requests, P1300.endsAt r' = some (.mark lo hi' k) := by
  have hint : MosaicTime.Interior m (.mark lo hi' k) := by
    obtain ⟨j, hj⟩ := h.exists
    exact ((P865.adm_of hj.1).valid i _ hi).2.2.2.1
  have h0 : 0 < mosaicTime m (.mark lo hi' k) := hint.1.trans_lt hint.2.2.1
  have hblue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ)) atTop atTop := by
    refine (g.blue.pos_mul_atTop g.len g.scale).congr' ?_
    filter_upwards [g.scale.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  obtain ⟨j, h1, h2, h3, h4⟩ := (h.and_eventually ((P1404.live_ev g (dense_of hG) hQ c).and
    (hblue.eventually (ends_ev (mosaicRequests c.key.requests) m h0)))).exists
  have A := P865.adm_of h1.1
  have hF := filled_of h1.1 (h2 h1)
  obtain ⟨-, a1, a2, a3, a4⟩ := P1343.central_data (A.valid i _ hi)
  set o := (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.central (.mark lo hi' k) w)).outerStart with ho
  have hpos : 0 < o := a1 ▸ h3
  obtain ⟨q, b1, ⟨t, u, b2⟩, b3, b4⟩ := hF.2.1 (o - 1) (by omega)
  obtain ⟨s, b5, b6⟩ := piece_read b1
  rw [b2] at b5 b6
  obtain ⟨-, d1, d2, d3, d4⟩ := P1343.central_data (A.valid s _ b5)
  have hvs := A.valid s _ b5
  rw [b6] at b3 b4
  have hne : s ≠ i := by
    rintro rfl
    rw [hi] at b5
    cases b5
    omega
  have hsep := A.separate s _ i _ b5 hi hne
  simp only [MosaicPiece.Separate, P865.request_eq] at hsep
  have hstop : ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m u⌋₊ = ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m (.mark lo hi' k)⌋₊ := by
    rw [← d2, ← a1]; omega
  have hu := hvs.2.2.2.2.1
  refine ⟨_, List.mem_of_getElem? b5, congrArg some ?_⟩
  exact same_mark hA hint.2.1 hu h0 (fun _ => below_one (N := palmBlue (p.finite j ω)) (by rw [← a1]; omega))
    (h4 _ (List.mem_of_getElem? b5) u rfl hu hstop.symm)

theorem chunk_valid {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i : ℕ} {n : S12.Address} {ε : ℚ} {t u : MosaicTime}
    (hv : (readMosaicPiece x P q m i (.chunk n ε t u)).Valid P q m) : 0 < ε ∧ t.Interior m ∧ u.Interior m := by
  unfold MosaicPiece.Valid at hv
  rw [P865.request_eq] at hv
  exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩

/-- **The rings of the callers.** -/
theorem chunk_mark (g : Base p ω) (hA : Apart m)
    {i : ℕ} {lo hi' : ℚ} {k : ℕ} {n : S12.Address} {ε : ℚ} {w : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.chunk n ε (.mark lo hi' k) w))
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ r' ∈ mosaicRequests c.key.requests, P1300.endsAt r' = some (.mark lo hi' k) := by
  have hint : MosaicTime.Interior m (.mark lo hi' k) := by
    obtain ⟨j, hj⟩ := h.exists
    exact (chunk_valid ((P865.adm_of hj.1).valid i _ hi)).2.1
  have h0 : 0 < mosaicTime m (.mark lo hi' k) := hint.1.trans_lt hint.2.2.1
  have hring : P865.isRing (.chunk n ε (.mark lo hi' k) w) = true := rfl
  have hval : ∃ᶠ j in atTop, (X p ω c m j i (.chunk n ε (.mark lo hi' k) w)).Valid (p.scale j) (mosaicRequests c.key.requests) m :=
    h.mono fun j hj => (P865.adm_of hj.1).valid i _ hi
  have hε : 0 < ε := by obtain ⟨j, hj⟩ := hval.exists; exact (chunk_valid hj).1
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨a, v, -, hf⟩ := follow g n (P1513.persist g n (hval.mono fun j hj => by
    obtain ⟨c, -, -, -, -, -, hc, -⟩ := P1343.ring_data hring hj
    exact ⟨c, hc⟩))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ends_ev (mosaicRequests c.key.requests) m h0)
  obtain ⟨j, h1, h2, h3, h4, h5⟩ := (h.and_eventually (hf.and ((g.ring a (ε / 2) (by positivity)).and
    (((g.scale.const_mul_atTop (show (0 : ℝ) < ε / 2 by positivity)).eventually_ge_atTop N₀).and (g.scale.eventually_gt_atTop 0))))).exists
  have A := P865.adm_of h1.1
  obtain ⟨d, l, z, e, side, runs, -, -, he, hs, hl, hl', -, a1, a2, a3, a4, -, hbig⟩ := P1343.ring_data hring (A.valid i _ hi)
  have hmem : e ∈ requestTrace (p.finite j ω) a := P1374.trace_same h2 ▸ List.mem_of_getElem? he
  have b1 := abs_lt.1 (h3 e hmem side runs hs)
  have hlen : N₀ ≤ runs.length := by
    refine h4.trans ?_
    change (ε : ℝ) * _ < _ at hbig
    rw [Nat.cast_max] at hbig
    rcases lt_max_iff.1 hbig with h | h
    · nlinarith
    · linarith [b1.1]
  obtain ⟨h6, h7⟩ := hN₀ _ hlen
  change (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.chunk n ε (.mark lo hi' k) w)).outerStart =
    ⌊(runs.length : ℝ) * mosaicTime m (.mark lo hi' k)⌋₊ at a1
  have he' : (mosaicTrace (p.finite j ω) n)[P865.firstAt (p.finite j ω) (p.scale j) m (mosaicRequests c.key.requests) i]? = some e := by
    rw [P865.firstAt_eq hi, hl]; exact he
  obtain ⟨s, r', b2, b3, b4, b5, b6, b7⟩ := P865.ring_full A (P865.mem_rings.2 ⟨_, hi, hring, rfl⟩) he' hs
    (o := ⌊(runs.length : ℝ) * mosaicTime m (.mark lo hi' k)⌋₊ - 1) (by omega)
  rw [P865.firstAt_eq b2, P865.firstAt_eq hi, hl] at b5
  have hvs := A.valid s r' b2
  obtain ⟨d', l', z', e', side', runs', -, -, q1, q2, q3, q4, -, q5, q6, q7, q8, -⟩ := P1343.ring_data b3 hvs
  obtain rfl : l' = l := q3.symm.trans b5
  rw [b4] at q1
  cases Option.some.inj (q1.symm.trans he)
  cases q2.symm.trans hs
  have hne : s ≠ i := by
    rintro rfl
    rw [hi] at b2
    cases b2
    omega
  have hsep := A.separate s r' i _ b2 hi hne
  have hlow : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m s r').outerStop =
      ⌊(runs.length : ℝ) * mosaicTime m (.mark lo hi' k)⌋₊ := by
    cases r' with
    | face _ _ | chunk _ _ _ _ =>
      simp only [MosaicPiece.Separate, P865.request_eq] at hsep
      have := hsep b4
      omega
    | _ => cases b3
  refine ⟨r', List.mem_of_getElem? b2, ?_⟩
  cases r' with
  | chunk n' ε' t u =>
    have hu := (chunk_valid hvs).2.2
    refine congrArg some (same_mark hA hint.2.1 hu h0 (fun _ => below_one (N := runs.length) (by omega))
      (h7 _ (List.mem_of_getElem? b2) u rfl hu (hlow.symm.trans q6)))
  | face n' ε' =>
    change _ = ⌊(runs.length : ℝ) * 1⌋₊ at q6
    rw [mul_one, Nat.floor_natCast] at q6
    omega
  | _ => cases b3

/-- **Linked from some size on.** -/
theorem linked_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hA : Apart m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → P1300.Linked (mosaicRequests c.key.requests) := by
  by_cases hL : P1300.Linked (mosaicRequests c.key.requests)
  · exact .of_forall fun _ _ => hL
  by_contra hcon
  have h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := (not_eventually.1 hcon).mono fun j hj => (Classical.not_imp.1 hj).1
  refine hL fun r hr lo hi' k hb => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  cases r with
  | sweep a t u => cases Option.some.inj hb; exact clock_mark g hG hQ hA hi (.inl ⟨a, u, rfl⟩) h
  | terminal a t => cases Option.some.inj hb; exact clock_mark g hG hQ hA hi (.inr ⟨a, rfl⟩) h
  | central t u => cases Option.some.inj hb; exact central_mark g hG hQ hA hi h
  | chunk a ε t u => cases Option.some.inj hb; exact chunk_mark g hA hi h
  | _ => cases hb

end CriticalFK.P1755
#print axioms CriticalFK.P1755.linked_ev
