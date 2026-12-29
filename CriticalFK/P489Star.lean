import CriticalFK.P489Step

/-! P489: **the value at a vertex of a frontier tends to its limit label.** The vertex is followed to the last state
at which it is on the frontier; there it is on a piece, or left by a bridge. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

abbrev Occ (L : LevelData) (n i : ℕ) (o : Occurrence) (d : DiskDart (L.x n).1.2) : Prop :=
  OccAt (L.x n) (L.split n) (L.word n) i o d

theorem Vals.home_val (V : Vals T ω L) {n i : ℕ} {o : Occurrence} {d} (h : Occ L n i o d) :
    ∃ s, i ≤ s ∧ s ≤ (L.word n).length ∧ V.Vl n s (V.f n d) := by
  obtain ⟨s, P, h1, h2, h3, -, h4⟩ := (V.fill n).home i o d h
  refine ⟨s, h1, h2, P, h3, ?_⟩
  rcases h4 with ⟨-, e, h4⟩ | ⟨o', a', j, -, -, -, -, h4⟩
  · exact .inl ⟨e, h4⟩
  · exact .inr ⟨_, h4⟩

/-- Limits of capped times. -/
theorem exists_sigma (s : ℕ → ℕ) : ∃ σ ≤ fin T ω, Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 σ) :=
  exists_limit (.of_forall fun _ => min_le_right _ _)

theorem ut_nonneg (hL : Level T ω L) (n i : ℕ) : 0 ≤ ut L n i :=
  div_nonneg (Nat.cast_nonneg _) (P165.time_pos (size_one hL n)).le

/-- Late states. -/
def LateS (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (𝒱 : Ultrafilter ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 → ∀ᶠ n in 𝒱, (H : ℝ) < ut L n (s n)

theorem late_of_fin (hL : Level T ω L) {s : ℕ → ℕ}
    (h : Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 (fin T ω))) : LateS T ω L 𝒱 s := by
  intro H hH
  have h1 : H < fin T ω := by rw [← ENNReal.coe_lt_coe, fin_coe hL]; exact hH
  filter_upwards [h.eventually (lt_mem_nhds h1)] with n hn
  have := (lt_min_iff.1 hn).1
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (ut_nonneg hL n _)] at this
  exact this

theorem time_of_lt (hL : Level T ω L) {s : ℕ → ℕ} {σ : ℝ≥0} (hσ : σ < fin T ω)
    (h : Tendsto (fun n => min (ut L n (s n)).toNNReal (fin T ω)) 𝒱 (𝓝 σ)) : Tendsto (fun n => ut L n (s n)) 𝒱 (𝓝 (σ : ℝ)) := by
  refine (NNReal.tendsto_coe.2 h).congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds hσ)] with n hn
  have : (ut L n (s n)).toNNReal < fin T ω := by
    rcases min_lt_iff.1 hn with h1 | h1
    · exact h1
    · exact absurd h1 (lt_irrefl _)
  rw [min_eq_left this.le, Real.coe_toNNReal _ (ut_nonneg hL n _)]

/-- **All values on late pieces are near the target.** -/
theorem Vals.late (V : Vals T ω L) (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {i : ℕ → ℕ} (hi : LateS T ω L 𝒱 i)
    {x : ℕ → ℂ} (hx : ∀ᶠ n in 𝒱, ∃ m, i n ≤ m ∧ V.Vl n m (x n)) :
    Tendsto x 𝒱 (𝓝 ((T.branch ω).parent.chart (T.branch ω).parent.target)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ᶠ n in 𝒱, i n ≤ m n ∧ V.Vl n (m n) (x n) := by
    refine ⟨fun n => if h : ∃ m, i n ≤ m ∧ V.Vl n m (x n) then h.choose else 0, ?_⟩
    filter_upwards [hx] with n hn
    simp only [hn, dite_true]; exact hn.choose_spec
  have hm' : LateS T ω L 𝒱 m := fun H hH => by
    filter_upwards [hi H hH, hm] with n h1 h2
    exact h1.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast h2.1) (P165.time_pos (size_one hL n)).le)
  obtain ⟨σ, hσ, hlim⟩ := exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := 𝒱) m
  obtain rfl : σ = fin T ω := by
    refine le_antisymm hσ (le_of_not_gt fun hlt => ?_)
    obtain ⟨H, h1, h2⟩ := exists_between hlt
    have h3 := time_of_lt hL hlt hlim
    have h4 : (H : ℝ≥0∞) < (T.path ω).1 := by rw [← fin_coe hL]; exact_mod_cast h2
    obtain ⟨n, e1, e2⟩ := ((hm' H h4).and (h3.eventually (gt_mem_nhds (NNReal.coe_lt_coe.2 h1)))).exists
    linarith
  have h1 := V.small hL h𝒱 hlim (fun j hj => ?_) (hm.mono fun n hn => hn.2)
  · rwa [S07.completedTrunk_after (T.branch ω) _ (fin_coe hL).ge] at h1
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, -, hJ⟩ := exists_isJ hL.2.2.2.1 hd
    obtain ⟨a, rfl⟩ := exists_cs a
    obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hJ.jump.2.1
    have h1 : d.time < H := by exact_mod_cast h1
    filter_upwards [hm' H h2, ((jump_lims hL hd hJ).1.mono_left h𝒱).eventually (gt_mem_nhds (NNReal.coe_lt_coe.2 h1))] with n e1 e2 e3
    rw [e3] at e2; linarith

/-- An occurrence of the finite disk is valid. -/
theorem Vals.valid (V : Vals T ω L) {n i : ℕ} {o : Occurrence} {d} (h : Occ L n i o d) :
    ValidOccurrence (L.split n) (wordReadout (L.word n)) i o := by
  obtain ⟨c, l, E, h1, h2, -⟩ := h
  exact ⟨c, h1, h2⟩

theorem Vals.lens (V : Vals T ω L) {n i : ℕ} (h : i ≤ (L.word n).length) (a : F14.Side) :
    hs L n a i = ((V.c n i).get a : ℝ) / L.size n := hs_eq ((V.fill n).lens i h) a

theorem trunk_at (hL : Level T ω L) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < (T.path ω).1) :
    S07.completedTrunk (T.branch ω) t = (T.branch ω).exploration.geometry.trunk t := S07.completedTrunk_before (T.branch ω) t ht

/-- A vertex left by the bridge of a jump. -/
theorem Vals.bridge_jump (V : Vals T ω L) (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {s : ℕ → ℕ} (hs' : ∀ᶠ n in 𝒱, L.step j n = s n) {o : ℕ → Occurrence} {q : Bool} {a : F14.Side}
    {h : ℝ} (A : PosAt T ω L 𝒱 s o d.time q a h) {H l} (F : Fr T ω L 𝒱 H l) (hd : d.time < H) {k : ℕ → ℕ} {x : ℕ → ℂ}
    (hx : ∀ᶠ n in 𝒱, ∃ P, (L.pieces n)[s n]? = some P ∧ s n < (L.word n).length ∧ (L.word n)[s n]? = some (.bridge (o n).side (k n)) ∧
      (V.c n (s n)).get (o n).side ≤ (o n).height + k n ∧ (o n).height ≤ (V.c n (s n)).get (o n).side ∧
      x n = sv P.filling.2 (V.g n (s n) P) (pt T ω L n (s n)) (leaveIdx (V.c n (s n)) (k n) (o n).height (o n).side)) :
    Tendsto x 𝒱 (𝓝 (Bstate (T.branch ω) (cs a) d.time q h)) := by
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  obtain ⟨a', -, hJ⟩ := exists_isJ hL.2.2.2.1 hj
  obtain ⟨a', rfl⟩ := exists_cs a'
  obtain ⟨j1, j2, j3, j4⟩ := jump_lims hL hj hJ
  -- the side of the bridge is the side of the jump, and the jump is negative
  have hall : ∀ᶠ n in 𝒱, (o n).side = a ∧ a' = a ∧
      SignType.sign ((-(k n : ℤ) - 2 : ℤ) : ℝ) = SignType.sign (S07.sideJump (T.path ω) (cs a') d.time) := by
    filter_upwards [hs', hx, h𝒱 j4, A.valid] with n e1 ⟨P, e2, e3, e4, e5, e6, e7⟩ ⟨s₀, e8, e9, e10⟩ e11
    rw [e1, e4] at e8
    obtain rfl := Option.some.inj e8
    exact ⟨e11.2, by rw [← e9, ← e11.2]; rfl, e10⟩
  obtain ⟨n₀, -, rfl, hsign⟩ := hall.exists
  have hneg : S07.sideJump (T.path ω) (cs a') d.time < 0 := by
    have h1 : ((-(k n₀ : ℤ) - 2 : ℤ) : ℝ) < 0 := by push_cast; have : (0 : ℝ) ≤ k n₀ := Nat.cast_nonneg _; linarith
    rw [sign_neg h1] at hsign
    exact sign_eq_neg_one_iff.1 hsign.symm
  have hpos : d.positive = false := by
    rcases hp : d.positive with _ | _
    · rfl
    · exact absurd (hJ.pos.1 hp) (not_lt.2 hneg.le)
  have p1 : d.perimeter = S07.sideLeft (T.path ω) (cs a') d.time - S07.sidePath (T.path ω) (cs a') d.time := (hJ.neg hpos).1
  have hp0 := hJ.jordan.1
  -- the state is the one before the jump
  obtain ⟨q', hq'⟩ := F.exists_at (i := s) hd A.time
  have hqf : stateHeight (T.path ω) (cs a') d.time q = S07.sideLeft (T.path ω) (cs a') d.time :=
    tendsto_nhds_unique A.side ((j2.mono_left h𝒱).congr' (hs'.mono fun n e => by rw [e]))
  obtain rfl : q = false := by
    cases q
    · rfl
    · exact absurd (sub_eq_zero.2 hqf) hJ.jump.2.2
  have hh2 : h ≤ S07.sideLeft (T.path ω) (cs a') d.time := A.le
  -- limits of the numbers
  have hP : ∀ n, (0 : ℝ) < L.size n := fun n => zero_lt_one.trans (size_one hL n)
  have lc : Tendsto (fun n => ((V.c n (s n)).get a' : ℝ) / L.size n) 𝒱 (𝓝 (S07.sideLeft (T.path ω) (cs a') d.time)) := by
    refine (hqf ▸ A.side).congr' ?_
    filter_upwards [hx] with n ⟨P, e2, e3, _⟩
    exact V.lens e3.le a'
  have lk : Tendsto (fun n => (k n : ℝ) / L.size n) 𝒱 (𝓝 d.perimeter) := by
    have h1 := (((j2.sub j3).mono_left h𝒱).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ((size_lim hL).mono_left h𝒱)))
    have e0 : S07.sideLeft (T.path ω) (cs a') d.time - S07.sidePath (T.path ω) (cs a') d.time - 0 = d.perimeter := by rw [p1]; ring
    rw [e0] at h1
    refine h1.congr' ?_
    filter_upwards [hs', hx, hall] with n e1 ⟨P, e2, e3, e4, _⟩ e5
    rw [e1, hs_succ e4, e5.1]
    simp only [Step.side, Step.increment, ite_true]
    have := (hP n).ne'
    push_cast; field_simp; ring
  have hh1 : S07.sidePath (T.path ω) (cs a') d.time ≤ h := by
    have h1 : S07.sideLeft (T.path ω) (cs a') d.time ≤ h + d.perimeter := by
      refine le_of_tendsto_of_tendsto lc (A.height.add lk) ?_
      filter_upwards [hx, hall] with n ⟨P, e2, e3, e4, e5, _⟩ e6
      rw [e6.1] at e5
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast e5) (hP n).le
    linarith
  rw [state_neg hb hJ hpos hh1 hh2]
  -- the slot values
  have hchild : ∀ᶠ n in 𝒱, ∃ P, (L.pieces n)[s n]? = some P ∧ P.filling.1 = k n ∧
      x n = sv P.filling.2 (V.g n (s n) P) (pt T ω L n (s n)) (leaveIdx (V.c n (s n)) (k n) (o n).height a') := by
    filter_upwards [hx, hall] with n ⟨P, e2, e3, e4, e5, e6, e7⟩ e8
    refine ⟨P, e2, (V.fill n).child _ _ _ e2 e4, ?_⟩
    rw [e7, e8.1]
  obtain ⟨-, -, -, hmap, -⟩ := hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j d hj
  set u := (h - S07.sidePath (T.path ω) (cs a') d.time) / d.perimeter with hu
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hp0.le, (div_le_one hp0).2 (by linarith)⟩
  have hup : u * d.perimeter = h - S07.sidePath (T.path ω) (cs a') d.time := div_mul_cancel₀ _ hp0.ne'
  have hm := hmap u hu1
  rw [hup] at hm
  change _ = d.image (h - S07.sidePath (S07.branchPath (T.branch ω)) (cs a') d.time) at hm
  rw [← hm]
  have hkpos : ∀ᶠ n in 𝒱, (0 : ℝ) < k n / L.size n := lk.eventually (lt_mem_nhds hp0)
  cases a' with
  | left =>
    have hf : forward d = false := by unfold forward; rw [← hJ.side, hpos]; rfl
    rw [hf]
    simp only [Bool.false_eq_true, ite_false]
    have e1 : T.map ω j ((T.disk (T.shift j ω)).label (-u)) = T.map ω j ((T.disk (T.shift j ω)).label (1 - u)) := by
      congr 1
      have := P91.label_add_one (T.disk (T.shift j ω)).length (T.disk (T.shift j ω)).1.2 (-u)
      unfold LoopDisk.label
      rw [← this]; congr 1; ring
    change Tendsto x 𝒱 (𝓝 (T.map ω j ((T.disk (T.shift j ω)).label (-u))))
    rw [e1]
    refine V.slot_limit hL h𝒱 hj hs' hchild ?_
    have h1 := (lc.sub A.height).div lk hp0.ne'
    have e2 : (S07.sideLeft (T.path ω) (cs .left) d.time - h) / d.perimeter = 1 - u := by
      rw [hu]; field_simp; linarith
    rw [e2] at h1
    refine h1.congr' ?_
    filter_upwards [hx, hall, hkpos] with n ⟨P, _, _, _, _, e6, _⟩ e8 e9
    have := (hP n).ne'
    have hk0 : (k n : ℝ) ≠ 0 := fun h0 => by rw [h0] at e9; simp at e9
    rw [e8.1] at e6
    change (((V.c n (s n)).left : ℝ) / _ - _) / _ = (((V.c n (s n)).left - (o n).height : ℕ) : ℝ) / k n
    change (o n).height ≤ (V.c n (s n)).left at e6
    rw [Nat.cast_sub e6]; field_simp
  | right =>
    have hf : forward d = true := by unfold forward; rw [← hJ.side, hpos]; rfl
    rw [hf]
    simp only [ite_true]
    refine V.slot_limit hL h𝒱 hj hs' hchild ?_
    have h1 := ((A.height.add lk).sub lc).div lk hp0.ne'
    have e2 : (h + d.perimeter - S07.sideLeft (T.path ω) (cs .right) d.time) / d.perimeter = u := by
      rw [hu]; congr 1; linarith
    rw [e2] at h1
    refine h1.congr' ?_
    filter_upwards [hx, hall, hkpos] with n ⟨P, _, _, _, e5, _, _⟩ e8 e9
    have := (hP n).ne'
    have hk0 : (k n : ℝ) ≠ 0 := fun h0 => by rw [h0] at e9; simp at e9
    rw [e8.1] at e5
    change (_ - ((V.c n (s n)).right : ℝ) / _) / _ = (((o n).height + k n - (V.c n (s n)).right : ℕ) : ℝ) / k n
    change (V.c n (s n)).right ≤ (o n).height + k n at e5
    rw [Nat.cast_sub e5]; push_cast; field_simp

end CriticalFK.P489
