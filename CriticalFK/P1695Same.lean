import CriticalFK.P1695Spot
import CriticalFK.P1695Link

/-! P1695: equal limiting times of a caller come from the text of the chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t t' : S12.PrimaryInput} {C C' : ChartCut c}
  {e a a' : S12.Address} {v v' : S12.PrimaryNode} {val val' : MosaicTime → ℝ≥0}

/-- Marks which come close to each other are the same mark. -/
theorem near_marks {u : MosaicMarks} (h : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (F : Finset MosaicTime) :
    ∀ᶠ n in atTop, ∀ y ∈ F, ∀ y' ∈ F, |mosaicTime (m n) y - mosaicTime (m n) y'| ≤ δ n → mosaicTime u y = mosaicTime u y' := by
  rw [Filter.eventually_all_finset]
  intro y _
  rw [Filter.eventually_all_finset]
  intro y' _
  by_cases he : mosaicTime u y = mosaicTime u y'
  · exact .of_forall fun _ _ => he
  · have h1 := ((time_lim h y).sub (time_lim h y')).abs
    filter_upwards [hδ.eventually_lt h1 (abs_pos.2 (sub_ne_zero.2 he))] with n hn h2
    exact absurd h2 (not_le.2 hn)

/-- The ring of a designated face is long. -/
theorem ring_long (S : Spot c P x m t C e a v) {i : ℕ} {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hg : P865.isRing r = true) (ha : r.address = e) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, ∀ ev side runs, (mosaicTrace (x n) e)[(readMosaicPiece (x n) (P n) (reqs c) (m n) i r).first]? = some ev →
      ev.step = .face side runs → κ * P n < runs.length := by
  obtain ⟨κ, hκ, hD⟩ : ∃ κ : ℚ, 0 < κ ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      designatedStep x P (reqs c) m e i = (mosaicJumpIndices x e P κ true)[m.2[i]?.getD 0]? := by
    have hp := P1159.positive_of S.run.run.real r (List.mem_of_getElem? hr)
    cases r with
    | face b ε => exact ⟨ε, hp b ε (.inr (.inl rfl)), fun x P m => by unfold designatedStep; rw [hr]; exact ite_eq_left ha⟩
    | chunk b ε y z => exact ⟨ε, hp b ε (.inr (.inr ⟨_, _, rfl⟩)), fun x P m => by unfold designatedStep; rw [hr]; exact ite_eq_left ha⟩
    | _ => simp [P865.isRing] at hg
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  refine ⟨κ / 2, half_pos hκ', ?_⟩
  filter_upwards [S.run.run.seq.ring a (κ / 2) (half_pos hκ'), S.spot, S.run.run.seq.scale.eventually_gt_atTop 0] with n h1 h2 h3 ev side runs he hs
  have h4 := desig (x := x n) (P := P n) (m := m n) hr (P865.ring_jump hg).1 ha (P1159.valid_at S.run.run.real hr n)
  rw [hD] at h4
  have h5 := (List.mem_filter.1 (List.mem_of_getElem? h4)).2
  rw [he] at h5
  simp only [Option.map_some, hs, decide_eq_true_eq, true_and] at h5
  have h6 := h1 ev (by rw [← P1374.trace_same h2]; exact List.mem_of_getElem? he) side runs hs
  rw [abs_lt] at h6
  have h8 : (0 : ℝ) < κ * P n := mul_pos hκ' h3
  rcases max_cases runs.length runs.sum with ⟨h7, -⟩ | ⟨h7, -⟩ <;> rw [h7] at h5
  · linarith
  · linarith [h6.1]

/-- **Two requests of one ring are linked by common marks.** -/
theorem ring_linked (S : Spot c P x m t C e a v) {i i' : ℕ} {r r' : MosaicRequest} (hr : (reqs c)[i]? = some r) (hr' : (reqs c)[i']? = some r')
    (hg : P865.isRing r = true) (hg' : P865.isRing r' = true) (ha : r.address = e) (ha' : r'.address = e)
    (h : ∀ᶠ n in atTop, (readMosaicPiece (x n) (P n) (reqs c) (m n) i' r').first = (readMosaicPiece (x n) (P n) (reqs c) (m n) i r).first) :
    Relation.ReflTransGen (Linked (reqs c) e) i i' := by
  by_contra hn
  obtain ⟨u, -, hu, tame⟩ := S.run.marks
  obtain ⟨κ, hκ, hl⟩ := ring_long S hr hg ha
  let F : Finset MosaicTime := ((reqs c).flatMap MosaicRequest.times).toFinset
  have hF : ∀ {j : ℕ} {w : MosaicRequest} {y}, (reqs c)[j]? = some w → y ∈ w.times → y ∈ F := fun h1 h2 =>
    List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? h1, h2⟩)
  have hδ : Tendsto (fun n => 1 / (κ * P n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (S.run.run.seq.scale.const_mul_atTop hκ)
  obtain ⟨n, h1, h2, h3, h4⟩ := (h.and (hl.and ((near_marks hu hδ F).and (S.run.run.seq.scale.eventually_gt_atTop 0)))).exists
  have A : P865.Adm (x n) (P n) (reqs c) (m n) := P865.adm_of (S.run.run.real n).1
  obtain ⟨d, ev, z, side, runs, -, he, -, -, -, hs, -⟩ := P865.ring_read hg (A.valid i r hr)
  rw [ha] at he
  have hf := P865.firstAt_eq (x := x n) (P := P n) (m := m n) hr
  obtain ⟨j, j', ε, y, ε', y', lo, hi, k, lo', hi', k', g1, g2, g3, g4, g5⟩ := neighbours A (P865.mem_rings.2 ⟨r, hr, hg, ha⟩) (P865.mem_rings.2 ⟨r', hr', hg', ha'⟩)
    (by rw [hf, P865.firstAt_eq hr', h1]) (by rw [hf]; exact he) hs (Relation.ReflTransGen (Linked (reqs c) e) i) .refl hn
  have h5 : κ * P n < runs.length := h2 ev side runs he hs
  have h6 := h3 _ (hF g1 (by simp [MosaicRequest.times])) _ (hF g2 (by simp [MosaicRequest.times]))
    (g5.trans (one_div_le_one_div_of_le (mul_pos hκ h4) h5.le))
  have lt : ∀ {j : ℕ} {κ' : ℚ} {y y' : MosaicTime} {lo hi : ℚ} {k : ℕ}, (reqs c)[j]? = some (.chunk e κ' y y') → .mark lo hi k ∈ [y, y'] → lo < hi := by
    intro j κ' y y' lo hi k h7 h8
    have h9 := (A.valid _ _ h7).2.2.2
    rw [P865.request_eq] at h9
    rcases List.mem_cons.1 h8 with h | h
    · have := h9.2.1; rw [← h] at this; exact this.2.1
    · rw [List.mem_singleton] at h
      have := h9.2.2.1; rw [← h] at this; exact this.2.1
  have m1 : MosaicTime.mark lo hi k ∈ [y, .mark lo hi k] := by simp
  have m2 : MosaicTime.mark lo' hi' k' ∈ [.mark lo' hi' k', y'] := by simp
  obtain ⟨rfl, rfl, rfl⟩ := tame.apart _ _ _ _ _ _ (lt g1 m1) (lt g2 m2) h6
  have L : Linked (reqs c) e j j' := ⟨_, _, _, _, _, _, _, _, _, g1, g2, m1, m2⟩
  exact g3 ⟨fun h => h.tail L, fun h => h.tail L.symm⟩

/-- **One jump in one run is one jump in every other run.** -/
theorem one_jump (S : Spot c P x m t C e a v) (S' : Spot c P' x' m' t' C' e a' v') {i i' : ℕ} (h : OneJump c P x m e i i') :
    OneJump c P' x' m' e i i' := by
  obtain ⟨n₀, k₀, h1, h2⟩ := h.exists
  obtain ⟨r, hr, ha, hj, -⟩ := P1692.designated_piece h1
  obtain ⟨r', hr', ha', hj', -⟩ := P1692.designated_piece h2
  have d := fun n => desig (x := x n) (P := P n) (m := m n) hr hj ha (P1159.valid_at S.run.run.real hr n)
  have d' := fun n => desig (x := x n) (P := P n) (m := m n) hr' hj' ha' (P1159.valid_at S.run.run.real hr' n)
  have dd := fun n => desig (x := x' n) (P := P' n) (m := m' n) hr hj ha (P1159.valid_at S'.run.run.real hr n)
  suffices hs : ∀ n, designatedStep (x' n) (P' n) (reqs c) (m' n) e i' = designatedStep (x' n) (P' n) (reqs c) (m' n) e i from
    .of_forall fun n => ⟨_, dd n, (hs n).trans (dd n)⟩
  have first : ∀ᶠ n in atTop, (readMosaicPiece (x n) (P n) (reqs c) (m n) i' r').first = (readMosaicPiece (x n) (P n) (reqs c) (m n) i r).first := by
    filter_upwards [h] with n ⟨k, h3, h4⟩
    rw [d] at h3; rw [d'] at h4
    exact (Option.some.inj h4).trans (Option.some.inj h3).symm
  obtain ⟨n, hn⟩ := first.exists
  have A : P865.Adm (x n) (P n) (reqs c) (m n) := P865.adm_of (S.run.run.real n).1
  have kind : ∀ w : MosaicRequest, w.isJump = true → w.address = e → (∃ ε, w = .bridge e ε) ∨ P865.isRing w = true := by
    intro w h3 h4
    cases w <;> simp_all [MosaicRequest.isJump, P865.isRing, MosaicRequest.address]
  have mix : ∀ {j j' : ℕ} {ε : ℚ} {w : MosaicRequest}, (reqs c)[j]? = some (.bridge e ε) → (reqs c)[j']? = some w → P865.isRing w = true →
      w.address = e → (readMosaicPiece (x n) (P n) (reqs c) (m n) j (.bridge e ε)).first = (readMosaicPiece (x n) (P n) (reqs c) (m n) j' w).first →
      False := by
    intro j j' ε w h3 h4 h5 h6 h7
    obtain ⟨ev, s, l, -, h8, -, h9⟩ := P865.bridge_kind (A.valid _ _ h3)
    obtain ⟨-, ev', -, side, runs, -, h10, -, -, -, h11, -⟩ := P865.ring_read h5 (A.valid _ _ h4)
    rw [h6, ← h7, h9] at h10
    cases h10; rw [h8] at h11; cases h11
  intro n'
  rcases kind r hj ha with ⟨ε, rfl⟩ | hg <;> rcases kind r' hj' ha' with ⟨ε', rfl⟩ | hg'
  · rw [bridge_own A hr hr' hn.symm]
  · exact (mix hr hr' hg' ha' hn.symm).elim
  · exact (mix hr' hr hg ha hn).elim
  · have := ring_linked S hr hr' hg hg' ha ha' first
    clear first hn dd d d' hr' hg' ha' hj' h h2
    induction this with
    | refl => rfl
    | tail _ h5 ih => exact (h5.step (S'.run.run.real n').1.1.2.2 (x' n') (P' n')).symm.trans ih

/-- **Equal times come from the text.** -/
theorem same_times (S : Spot c P x m t C e a v) (S' : Spot c P' x' m' t' C' e a' v') (T : Times c P x m e val) (T' : Times c P' x' m' e val')
    {W W' : ℕ → S12.SidePath} {R R' X X' : S12.SidePath} {s s' : MosaicTime} (K : Chain (reqs c) e W R X s val)
    (_ : Chain (reqs c) e W' R' X' s' val') : SameTimes (reqs c) e val val' := by
  intro y z by_ bz hy hz h
  obtain ⟨u, -, hu, tame⟩ := S.run.marks
  have quiet : ∀ {lo hi : ℚ} {k : ℕ}, Uses (reqs c) e (.mark lo hi k) → G (path v) (val (.mark lo hi k)) = 0 := by
    intro lo hi k h1
    obtain ⟨h2, h3⟩ := mark_time S T hu h1
    have := (tame.quiet lo hi k h3 a v S.node).1
    rwa [← h2, Real.toNNReal_coe] at this
  have pz : 0 < val z := K.pos z (by rintro rfl; exact bz) (by rintro rfl; exact bz) (.inr bz) hz
  cases y with
  | start => rw [h, K.start] at pz; exact absurd pz (lt_irrefl _)
  | stop => exact by_.elim
  | beforeJump i => exact by_.elim
  | mark lo hi k =>
    cases z with
    | mark lo' hi' k' =>
      obtain ⟨h1, h2⟩ := mark_time S T hu hy
      obtain ⟨h3, h4⟩ := mark_time S T hu hz
      obtain ⟨rfl, rfl, rfl⟩ := tame.apart _ _ _ _ _ _ h4 h2 (by rw [← h1, ← h3, h])
      rfl
    | beforeJump i =>
      obtain ⟨-, -, -, h1, -⟩ := jump_time S T hz (.inl rfl)
      rw [h] at h1; exact (h1 (quiet hy)).elim
    | _ => exact bz.elim
  | afterJump i =>
    obtain ⟨H, I, h1, h2, h3⟩ := jump_time S T hy (.inr rfl)
    cases z with
    | mark lo hi k => rw [← h] at h2; exact (h2 (quiet hz)).elim
    | beforeJump i' =>
      obtain ⟨H', I', h4, h5, h6⟩ := jump_time S T hz (.inl rfl)
      rw [h] at h4
      obtain ⟨H₀, g, -⟩ := S.run.run.base
      have h7 : ∀ᶠ n in atTop, I n = I' n := P1374.At.same (p := P1159.seqData P x t H₀) (ω := ()) g S.node h1 h4
      have h8 : OneJump c P x m e i i' := by
        filter_upwards [h3, h6, h7] with n h8 h9 h10 using ⟨I n, h8, by rw [h9, h10]⟩
      have h9 := one_jump S S' h8
      obtain ⟨Hp, g', -⟩ := S'.run.run.base
      have hT : Tendsto (fun j => F05.peelingTime (P' j)) atTop atTop := T_atTop (p := P1159.seqData P' x' t' Hp) g'.scale
      have h10 := (T' _ hz).add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hT)
      rw [add_zero] at h10
      refine time_unique h10 ((T' _ hy).congr' ?_)
      filter_upwards [h9] with n ⟨k, h11, h12⟩
      simp only [requestStep, h11, h12, Option.map_some, Option.getD_some]
      push_cast; ring
    | _ => exact bz.elim

end CriticalFK.P1695
#print axioms CriticalFK.P1695.one_jump
#print axioms CriticalFK.P1695.same_times
