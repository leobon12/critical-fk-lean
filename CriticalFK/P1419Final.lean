import CriticalFK.P1419Site
import CriticalFK.P1172Plan

/-! P1419: `P1172.Gap2`, one level: what is taken in a short time, or after a late time, is small. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1419
open S03 I01 S48 S08 F14 P490
open P491 (levelLengths levelSurvivor levelTrack ut fin)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {U : Ultrafilter ℕ}
  {H : ∀ n, Frame (L.x n).1} {G : ∀ n, Cap (H n).cap → ℂ}

theorem rest_iff (hL : Level T ω L) {n i : ℕ} {d : DiskDart (L.x n).1.2} :
    d ∈ P1172.restDarts (L.x n) (L.split n) (L.word n) i ↔ i ≤ (L.word n).length ∧ d ∈ range (levelSurvivor hL n i).dart := by
  constructor
  · rintro ⟨h1, E, ⟨l, h2, h3⟩, h4⟩
    have h5 := P489.run_unique h2 ((levelTrack hL n).run i h1)
    rw [h5, List.getLast?_append] at h3
    obtain rfl : levelSurvivor hL n i = E := by simpa using h3
    exact ⟨h1, h4⟩
  · rintro ⟨h1, h4⟩
    exact ⟨h1, _, ⟨_, (levelTrack hL n).run i h1, by simp⟩, h4⟩

/-- The step which takes off a side, or the end. -/
theorem taken (hL : Level T ω L) {n i : ℕ} {d : DiskDart (L.x n).1.2} (hi : i ≤ (L.word n).length)
    (hd : d ∈ range (levelSurvivor hL n i).dart) : ∃ i', i ≤ i' ∧ i' ≤ (L.word n).length ∧ d ∈ range (levelSurvivor hL n i').dart ∧
      (i' < (L.word n).length → d ∉ range (levelSurvivor hL n (i' + 1)).dart) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hi
  induction r generalizing i with
  | zero => exact ⟨i, le_rfl, hi, hd, fun h => by omega⟩
  | succ r ih =>
    by_cases h : d ∈ range (levelSurvivor hL n (i + 1)).dart
    · obtain ⟨i', h1, h2⟩ := ih (by omega) h (by omega)
      exact ⟨i', by omega, h2⟩
    · exact ⟨i, le_rfl, hi, hd, fun _ => h⟩

/-- The steps which a family allows. -/
def Allow (L : LevelData) (τ s : ℝ) (n i i' : ℕ) : Prop :=
  (|(i : ℝ) - i'| ≤ s * F05.peelingTime (L.size n) ∧ ∀ e a, (e = i ∨ e = i') → (L.word n)[e]? = some a → (stepSize a : ℝ) ≤ s * L.size n) ∨
  ((τ - s) * F05.peelingTime (L.size n) ≤ i ∧ (τ - s) * F05.peelingTime (L.size n) ≤ i')

theorem family_steps (hL : Level T ω L) {n : ℕ} {τ s : ℝ} {B : Set (DiskDart (L.x n).1.2)}
    (hB : P1172.SweepFamily (L.x n) (L.split n) (L.word n) τ s B) {d d' : DiskDart (L.x n).1.2} (hd : d ∈ B) (hd' : d' ∈ B) :
    ∃ i i', Allow L τ s n i i' ∧
      (i ≤ (L.word n).length ∧ d ∈ range (levelSurvivor hL n i).dart ∧ (i < (L.word n).length → d ∉ range (levelSurvivor hL n (i + 1)).dart)) ∧
      (i' ≤ (L.word n).length ∧ d' ∈ range (levelSurvivor hL n i').dart ∧ (i' < (L.word n).length → d' ∉ range (levelSurvivor hL n (i' + 1)).dart)) := by
  cases hB with
  | off l r h hs =>
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := hd
    obtain ⟨i', k1, k2, k3, k4, k5⟩ := hd'
    rw [rest_iff hL] at h4 h5 k4 k5
    refine ⟨i, i', .inl ⟨le_trans ?_ h, ?_⟩, ⟨h4.1, h4.2, fun h6 h7 => h5 ⟨h6, h7⟩⟩, ⟨k4.1, k4.2, fun h6 h7 => k5 ⟨h6, h7⟩⟩⟩
    · have a1 : (l : ℝ) ≤ i := by exact_mod_cast h1
      have a2 : (i : ℝ) ≤ r := by exact_mod_cast h2.le
      have a3 : (l : ℝ) ≤ i' := by exact_mod_cast k1
      have a4 : (i' : ℝ) ≤ r := by exact_mod_cast k2.le
      rw [abs_le]; constructor <;> linarith
    · rintro e a (rfl | rfl) ha
      · exact hs _ a h1 h2 ha
      · exact hs _ a k1 k2 ha
  | rest l h =>
    rw [rest_iff hL] at hd hd'
    obtain ⟨i, h1, h2, h3⟩ := taken hL hd.1 hd.2
    obtain ⟨i', k1, k2, k3⟩ := taken hL hd'.1 hd'.2
    exact ⟨i, i', .inr ⟨h.trans (by exact_mod_cast h1), h.trans (by exact_mod_cast k1)⟩, ⟨h2, h3⟩, ⟨k2, k3⟩⟩

theorem child_le (a : Step) : a.child ≤ stepSize a := by
  rcases a with ⟨s, j⟩ | ⟨s, runs⟩
  · exact le_rfl
  · exact le_max_right _ _

/-- The size of a jump whose steps are allowed. -/
theorem jump_le (hL : Level T ω L) (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} {c : S05.PinchDisk S05.D} (hj : T.piece ω j = some c) {s : ℝ}
    (h : ∀ᶠ n in U, ∀ a, (L.word n)[L.step j n]? = some a → (stepSize a : ℝ) ≤ s * L.size n) :
    S07.jumpSize (T.path ω) j ≤ s := by
  obtain ⟨a, h1, hJ⟩ := P491.exists_isJ hL.2.2.2.1 hj
  have h2 : S07.jumpSize (T.path ω) j = |S07.sideJump (T.path ω) a c.time| := by unfold S07.jumpSize; rw [h1]
  rw [h2]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, h3, e, c', h4, -, -, -, -, -, h5, -⟩ := (h.and (hU (P491.jump_near hL hj hJ hε))).exists
  have h6 : (0 : ℝ) < L.size n := one_pos.trans (P491.size_one hL n)
  have h7 : (e.child : ℝ) / L.size n ≤ s := by
    rw [div_le_iff₀ h6]
    exact le_trans (by exact_mod_cast child_le e) (h3 e h4)
  linarith [(abs_lt.1 h5).1]

/-- Both cases of `site` with the modulus of the node. -/
theorem site_near (hL : Level T ω L) (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hU : (U : Filter ℕ) ≤ atTop) {η s : ℝ}
    (hη : 0 ≤ η) (hN : P1172.NodeMod T ω η s) {i : ℕ → ℕ} {σ : ℝ≥0} (hσ : Tm T ω L U i σ) {d : ∀ n, DiskDart (L.x n).1.2}
    (hd : ∀ᶠ n in U, i n ≤ (L.word n).length ∧ d n ∈ range (levelSurvivor hL n (i n)).dart ∧
      (i n < (L.word n).length → d n ∉ range (levelSurvivor hL n (i n + 1)).dart))
    (hs : (∀ᶠ n in U, ∀ a, (L.word n)[i n]? = some a → (stepSize a : ℝ) ≤ s * L.size n) ∨ (T.path ω).1.toReal - σ ≤ s)
    {u : ∀ n, Cap (H n).cap} (hu : ∀ᶠ n in U, u n ∈ dartCell (H n).cap (d n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, dist (G n (u n)) (tr T ω σ) < η + ε := by
  rcases site hL hG hU hσ (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2) hu with h | ⟨j, c, hj, rfl, h1, h2⟩
  · exact (h ε hε).mono fun n hn => by linarith
  · obtain ⟨a, h3, -⟩ := P491.exists_isJ hL.2.2.2.1 hj
    have h4 : S07.jumpSize (T.path ω) j ≤ s ∨ (T.path ω).1.toReal - c.time ≤ s := by
      refine hs.imp (fun h => jump_le hL hU hj ?_) id
      filter_upwards [h, h1] with n h5 h6; rw [h6]; exact h5
    obtain ⟨v, hv, hv'⟩ := (P489.trunk_image hL hj).2
    filter_upwards [h2 ε hε] with n ⟨_, ⟨z, hz, rfl⟩, h5⟩
    have h6 := hN.1 j c.time a h3 h4 z hz v hv
    rw [show T.map ω j v = tr T ω c.time from hv'] at h6
    linarith [dist_triangle (G n (u n)) (T.map ω j z) (tr T ω c.time)]

theorem fin_real : (fin T ω : ℝ) = (T.path ω).1.toReal := rfl

/-- The limit times. -/
theorem times_near (hL : Level T ω L) {i i' : ℕ → ℕ} {σ σ' : ℝ≥0} (hσ : Tm T ω L U i σ) (hσ' : Tm T ω L U i' σ') {s : ℝ}
    (h : ∀ᶠ n in U, |(i n : ℝ) - i' n| ≤ s * F05.peelingTime (L.size n)) : |(σ : ℝ) - σ'| ≤ s := by
  have h1 := ((NNReal.tendsto_coe.2 hσ).sub (NNReal.tendsto_coe.2 hσ')).abs
  refine le_of_tendsto h1 (h.mono fun n hn => ?_)
  have hp := P165.time_pos (P491.size_one hL n)
  rw [NNReal.coe_min, NNReal.coe_min, Real.coe_toNNReal _ (P491.ut_nonneg hL n _), Real.coe_toNNReal _ (P491.ut_nonneg hL n _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  unfold ut
  rwa [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]

theorem time_late (hL : Level T ω L) {i : ℕ → ℕ} {σ : ℝ≥0} (hσ : Tm T ω L U i σ) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ n in U, ((T.path ω).1.toReal - s) * F05.peelingTime (L.size n) ≤ i n) : (T.path ω).1.toReal - s ≤ σ ∧ (σ : ℝ) ≤ (T.path ω).1.toReal := by
  have h1 := NNReal.tendsto_coe.2 hσ
  constructor
  · refine ge_of_tendsto h1 (h.mono fun n hn => ?_)
    rw [NNReal.coe_min, Real.coe_toNNReal _ (P491.ut_nonneg hL n _), fin_real]
    exact le_min ((le_div_iff₀ (P165.time_pos (P491.size_one hL n))).2 hn) (by linarith)
  · exact le_of_tendsto' h1 fun n => by rw [NNReal.coe_min, fin_real]; exact min_le_right _ _

/-- **`P1172.Gap2`.** -/
theorem Gap2_of : CriticalFK.P1172.Gap2 := by
  intro Ω _ T ω L hL F 𝒦 hK H G hG hH m s hs hN
  by_contra hcon
  obtain ⟨U, hU, hbad⟩ := P491.ultra hcon
  let α : ℕ → Type := fun n => ((ℕ × ℕ) × (DiskDart (L.x n).1.2 × DiskDart (L.x n).1.2)) × (Cap (H n).cap × Cap (H n).cap)
  have hα : ∀ n, Nonempty (α n) := fun n =>
    let ⟨a, _⟩ := bd_exists (L.x n).1.2 (P491.size_pos hL n) 0
    ⟨((0, 0), (a, a)), (redPoint _, redPoint _)⟩
  let Q : ∀ n, α n → Prop := fun n z => Allow L (T.path ω).1.toReal s n z.1.1.1 z.1.1.2 ∧
    (z.1.1.1 ≤ (L.word n).length ∧ z.1.2.1 ∈ range (levelSurvivor hL n z.1.1.1).dart ∧
      (z.1.1.1 < (L.word n).length → z.1.2.1 ∉ range (levelSurvivor hL n (z.1.1.1 + 1)).dart)) ∧
    (z.1.1.2 ≤ (L.word n).length ∧ z.1.2.2 ∈ range (levelSurvivor hL n z.1.1.2).dart ∧
      (z.1.1.2 < (L.word n).length → z.1.2.2 ∉ range (levelSurvivor hL n (z.1.1.2 + 1)).dart)) ∧
    z.2.1 ∈ dartCell (H n).cap z.1.2.1 ∧ z.2.2 ∈ dartCell (H n).cap z.1.2.2 ∧
    1 / (2 * ((m : ℝ) + 1)) ≤ dist ((H n).place z.2.1) ((H n).place z.2.2)
  obtain ⟨z, hz⟩ := P491.pick_dep (Q := Q) hα (hbad.mono fun n hn => by
    unfold P1172.HeldIn at hn
    push Not at hn
    obtain ⟨B, hB, d, d', hd, hd', _, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, h⟩ := hn
    obtain ⟨i, i', h1, h2, h3⟩ := family_steps hL hB hd hd'
    exact ⟨(((i, i'), (d, d')), (u, u')), h1, h2, h3, hu, hu', h⟩)
  obtain ⟨σ, -, hσ⟩ := P491.exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := U) fun n => (z n).1.1.1
  obtain ⟨σ', -, hσ'⟩ := P491.exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := U) fun n => (z n).1.1.2
  have hη := P1172.rad_pos m
  obtain ⟨h1, h2, h3⟩ : |(σ : ℝ) - σ'| ≤ s ∧
      ((∀ᶠ n in U, ∀ a, (L.word n)[(z n).1.1.1]? = some a → (stepSize a : ℝ) ≤ s * L.size n) ∨ (T.path ω).1.toReal - σ ≤ s) ∧
      ((∀ᶠ n in U, ∀ a, (L.word n)[(z n).1.1.2]? = some a → (stepSize a : ℝ) ≤ s * L.size n) ∨ (T.path ω).1.toReal - σ' ≤ s) := by
    rcases Ultrafilter.eventually_or.1 (hz.mono fun n hn => hn.1) with h | h
    · exact ⟨times_near hL hσ hσ' (h.mono fun n hn => hn.1), .inl (h.mono fun n hn a => hn.2 _ a (.inl rfl)),
        .inl (h.mono fun n hn a => hn.2 _ a (.inr rfl))⟩
    · obtain ⟨a1, a2⟩ := time_late hL hσ hs (h.mono fun n hn => hn.1)
      obtain ⟨b1, b2⟩ := time_late hL hσ' hs (h.mono fun n hn => hn.2)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, .inr (by linarith), .inr (by linarith)⟩
  have h4 := site_near hL hG hU hη.le hN hσ (hz.mono fun n hn => hn.2.1) h2 (hz.mono fun n hn => hn.2.2.2.1) hη
  have h5 := site_near hL hG hU hη.le hN hσ' (hz.mono fun n hn => hn.2.2.1) h3 (hz.mono fun n hn => hn.2.2.2.2.1) hη
  have h6 := hN.2.1 σ σ' h1
  obtain ⟨n, h7, h8, h9, h10⟩ := (hz.and (h4.and (h5.and (hU (hH _ hη))))).exists
  obtain ⟨-, -, -, k1, k2, k3⟩ := h7
  have side : ∀ {d : DiskDart (L.x n).1.2} {u}, u ∈ dartCell (H n).cap d → u ∈ capSide (H n).cap := fun hu =>
    cells_side (H n).exact (wholePiece _) (mem_iUnion.2 ⟨_, hu⟩)
  have e1 := h10 _ (side k1)
  have e2 := h10 _ (side k2)
  have e3 := P482.dist_coe_le (G n (z n).2.1) (G n (z n).2.2)
  have e4 := dist_triangle4 (G n (z n).2.1) (tr T ω σ) (tr T ω σ') (G n (z n).2.2)
  have e5 := dist_triangle4 ((H n).place (z n).2.1) (OnePoint.some (G n (z n).2.1)) (OnePoint.some (G n (z n).2.2)) ((H n).place (z n).2.2)
  rw [dist_comm (tr T ω σ')] at e4
  rw [dist_comm (OnePoint.some (G n (z n).2.2))] at e5
  have e6 : 1 / (2 * ((m : ℝ) + 1)) = 32 * P1172.rad m := by unfold P1172.rad; field_simp; norm_num
  change dist (tr T ω σ) (tr T ω σ') ≤ _ at h6
  rw [e6] at k3
  linarith
#print axioms Gap2_of
end CriticalFK.P1419
