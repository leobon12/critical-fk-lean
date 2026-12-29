import CriticalFK.P2047Point
import CriticalFK.P1311Birth

/-! P2047, a window of steps with its two ends (`Frame`), and fractions of it: around a fraction without a jump, and at both ends of the window, the steps are near one point
(`both_steps`); before and after the step of a jump they are near a point each (`left_steps`, `right_steps`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open S08 I01 P1153 P1374
open P966 (StartAt StopAt)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The steps of a sweep: from f on, before h; the limit times are s₀ and u₀. -/
structure Frame (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f h : ℕ → ℕ) (s₀ u₀ : ℝ≥0) : Prop where
  node : (p.limit ω).tree a = .inr v
  start : StartAt p ω a v f s₀
  stop : StopAt p ω a v h u₀
  lt : s₀ < u₀
  life : (u₀ : ℝ) ≤ (life v).toReal
  le : ∀ᶠ j in atTop, f j < h j

/-- The step at the fraction r. -/
def cell (f h : ℕ → ℕ) (r : ℝ) (j : ℕ) : ℕ := f j + ⌊r * (h j - f j : ℕ)⌋₊
/-- Its time. -/
def timeOf (s₀ u₀ : ℝ≥0) (r : ℝ) : ℝ≥0 := s₀ + r.toNNReal * (u₀ - s₀)

section frame
variable {f h : ℕ → ℕ} {s₀ u₀ : ℝ≥0}

theorem time_coe (hs : s₀ < u₀) {r : ℝ} (hr : 0 ≤ r) : (timeOf s₀ u₀ r : ℝ) = s₀ + r * ((u₀ : ℝ) - s₀) := by
  unfold timeOf
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hr, NNReal.coe_sub hs.le]

theorem Frame.end₁ (H : Frame p ω a v f h s₀ u₀) : End p ω a v f s₀ := by
  rcases H.start with h | ⟨h0, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h0, _, 1, le_rfl, h1, h2.mono fun j hj => (Nat.sub_add_cancel hj).symm⟩
theorem Frame.end₂ (H : Frame p ω a v f h s₀ u₀) : End p ω a v h u₀ := by
  rcases H.stop with h | ⟨h0, h1⟩
  · exact .inl h
  · exact .inr ⟨h0, _, 0, zero_le_one, h1, .of_forall fun j => rfl⟩

theorem Frame.length (H : Frame p ω a v f h s₀ u₀) (g : Base p ω) : Tendsto (fun j => ((h j - f j : ℕ) : ℝ) / T p j) atTop (𝓝 ((u₀ : ℝ) - s₀)) := by
  refine ((H.end₂.tendsto g H.node).sub (H.end₁.tendsto g H.node)).congr' (H.le.mono fun j hj => ?_)
  beta_reduce; rw [Nat.cast_sub hj.le, sub_div]

theorem Frame.at_top (H : Frame p ω a v f h s₀ u₀) (g : Base p ω) : Tendsto (fun j => h j - f j) atTop atTop := by
  have h1 : Tendsto (fun j => ((h j - f j : ℕ) : ℝ)) atTop atTop := by
    have h2 := (H.length g).pos_mul_atTop (sub_pos.2 (NNReal.coe_lt_coe.2 H.lt)) (T_atTop g.scale)
    refine h2.congr' (((T_atTop g.scale).eventually_gt_atTop 0).mono fun j hj => ?_)
    exact div_mul_cancel₀ _ hj.ne'
  exact tendsto_natCast_atTop_iff.1 h1

theorem Frame.cell_lim (H : Frame p ω a v f h s₀ u₀) (g : Base p ω) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun j => (cell f h r j : ℝ) / T p j) atTop (𝓝 (timeOf s₀ u₀ r)) := by
  have h1 := P1311.floor_limit (y := fun j => r * (h j - f j : ℕ)) (T_atTop g.scale) (((H.length g).const_mul r).congr fun j => by rw [mul_div_assoc])
  rw [max_eq_left (mul_nonneg hr (sub_nonneg.2 (NNReal.coe_le_coe.2 H.lt.le)))] at h1
  have h2 := (H.end₁.tendsto g H.node).add h1
  rw [← time_coe H.lt hr] at h2
  refine h2.congr fun j => ?_
  unfold cell; rw [Nat.cast_add, add_div]

theorem time_lt (hs : s₀ < u₀) {r r' : ℝ} (h0 : 0 ≤ r) (h1 : r < r') : timeOf s₀ u₀ r < timeOf s₀ u₀ r' := by
  rw [← NNReal.coe_lt_coe, time_coe hs h0, time_coe hs (h0.trans h1.le)]
  have := NNReal.coe_lt_coe.2 hs
  nlinarith
theorem time_one (hs : s₀ < u₀) : timeOf s₀ u₀ 1 = u₀ := by unfold timeOf; rw [Real.toNNReal_one, one_mul, add_tsub_cancel_of_le hs.le]
theorem time_zero : timeOf s₀ u₀ 0 = s₀ := by simp [timeOf]
theorem time_near (hs : s₀ < u₀) {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → |r - r'| < η → abs ((timeOf s₀ u₀ r : ℝ) - timeOf s₀ u₀ r') < δ := by
  have hD : (0:ℝ) < (u₀ : ℝ) - s₀ := sub_pos.2 (NNReal.coe_lt_coe.2 hs)
  refine ⟨δ / ((u₀ : ℝ) - s₀), by positivity, fun r r' h1 h2 h3 => ?_⟩
  rw [time_coe hs h1, time_coe hs h2, show (s₀ : ℝ) + r * ((u₀ : ℝ) - s₀) - (s₀ + r' * ((u₀ : ℝ) - s₀)) = (r - r') * ((u₀ : ℝ) - s₀) by ring, abs_mul, abs_of_pos hD]
  exact (lt_div_iff₀ hD).1 h3

variable (H : Frame p ω a v f h s₀ u₀) (F : P1587.Fine p ω) (An : Anchored p ω)
include H F An

/-- **Around a fraction without a jump, and at the ends.** -/
theorem both_steps {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hj : 0 < r → r < 1 → G (path v) (timeOf s₀ u₀ r) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u u' : ℚ, (u : ℝ) < r ∧ r < u' ∧ ∃ q, Nearly p ω a (cell f h u) (cell f h (min u' 1 : ℚ)) ε q := by
  have g := F.base
  have hl : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → (timeOf s₀ u₀ x : ℝ) ≤ (P1153.life v).toReal := fun {x} a1 a2 => by
    refine le_trans ?_ H.life
    rcases a2.eq_or_lt with rfl | a2
    · rw [time_one H.lt]
    · have := time_lt H.lt a1 a2
      rw [time_one H.lt] at this; exact_mod_cast this.le
  rcases h0.eq_or_lt with rfl | b0
  · obtain ⟨δ, hδ, K⟩ := half_point F An H.node hε s₀
    obtain ⟨η, hη, hn⟩ := time_near H.lt hδ
    obtain ⟨u', c1, c2⟩ := exists_rat_btwn (show (0:ℝ) < min η 1 by positivity)
    obtain ⟨c3, c4⟩ := lt_min_iff.1 c2
    have c4' : u' < 1 := by exact_mod_cast c4
    refine ⟨-1, u', by simp, c1, ?_⟩
    rw [min_eq_left c4'.le]
    have e1 : ∀ j, cell f h ((-1 : ℚ) : ℝ) j = f j := fun j => by
      unfold cell; rw [Nat.floor_of_nonpos (by push_cast; nlinarith [(Nat.cast_nonneg (h j - f j) : (0:ℝ) ≤ _)]), add_zero]
    have h2 := time_lt H.lt le_rfl c1
    have h3 := hn u' 0 c1.le le_rfl (by rw [sub_zero, abs_of_pos c1]; exact c3)
    rw [time_zero] at h2 h3
    obtain ⟨q, hq⟩ := K s₀ _ h2 (hl c1.le c4.le) (cell f h ((-1 : ℚ) : ℝ)) (cell f h u') ((H.end₁.tendsto g H.node).congr fun j => by rw [e1])
      (H.cell_lim g c1.le) (.inr ⟨rfl, h3, fun h5 => by
        obtain ⟨-, h6, h7⟩ := H.start.resolve_left fun h => h5 h.1
        exact ⟨_, h6, h7.mono fun j hj => by rw [e1]; omega⟩⟩)
    exact ⟨q, hq⟩
  rcases h1.eq_or_lt with rfl | b1
  · obtain ⟨δ, hδ, K⟩ := half_point F An H.node hε u₀
    obtain ⟨η, hη, hn⟩ := time_near H.lt hδ
    obtain ⟨u, c1, c2⟩ := exists_rat_btwn (show max (1 - η) 0 < (1:ℝ) by rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨c3, c4⟩ := max_lt_iff.1 c1
    refine ⟨u, 2, c2, by norm_num, ?_⟩
    have e1 : ∀ᶠ j in atTop, cell f h ((min 2 1 : ℚ) : ℝ) j = h j := H.le.mono fun j hj => by
      unfold cell; rw [min_eq_right (by norm_num)]; push_cast; rw [one_mul, Nat.floor_natCast]; omega
    have h2 := time_lt H.lt c4.le c2
    have h3 := hn u 1 c4.le zero_le_one (by rw [abs_lt]; constructor <;> linarith)
    rw [time_one H.lt] at h2 h3
    obtain ⟨q, hq⟩ := K _ u₀ h2 H.life (cell f h u) h (H.cell_lim g c4.le) (H.end₂.tendsto g H.node) (.inl ⟨rfl, h3, fun h5 => by
        obtain ⟨-, h6⟩ := H.stop.resolve_left fun h => h5 h.1
        exact ⟨_, h6, .of_forall fun j => le_rfl⟩⟩)
    refine ⟨q, ?_⟩
    filter_upwards [hq, e1] with j hj h6
    rw [h6]; exact hj
  · obtain ⟨δ, hδ, K⟩ := full_point F An H.node hε (hj b0 b1)
    obtain ⟨η, hη, hn⟩ := time_near H.lt hδ
    obtain ⟨u, c1, c2⟩ := exists_rat_btwn (show max (r - η) 0 < r by rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨u', d1, d2⟩ := exists_rat_btwn (show r < min (r + η) 1 by rw [lt_min_iff]; constructor <;> linarith)
    obtain ⟨c3, c4⟩ := max_lt_iff.1 c1
    obtain ⟨d3, d4⟩ := lt_min_iff.1 d2
    have d4' : u' < 1 := by exact_mod_cast d4
    refine ⟨u, u', c2, d1, ?_⟩
    rw [min_eq_left d4'.le]
    exact K _ _ (time_lt H.lt c4.le (c2.trans d1)) (time_lt H.lt c4.le c2).le (time_lt H.lt h0 d1).le (hl (h0.trans d1.le) d4.le)
      (hn u r c4.le h0 (by rw [abs_lt]; constructor <;> linarith)) (hn u' r (h0.trans d1.le) h0 (by rw [abs_lt]; constructor <;> linarith)) _ _
      (H.cell_lim g c4.le) (H.cell_lim g (h0.trans d1.le))

/-- **Before the step of a jump.** -/
theorem left_steps {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {I : ℕ → ℕ} (hI : At p ω a v I (timeOf s₀ u₀ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℚ, (u : ℝ) < r ∧ ∃ q, Nearly p ω a (cell f h u) I ε q := by
  have g := F.base
  obtain ⟨δ, hδ, K⟩ := half_point F An H.node hε (timeOf s₀ u₀ r)
  obtain ⟨η, hη, hn⟩ := time_near H.lt hδ
  obtain ⟨u, c1, c2⟩ := exists_rat_btwn (show max (r - η) 0 < r by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨c3, c4⟩ := max_lt_iff.1 c1
  have h2 := time_lt H.lt h0.le h1
  rw [time_one H.lt] at h2
  exact ⟨u, c2, K _ _ (time_lt H.lt c4.le c2) ((NNReal.coe_le_coe.2 h2.le).trans H.life) _ I (H.cell_lim g c4.le) (at_tendsto g H.node hI)
    (.inl ⟨rfl, hn u r c4.le h0.le (by rw [abs_lt]; constructor <;> linarith), fun _ => ⟨I, hI, .of_forall fun j => le_rfl⟩⟩)⟩

/-- **After the step of a jump.** -/
theorem right_steps {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {I : ℕ → ℕ} (hI : At p ω a v I (timeOf s₀ u₀ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℚ, r < u ∧ ∃ q, Nearly p ω a (fun j => I j + 1) (cell f h (min u 1 : ℚ)) ε q := by
  have g := F.base
  obtain ⟨δ, hδ, K⟩ := half_point F An H.node hε (timeOf s₀ u₀ r)
  obtain ⟨η, hη, hn⟩ := time_near H.lt hδ
  obtain ⟨u, d1, d2⟩ := exists_rat_btwn (show r < min (r + η) 1 by rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨d3, d4⟩ := lt_min_iff.1 d2
  have d4' : u < 1 := by exact_mod_cast d4
  have h2 := time_lt H.lt (h0.trans d1).le d4
  rw [time_one H.lt] at h2
  refine ⟨u, d1, ?_⟩
  rw [min_eq_left d4'.le]
  have k2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / T p j) atTop (𝓝 (timeOf s₀ u₀ r)) := by
    have h3 := (at_tendsto g H.node hI).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by rw [Nat.cast_add, Nat.cast_one, add_div]
  exact K _ _ (time_lt H.lt h0.le d1) ((NNReal.coe_le_coe.2 h2.le).trans H.life) (fun j => I j + 1) _ k2 (H.cell_lim g (h0.trans d1).le)
    (.inr ⟨rfl, hn u r (h0.trans d1).le h0.le (by rw [abs_lt]; constructor <;> linarith), fun _ => ⟨I, hI, .of_forall fun j => Nat.lt_succ_self _⟩⟩)
end frame
end CriticalFK.P2047
#print axioms CriticalFK.P2047.both_steps
#print axioms CriticalFK.P2047.right_steps
