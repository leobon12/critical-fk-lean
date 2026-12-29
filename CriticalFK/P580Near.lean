import CriticalFK.P574Main

/-! P580: what a tangent record says about the finite paths whose records are close to it: small
oscillation, bounds, dips, positive halves (pp. 182--183, 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P580
open S20

theorem near_path (x : S08.VectorPath) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᶠ y in 𝓝 x, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ ε) ∧
      ∀ t ≤ T, dist (y (l t)) (x t) ≤ ε :=
  GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.1 (tendsto_id (α := S08.VectorPath)) ε hε T

/-- Increment of the path `X` from the base `t`, `m` steps outward on the half `b`. -/
def incr (X : IntegerPath) (t : ℤ) (b : S21.Bit) (m : ℕ) : ℤ :=
  X (t + directionSign b.forward * m) b.coordinate - X t b.coordinate

variable {X : IntegerPath} {t : ℤ} {r P : ℝ} {w y : TangentRecord}

theorem inner_pos (j : ℕ) : 0 < windowInner j := by unfold windowInner; positivity
theorem inner_le_one (j : ℕ) : windowInner j ≤ 1 := by
  unfold windowInner
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
theorem outer_ge_one (j : ℕ) : 1 ≤ windowOuter j := by
  unfold windowOuter; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
theorem inner_anti {i j : ℕ} (h : i ≤ j) : windowInner j ≤ windowInner i := by
  unfold windowInner
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
theorem outer_mono {i j : ℕ} (h : i ≤ j) : windowOuter i ≤ windowOuter j := by
  unfold windowOuter; exact_mod_cast Nat.succ_le_succ h

/-- The step of the window which contains the time `u`. -/
def stepAt (r : ℝ) (u : ℝ≥0) : ℕ := ⌊u / Real.toNNReal (1/r)⌋₊

theorem stepAt_le (hr : 0 < r) (u : ℝ≥0) : (stepAt r u : ℝ) ≤ u * r := by
  have h : ((stepAt r u : ℝ≥0) : ℝ) ≤ ((u / Real.toNNReal (1/r) : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rwa [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), div_div_eq_mul_div, div_one] at h

theorem stepAt_time (hr : 0 < r) (k : ℕ) : stepAt r (Real.toNNReal (k/r)) = k := by
  have h0 : 0 < Real.toNNReal (1/r) := Real.toNNReal_pos.2 (by positivity)
  have h : Real.toNNReal (k/r) / Real.toNNReal (1/r) = k := by
    rw [div_eq_iff h0.ne']
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      NNReal.coe_natCast]
    ring
  rw [stepAt, h, Nat.floor_natCast]

/-- The finite path in terms of its window. -/
theorem value_finite (hr : 0 < r) (j : ℕ) (b : S21.Bit) (u : ℝ≥0) :
    ((observeTangent X t r P).offsets j b.forward b.coordinate).toReal +
      (observeTangent X t r P).windows j b.forward u b.coordinate =
      (incr X t b (⌊windowInner j * r⌋₊ + stepAt r u) : ℝ) / P := by
  have hi : ((⌊windowInner j * r⌋₊ : ℕ) : ℤ) = ⌊windowInner j * r⌋ :=
    Int.natCast_floor_eq_floor (mul_nonneg (inner_pos j).le hr.le)
  have h0 : 0 < Real.toNNReal (1/r) := Real.toNNReal_pos.2 (by positivity)
  simp only [observeTangent, GMCTilings.stepPath, h0, dite_true]
  change ((((X (t + directionSign b.forward * ⌊windowInner j * r⌋) b.coordinate -
      X t b.coordinate : ℤ) : ℝ) / P : ℝ) : EReal).toReal +
    ((X (t + directionSign b.forward * (⌊windowInner j * r⌋ + (stepAt r u : ℤ))) b.coordinate -
      X (t + directionSign b.forward * ⌊windowInner j * r⌋) b.coordinate : ℤ) : ℝ) / P = _
  rw [EReal.toReal_coe, ← add_div, incr, Nat.cast_add, hi]
  push_cast
  ring

theorem coord_dist (x y : BouRabeeGwynne.Euc 2) (a : Fin 2) : |x a - y a| ≤ dist x y := by
  rw [dist_eq_norm]
  exact (PiLp.norm_apply_le (x - y) a)

/-- A property of all long finite paths whose records are close to `w`. -/
def Near (w : TangentRecord) (Q : IntegerPath → ℤ → ℝ → ℝ → Prop) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ y in 𝓝 w, ∀ X t r P, r₀ ≤ r → 0 < P → observeTangent X t r P = y → Q X t r P

theorem Near.and {w : TangentRecord} {Q Q' : IntegerPath → ℤ → ℝ → ℝ → Prop} (h : Near w Q)
    (h' : Near w Q') : Near w fun X t r P => Q X t r P ∧ Q' X t r P := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨a',-,h'⟩ := h'
  refine ⟨max a a', lt_max_of_lt_left ha, ?_⟩
  filter_upwards [h,h'] with y h h' X t r P hr hP hy
  exact ⟨h X t r P ((le_max_left _ _).trans hr) hP hy, h' X t r P ((le_max_right _ _).trans hr) hP hy⟩

theorem Near.mono {w : TangentRecord} {Q Q' : IntegerPath → ℤ → ℝ → ℝ → Prop} (h : Near w Q)
    (hQ : ∀ X t r P, 0 < r → 0 < P → Q X t r P → Q' X t r P) : Near w Q' := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with y h X t r P hr hP hy
  exact hQ X t r P (ha.trans_le hr) hP (h X t r P hr hP hy)

theorem Near.all {w : TangentRecord} {I : Type*} [Finite I]
    {Q : I → IntegerPath → ℤ → ℝ → ℝ → Prop} (h : ∀ i, Near w (Q i)) :
    Near w fun X t r P => ∀ i, Q i X t r P := by
  choose a ha h using h
  obtain ⟨M,hM⟩ := Finite.exists_le a
  refine ⟨max M 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [eventually_all.2 h] with y h X t r P hr hP hy i
  exact h i X t r P (((hM i).trans (le_max_left _ _)).trans hr) hP hy

theorem continuous_offset (j : ℕ) (b : Bool) (a : Fin 2) :
    Continuous fun y : TangentRecord => y.offsets j b a :=
  (continuous_apply a).comp ((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp (continuous_snd.comp P574.tangent_inducing.continuous))))
theorem continuous_osc (j : ℕ) : Continuous fun y : TangentRecord => y.oscillation j :=
  (continuous_apply j).comp
    (continuous_snd.comp (continuous_snd.comp P574.tangent_inducing.continuous))
theorem continuous_window (j : ℕ) (b : Bool) : Continuous fun y : TangentRecord => y.windows j b :=
  (continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp P574.tangent_inducing.continuous))

theorem near_osc {j : ℕ} {δ : ℝ} (h : w.oscillation j < ENNReal.ofReal δ) :
    Near w fun X t r P => ∀ k : ℤ, |k| ≤ ⌈windowInner j * r⌉ → ∀ a,
      |((X (t+k) a - X t a : ℤ) : ℝ)| < δ * P := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [(continuous_osc j).continuousAt.eventually_lt_const h] with y hy X t r P hr hP hXy k hk a
  subst hXy
  simp only [observeTangent] at hy
  have h1 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hy
  rw [div_lt_iff₀ hP] at h1
  refine lt_of_le_of_lt ?_ h1
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 : (X (t+k) a - X t a).natAbs ≤ (Finset.univ : Finset (Fin 2)).sup
      fun a => (X (t+k) a - X t a).natAbs :=
    Finset.le_sup (f := fun a => (X (t+k) a - X t a).natAbs) (Finset.mem_univ a)
  have h3 := Finset.le_sup (s := Finset.Icc (-⌈windowInner j * r⌉) ⌈windowInner j * r⌉)
    (f := fun k => (Finset.univ : Finset (Fin 2)).sup fun a => (X (t+k) a - X t a).natAbs)
    (Finset.mem_Icc.2 (abs_le.1 hk))
  exact_mod_cast h2.trans h3

/-- The start of a window is inside the central interval. -/
theorem offset_osc (hr : 0 < r) (hP : 0 < P) (j : ℕ) (b : Bool) (a : Fin 2) :
    ((observeTangent X t r P).offsets j b a) ≤ (((observeTangent X t r P).oscillation j : ℝ≥0∞) : EReal) ∧
      -(((observeTangent X t r P).oscillation j : ℝ≥0∞) : EReal) ≤
        ((observeTangent X t r P).offsets j b a) := by
  have h0 : (0:ℤ) ≤ ⌊windowInner j * r⌋ := Int.floor_nonneg.2 (mul_nonneg (inner_pos j).le hr.le)
  have hk : directionSign b * ⌊windowInner j * r⌋ ∈
      Finset.Icc (-⌈windowInner j * r⌉) ⌈windowInner j * r⌉ := by
    have := Int.floor_le_ceil (windowInner j * r)
    cases b <;> simp [directionSign] <;> omega
  have h2 : (X (t+directionSign b * ⌊windowInner j * r⌋) a - X t a).natAbs ≤
      (Finset.univ : Finset (Fin 2)).sup
        fun a => (X (t+directionSign b * ⌊windowInner j * r⌋) a - X t a).natAbs :=
    Finset.le_sup (f := fun a => (X (t+directionSign b * ⌊windowInner j * r⌋) a - X t a).natAbs)
      (Finset.mem_univ a)
  have h3 := h2.trans (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 2)).sup
    fun a => (X (t+k) a - X t a).natAbs) hk)
  simp only [observeTangent]
  set S := (Finset.Icc (-⌈windowInner j * r⌉) ⌈windowInner j * r⌉).sup fun k =>
    (Finset.univ : Finset (Fin 2)).sup fun a => (X (t+k) a - X t a).natAbs
  have h4 : |((X (t+directionSign b * ⌊windowInner j * r⌋) a - X t a : ℤ) : ℝ)| ≤ S := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast h3
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_neg]
  obtain ⟨h5,h6⟩ := abs_le.1 h4
  refine ⟨EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right h6 hP.le),
    EReal.coe_le_coe_iff.2 ?_⟩
  rw [← neg_div]
  exact div_le_div_of_nonneg_right h5 hP.le

/-- With finite oscillation either the offset is finite or no finite path is near. -/
theorem offset_finite {j : ℕ} (h : w.oscillation j < ∞) (b : Bool) (a : Fin 2) :
    (∃ x : ℝ, w.offsets j b a = x) ∨ ∀ Q, Near w Q := by
  obtain ⟨M,hM,hM'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have ho := (continuous_osc j).continuousAt.eventually_lt_const hM
  have key : ∀ y : TangentRecord, y.oscillation j < M →
      (((y.oscillation j : ℝ≥0∞) : EReal)) ≤ ((M : ℝ) : EReal) := fun y hy => by
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hy.le
  induction hx : w.offsets j b a using EReal.rec with
  | coe x => exact Or.inl ⟨x,rfl⟩
  | bot =>
    refine Or.inr fun Q => ⟨1,one_pos,?_⟩
    have h1 : w.offsets j b a < ((-(M:ℝ) : ℝ) : EReal) := by rw [hx]; exact EReal.bot_lt_coe _
    filter_upwards [ho, (continuous_offset j b a).continuousAt.eventually_lt_const h1]
      with y h2 h3 X t r P hr hP hy
    subst hy
    have h4 := (offset_osc (X := X) (t := t) (r := r) (by linarith) hP j b a).2
    exact absurd (h3.trans_le (by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 (key _ h2)))
      (not_lt.2 h4)
  | top =>
    refine Or.inr fun Q => ⟨1,one_pos,?_⟩
    have h1 : ((M:ℝ) : EReal) < w.offsets j b a := by rw [hx]; exact EReal.coe_lt_top _
    filter_upwards [ho, (continuous_offset j b a).continuousAt.eventually_const_lt h1]
      with y h2 h3 X t r P hr hP hy
    subst hy
    have h4 := (offset_osc (X := X) (t := t) (r := r) (by linarith) hP j b a).1
    exact absurd ((key _ h2).trans_lt h3) (not_lt.2 h4)

/-- Limit value on half `b`. -/
def limitValue (w : TangentRecord) (j : ℕ) (b : S21.Bit) (s : ℝ≥0) : ℝ :=
  (w.offsets j b.forward b.coordinate).toReal + w.windows j b.forward s b.coordinate

/-- The two directions of the comparison of one window. -/
theorem near_window {j : ℕ} (h : w.oscillation j < ∞) (b : S21.Bit) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Near w fun X t r P =>
      (∀ k : ℕ, (k:ℝ) ≤ T * r → ∃ s : ℝ≥0, |(s:ℝ) - k/r| ≤ ε ∧
        |(incr X t b (⌊windowInner j * r⌋₊ + k) : ℝ)/P - limitValue w j b s| ≤ ε) ∧
      (∀ s : ℝ≥0, s ≤ T → ∃ k : ℕ, (k:ℝ) ≤ (s+ε) * r ∧
        |(incr X t b (⌊windowInner j * r⌋₊ + k) : ℝ)/P - limitValue w j b s| ≤ ε) := by
  rcases offset_finite h b.forward b.coordinate with ⟨x,hx⟩ | hN
  swap
  · exact hN _
  refine ⟨1,one_pos,?_⟩
  have h1 := (continuous_window j b.forward).continuousAt.eventually
    (near_path (w.windows j b.forward) (half_pos hε) (T + Real.toNNReal ε))
  have h2 : ∀ᶠ y : TangentRecord in 𝓝 w,
      |(y.offsets j b.forward b.coordinate).toReal - x| < ε/2 := by
    have h3 : ContinuousAt (fun y : TangentRecord => (y.offsets j b.forward b.coordinate).toReal) w :=
      ContinuousAt.comp (f := fun y : TangentRecord => y.offsets j b.forward b.coordinate)
        (EReal.tendsto_toReal (by simp [hx]) (by simp [hx]))
        (continuous_offset j b.forward b.coordinate).continuousAt
    have h4 := h3.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    simpa [Real.dist_eq, hx] using h4
  filter_upwards [h1,h2] with y ⟨l,hl,hd⟩ hoff X t r P hr hP hy
  have hr0 : 0 < r := by linarith
  subst hy
  have key : ∀ s ≤ T + Real.toNNReal ε,
      |(incr X t b (⌊windowInner j * r⌋₊ + stepAt r (l s)) : ℝ)/P - limitValue w j b s| ≤ ε := by
    intro s hs
    rw [← value_finite hr0, limitValue, hx, EReal.toReal_coe]
    have h5 := (coord_dist _ _ b.coordinate).trans (hd s hs)
    have h6 := abs_le.1 h5
    have h7 := abs_lt.1 hoff
    rw [abs_le]
    constructor <;> linarith [h6.1,h6.2,h7.1,h7.2]
  constructor
  · intro k hk
    set u := Real.toNNReal (k/r) with hu
    have hu' : (u:ℝ) = k/r := Real.coe_toNNReal _ (by positivity)
    have h8 := hl (l.symm u)
    rw [OrderIso.apply_symm_apply, hu'] at h8
    have h9 := abs_le.1 h8
    have hkT : (k:ℝ)/r ≤ T := (div_le_iff₀ hr0).2 hk
    refine ⟨l.symm u, by rw [abs_sub_comm]; linarith, ?_⟩
    have h10 := key (l.symm u) (by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hε.le]; linarith [h9.1])
    rwa [OrderIso.apply_symm_apply, hu, stepAt_time hr0] at h10
  · intro s hs
    refine ⟨stepAt r (l s), (stepAt_le hr0 _).trans ?_, key s (hs.trans le_self_add)⟩
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hl s)).2]) hr0.le

theorem near_large (w : TangentRecord) (R : ℝ) : Near w fun _ _ r _ => R ≤ r :=
  ⟨max R 1, lt_max_of_lt_right one_pos,
    Eventually.of_forall fun _ _ _ _ _ hr _ _ => (le_max_left _ _).trans hr⟩

theorem coord_norm (x : BouRabeeGwynne.Euc 2) (a : Fin 2) : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a

theorem near_bound {j : ℕ} (h : w.oscillation j < ∞) : ∃ M : ℝ, 0 < M ∧
    Near w fun X t r P => ∀ b : S21.Bit, ∀ m : ℕ, ⌊windowInner j * r⌋₊ ≤ m →
      (m:ℝ) ≤ windowOuter j * r → |(incr X t b m : ℝ)| < M * P := by
  have hb : ∀ b : S21.Bit, ∃ M : ℝ, 0 < M ∧ Near w fun X t r P => ∀ m : ℕ, ⌊windowInner j * r⌋₊ ≤ m →
      (m:ℝ) ≤ windowOuter j * r → |(incr X t b m : ℝ)| < M * P := by
    intro b
    have ho : (0:ℝ) ≤ windowOuter j := zero_le_one.trans (outer_ge_one j)
    obtain ⟨B,hB0,hB⟩ := GMCTilings.CadlagPath.exists_bound (w.windows j b.forward)
      (Real.toNNReal (windowOuter j) + 1)
    set o := (w.offsets j b.forward b.coordinate).toReal with hoo
    refine ⟨|o| + B + 2, by positivity, (near_window h b (Real.toNNReal (windowOuter j)) one_pos).mono ?_⟩
    rintro X t r P hr hP ⟨h1,-⟩ m hm hm'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    push_cast at hm'
    have hk : (k:ℝ) ≤ windowOuter j * r := by
      linarith [(Nat.cast_nonneg ⌊windowInner j * r⌋₊ : (0:ℝ) ≤ _)]
    rw [Real.coe_toNNReal _ ho] at h1
    obtain ⟨s,h2,h3⟩ := h1 k hk
    have h4 : (k:ℝ)/r ≤ windowOuter j := (div_le_iff₀ hr).2 hk
    have h5 : s ≤ Real.toNNReal (windowOuter j) + 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ ho, NNReal.coe_one]
      linarith [(abs_le.1 h2).2]
    have h6 := (coord_norm (w.windows j b.forward s) b.coordinate).trans (hB s h5)
    have h7 : |limitValue w j b s| ≤ |o| + B := (abs_add_le _ _).trans (by gcongr)
    have h8 : |(incr X t b (⌊windowInner j * r⌋₊ + k) : ℝ)/P| ≤ |o| + B + 1 := by
      have := abs_sub_abs_le_abs_sub ((incr X t b (⌊windowInner j * r⌋₊ + k) : ℝ)/P) (limitValue w j b s)
      linarith
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP] at h8
    nlinarith
  choose M hM hN using hb
  obtain ⟨K,hK⟩ := Finite.exists_le M
  refine ⟨K, (hM default).trans_le (hK _), (Near.all hN).mono fun X t r P hr hP h b m h1 h2 => ?_⟩
  exact (h b m h1 h2).trans_le (mul_le_mul_of_nonneg_right (hK b) hP.le)

theorem near_dip (hF : ∀ j, w.oscillation j < ∞) {b : S21.Bit} (h : TangentDip w b) :
    ∃ c : ℝ, 0 < c ∧ ∃ i : ℕ, ∀ j ≥ i, Near w fun X t r P => ∃ m : ℕ,
      ⌊windowInner j * r⌋₊ ≤ m ∧ (m:ℝ) ≤ windowOuter j * r ∧ (incr X t b m : ℝ) < -c * P := by
  obtain ⟨i,q,hq0,hq,hv⟩ := (P574.dip_iff w b).1 h
  change limitValue w i b q < 0 at hv
  set v := -limitValue w i b q with hvd
  have hv0 : 0 < v := by linarith
  have hw : 0 < P574.winLen i - ((q:ℝ≥0):ℝ) := by linarith
  refine ⟨v/4, by positivity, i, fun j hj => ?_⟩
  refine (near_window (hF i) b q (lt_min (half_pos hv0) hw)).mono ?_
  rintro X t r P hr hP ⟨-,h2⟩
  obtain ⟨k,h3,h4⟩ := h2 q le_rfl
  have h5 := (abs_le.1 (h4.trans (min_le_left _ _))).2
  have hi := Nat.floor_le (mul_nonneg (inner_pos i).le hr.le)
  refine ⟨⌊windowInner i * r⌋₊ + k, ?_, ?_, ?_⟩
  · exact (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (inner_anti hj) hr.le)).trans
      (Nat.le_add_right _ _)
  · have h6 : (((q:ℝ≥0):ℝ) + min (v/2) (P574.winLen i - ((q:ℝ≥0):ℝ))) * r ≤ P574.winLen i * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right (v/2) (P574.winLen i - ((q:ℝ≥0):ℝ))]) hr.le
    have h7 : windowOuter i * r ≤ windowOuter j * r := mul_le_mul_of_nonneg_right (outer_mono hj) hr.le
    have h8 : P574.winLen i * r = windowOuter i * r - windowInner i * r := by
      unfold P574.winLen; ring
    push_cast
    linarith
  · have h9 : (incr X t b (⌊windowInner i * r⌋₊ + k) : ℝ)/P ≤ -(v/2) := by linarith
    rw [div_le_iff₀ hP] at h9
    nlinarith

theorem near_positive (hF : ∀ j, w.oscillation j < ∞) {b : S21.Bit} (h : TangentPositive w b) (j : ℕ) :
    Near w fun X t r _ => ∀ m : ℕ, r ≤ m → (m:ℝ) ≤ windowOuter j * r → 0 < incr X t b m := by
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  set κ := windowInner (j+1) with hκ
  have hκ' : κ = 1/((j:ℝ)+2) := by rw [hκ, windowInner]; push_cast; ring
  have hκ0 : 0 < κ := inner_pos _
  have hκ1 : κ ≤ 1/2 := by
    rw [hκ']; exact one_div_le_one_div_of_le two_pos (by linarith)
  have hw : windowOuter j < windowOuter (j+1) - windowInner (j+1) := by
    rw [← hκ]; unfold windowOuter; push_cast; linarith
  obtain ⟨e,he,hv⟩ := h (j+1) (1/8) (windowOuter j) (by norm_num) (by linarith [outer_ge_one j]) hw
  refine ((near_window (hF (j+1)) b (Real.toNNReal (windowOuter j))
    (lt_min (half_pos hκ0) (half_pos he))).and (near_large w (4/κ))).mono ?_
  rintro X t r P hr hP ⟨⟨h1,-⟩,hR⟩ m hm hm'
  rw [Real.coe_toNNReal _ (by linarith [outer_ge_one j])] at h1
  have hi := Nat.floor_le (mul_nonneg hκ0.le hr.le)
  have hi' := Nat.lt_floor_add_one (κ * r)
  have h4 : 4 ≤ κ * r := by rwa [div_le_iff₀ hκ0, mul_comm] at hR
  have hlow : ⌊κ*r⌋₊ ≤ m := by
    have : (⌊κ*r⌋₊ : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlow
  push_cast at hm hm'
  obtain ⟨s,h2,h3⟩ := h1 k (by linarith [(Nat.cast_nonneg ⌊κ*r⌋₊ : (0:ℝ) ≤ _)])
  have h5 := abs_le.1 (h2.trans (min_le_left _ _))
  have h6 : (1:ℝ)/2 ≤ k/r := by rw [le_div_iff₀ hr]; nlinarith
  have h7 : (k:ℝ)/r ≤ windowOuter j - 3/4*κ := by rw [div_le_iff₀ hr]; nlinarith
  have h8 := hv s (by linarith [h5.1]) (by linarith [h5.2]) false
  rw [P574.value_right] at h8
  change e ≤ limitValue w (j+1) b s at h8
  have h9 := (abs_le.1 (h3.trans (min_le_right _ _))).1
  have h10 : 0 < (incr X t b (⌊κ*r⌋₊ + k) : ℝ)/P := by linarith
  have h11 := (div_pos_iff_of_pos_right hP).1 h10
  exact_mod_cast h11

end CriticalFK.P580
