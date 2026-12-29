import CriticalFK.P1302Sizes
import CriticalFK.P1738Limit
import CriticalFK.P1457
import CriticalFK.P1689Grow

/-! P1593: sizes which converge to positive limits stay in a tube; the perimeters at the cuts of a caller, and
the disks and rings of the designated jumps, are such sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1593
open I01 S08 P1153 P1374 P1644 P965

/-! ## Families of numbers which are near one positive number -/

/-- The number lies in the tube `K` in the unit `P`. -/
def Ok (K P x : ℝ) : Prop := P / K ≤ x ∧ x ≤ K * P

theorem Ok.mono {K K' P x : ℝ} (hP : 0 < P) (hK : 1 ≤ K) (h : K ≤ K') (hx : Ok K P x) : Ok K' P x :=
  ⟨(div_le_div_of_nonneg_left hP.le (by linarith) h).trans hx.1, hx.2.trans (by gcongr)⟩

/-- All members of the family lie in one tube at all large sizes. -/
def Held (P : ℕ → ℝ) (A : ℕ → ℝ → Prop) : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop, ∀ x, A j x → Ok K (P j) x

variable {P : ℕ → ℝ}

theorem held_near (hP : Tendsto P atTop atTop) {A : ℕ → ℝ → Prop} {y : ℝ} (hy : 0 < y)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ x, A j x → |x / P j - y| ≤ η) : Held P A := by
  have hK : 0 < max 1 (max (2 / y) (2 * y)) := lt_max_of_lt_left one_pos
  refine ⟨max 1 (max (2 / y) (2 * y)), le_max_left _ _, ?_⟩
  filter_upwards [h (y / 2) (by positivity), hP.eventually_gt_atTop 0] with j h1 hj x hx
  have h2 := abs_le.1 (h1 x hx)
  have e : x = x / P j * P j := by field_simp
  have k1 : 2 / y ≤ max 1 (max (2 / y) (2 * y)) := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : 2 * y ≤ max 1 (max (2 / y) (2 * y)) := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · have h3 : P j / max 1 (max (2 / y) (2 * y)) ≤ P j / (2 / y) := div_le_div_of_nonneg_left hj.le (by positivity) k1
    refine h3.trans ?_
    rw [e, div_div_eq_mul_div, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hj.le
  · rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hj.le

/-- A sequence, up to 2. -/
theorem held_lim (hP : Tendsto P atTop atTop) {A : ℕ → ℝ → Prop} {f : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (hf : Tendsto (fun j => f j / P j) atTop (𝓝 y)) (h : ∀ᶠ j in atTop, ∀ x, A j x → f j ≤ x ∧ x ≤ f j + 2) : Held P A := by
  refine held_near hP hy fun η hη => ?_
  have h2 : Tendsto (fun j => 2 / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  filter_upwards [h, hf.eventually (Metric.closedBall_mem_nhds y (half_pos hη)), h2.eventually_lt_const (half_pos hη),
    hP.eventually_gt_atTop 0] with j h1 h3 h4 hj x hx
  obtain ⟨a, b⟩ := h1 x hx
  have h5 := abs_le.1 (show |f j / P j - y| ≤ η / 2 from h3)
  have h6 : f j / P j ≤ x / P j := div_le_div_of_nonneg_right a hj.le
  have h7 : x / P j ≤ f j / P j + 2 / P j := by rw [← add_div]; exact div_le_div_of_nonneg_right b hj.le
  rw [abs_le]; constructor <;> linarith

theorem Held.sub {A B : ℕ → ℝ → Prop} (h : Held P B) (hs : ∀ᶠ j in atTop, ∀ x, A j x → B j x) : Held P A := by
  obtain ⟨K, h1, h2⟩ := h
  exact ⟨K, h1, by filter_upwards [h2, hs] with j a b x hx using a x (b x hx)⟩

theorem held_all (hP : Tendsto P atTop atTop) {ι : Type*} {l : Set ι} (hl : l.Finite) {A : ι → ℕ → ℝ → Prop} (h : ∀ i ∈ l, Held P (A i)) :
    Held P fun j x => ∃ i ∈ l, A i j x := by
  induction l, hl using Set.Finite.induction_on with
  | empty => exact ⟨1, le_rfl, .of_forall fun j x hx => by simp at hx⟩
  | @insert a s ha hs ih =>
    obtain ⟨K, k1, k2⟩ := h a (mem_insert _ _)
    obtain ⟨K', k1', k2'⟩ := ih fun i hi => h i (mem_insert_of_mem _ hi)
    refine ⟨max K K', le_max_of_le_left k1, ?_⟩
    filter_upwards [k2, k2', hP.eventually_gt_atTop 0] with j h1 h2 hj x hx
    obtain ⟨i, hi, hx⟩ := hx
    rcases mem_insert_iff.1 hi with rfl | hi
    · exact (h1 x hx).mono hj k1 (le_max_left _ _)
    · exact (h2 x ⟨i, hi, hx⟩).mono hj k1' (le_max_right _ _)

theorem Held.or (hP : Tendsto P atTop atTop) {A B : ℕ → ℝ → Prop} (h : Held P A) (h' : Held P B) : Held P fun j x => A j x ∨ B j x := by
  refine (held_all hP (Set.finite_univ (α := Bool)) (A := fun b => if b then A else B) fun i _ => by cases i <;> simpa).sub
    (.of_forall fun j x hx => ?_)
  rcases hx with hx | hx
  · exact ⟨true, trivial, by simpa⟩
  · exact ⟨false, trivial, by simpa⟩

/-! ## Perimeters at the cuts -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- What is used of one sample with its marks, for one list of requests. -/
structure Site (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop where
  set : Set3 p ω m
  good : P1311.Good p ω
  legal : P1311.Legal p ω m h

theorem mn_self (a : S12.Address) (f : ℕ → ℕ) (s : Fin 2) (j : ℕ) : mn p ω a f f s j = len p ω a j (f j) s := by
  have : {k | ∃ i, f j ≤ i ∧ i ≤ f j ∧ k = len p ω a j i s} = {len p ω a j (f j) s} := by
    ext k
    constructor
    · rintro ⟨i, h1, h2, h3⟩
      rw [h3, le_antisymm h2 h1]; rfl
    · rintro rfl
      exact ⟨f j, le_rfl, le_rfl, rfl⟩
  rw [mn, this, csInf_singleton]

/-- **Perimeters of a caller at one of its cuts.** -/
theorem cut_held (S : Site p ω m h) {n : S12.Address} (hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c)
    {t : MosaicTime} (ht : IsCut h n t) :
    Held p.scale fun j x => ∃ z, mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) = some z ∧
      x = z.disk.filling.1 := by
  have g := S.set.ready.base
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g n hc
  obtain ⟨f, s, C, e⟩ := cut_all S.set hv hf hc S.legal ht
  have W : Win p ω a v f f s s := ⟨C, C, .of_forall fun _ => le_rfl⟩
  obtain ⟨w₀, p₀, h₀⟩ := mn_limit g hv (S.set.fine a v hv) W 0
  obtain ⟨w₁, p₁, h₁⟩ := mn_limit g hv (S.set.fine a v hv) W 1
  simp only [mn_self] at h₀ h₁
  refine held_lim g.scale (add_pos p₀ p₁) ((h₀.add h₁).congr fun j => (add_div _ _ _).symm) ?_
  filter_upwards [e, hf] with j he hj x ⟨z, hz, hx⟩
  have h2 := P1457.state_perimeter hz
  rw [P1311.state_sides hj hz, he.1] at h2
  rw [hx]
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

/-- Perimeters of callers. -/
theorem caller_held (S : Site p ω m h) {n : S12.Address} (hc : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c) :
    Held p.scale fun j x => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ x = c.disk.filling.1 := by
  refine (cut_held S (P1513.persist S.set.ready.base n hc) (.start (h := h))).sub (.of_forall fun j x ⟨c, h1, h2⟩ => ?_)
  exact ⟨_, by simp [mosaicState, h1, requestStep]; rfl, h2⟩

/-! ## The designated jumps -/

/-- All readings of a valid jump request. -/
theorem jump_read {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : ℕ} {r b ε f} (hr : q[n]? = some r) (ha : P1311.asks r = some (b, ε, f))
    (hv : (readMosaicPiece x P q m n r).Valid P q m) : ∃ i e, mosaicJump x b P ε f (m.2[n]?.getD 0) = some (i, e) ∧
      designatedStep x P q m b n = some i ∧ (mosaicTrace x b)[i]? = some e ∧ ε * P < stepSize e.step ∧ isFace e.step = f ∧
      (readMosaicPiece x P q m n r).first = i ∧ (readMosaicPiece x P q m n r).last = i + 1 ∧ (readMosaicPiece x P q m n r).events = [e] ∧
      (readMosaicPiece x P q m n r).before = mosaicState x b i := by
  obtain ⟨⟨i, e⟩, he⟩ := Option.isSome_iff_exists.mp (P1311.jump_piece ha hv)
  obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  cases Option.some.inj h4
  have h5 := (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  rw [h3] at h5
  refine ⟨i, e, he, ?_, h3, ?_, ?_, ?_⟩
  · cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
      obtain ⟨rfl, rfl, rfl⟩ := ha <;> simpa [designatedStep, hr] using h1
  · cases hs : e.step <;> simp [hs, stepSize] at h5 ⊢
    · exact h5.2
    · exact h5.2
  · cases hs : e.step <;> simp [hs, isFace] at h5 ⊢
    · exact h5.1
    · exact h5.1
  · cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
      obtain ⟨rfl, rfl, rfl⟩ := ha <;> simp [readMosaicPiece, MosaicRequest.address, he]

/-- Perimeter of the child of a step. -/
theorem child_size {x : PalmSample} {n : S12.Address} {l : ℕ} {e} (h : (mosaicTrace x n)[l]? = some e) :
    match e.step with
      | .bridge _ j => j = e.child.filling.1
      | .face _ runs => runs.sum = e.child.filling.1 := by
  have hc : ∃ c, mosaicCaller x n = some c := by
    by_contra h0
    have h5 : mosaicCaller x n = none := by
      by_contra h6; exact h0 (Option.ne_none_iff_exists'.mp h6)
    simp [mosaicTrace, h5] at h
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, -, ⟨-, -, -, -, hw⟩, -⟩ := P872.step_data hc h
  cases hs : e.step <;> cases hi : e.instruction <;> rw [hs, hi] at hw <;> simp only at hw ⊢
  · exact hw.2.2.1
  · exact hw.2.2.1.2.1

/-- **Child and ring of a designated jump.** -/
theorem jump_held (S : Site p ω m h) {n : ℕ} {r b ε f} (hr : (mosaicRequests h)[n]? = some r) (ha : P1311.asks r = some (b, ε, f)) :
    Held p.scale fun j x => ∃ i e, mosaicJump (p.finite j ω) b (p.scale j) ε f (m.2[n]?.getD 0) = some (i, e) ∧
      (x = e.child.filling.1 ∨ ∃ side runs, e.step = .face side runs ∧ x = (runs.length : ℕ)) := by
  have g := S.good
  have hε : (0:ℝ) < ε := by exact_mod_cast S.legal.positive.asks (List.mem_of_getElem? hr) ha
  obtain ⟨a, y, hy⟩ := P1311.jump_event g S.legal hr ha
  have hread := (S.legal.at hr).mono fun j hj => jump_read hr ha hj
  have hy0 : 0 < y := by
    refine hε.trans_le ?_
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨j, ⟨i, e, h1, -, -, h2⟩, ⟨i', e', h3, -, -, h4⟩, hj⟩ := (hy η hη |>.and (hread.and (g.scale.eventually_gt_atTop 0))).exists
    cases h1.symm.trans h3
    have h5 := (lt_div_iff₀ hj).2 h4.1
    linarith [(abs_le.1 h2).2]
  refine held_near g.scale hy0 fun η hη => ?_
  filter_upwards [hy (η / 2) (half_pos hη), hread, g.ring a (η / 2) (half_pos hη), g.scale.eventually_gt_atTop 0]
    with j ⟨i, e, h1, h2, _, h3⟩ ⟨i', e', h4, _, h5, _⟩ h6 hj x ⟨i'', e'', h7, hx⟩
  cases h1.symm.trans h4
  cases h1.symm.trans h7
  have hc := child_size h5
  have key : |x - stepSize e.step| ≤ η / 2 * p.scale j := by
    cases hs : e.step with
    | bridge s k =>
      rw [hs] at hc hx
      rcases hx with rfl | ⟨_, _, hx, _⟩
      · simp only at hc
        simp only [stepSize, ← hc, sub_self, abs_zero]; positivity
      · cases hx
    | face s runs =>
      rw [hs] at hc hx
      have h8 := (h6 e h2 s runs hs).le
      have h9 : |(runs.length : ℝ) - runs.sum| = max (runs.length : ℝ) runs.sum - min (runs.length : ℝ) runs.sum := (max_sub_min_eq_abs' _ _).symm
      rw [h9] at h8
      have hx' : x = (runs.length : ℝ) ∨ x = (runs.sum : ℝ) := by
        rcases hx with rfl | ⟨_, _, hx, rfl⟩
        · simp only at hc; right; rw [hc]
        · cases hx; exact .inl rfl
      simp only [stepSize, Nat.cast_max]
      have h10 : min (runs.length : ℝ) runs.sum ≤ x ∧ x ≤ max (runs.length : ℝ) runs.sum := by
        rcases hx' with rfl | rfl
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
      rw [abs_le]; constructor <;> linarith [h10.1, h10.2]
  have key' : |x / p.scale j - (stepSize e.step : ℝ) / p.scale j| ≤ η / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hj, div_le_iff₀ hj]; exact key
  have := abs_sub_le (x / p.scale j) ((stepSize e.step : ℝ) / p.scale j) y
  linarith

end CriticalFK.P1593
