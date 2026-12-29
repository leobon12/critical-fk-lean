import CriticalFK.P1153Rank
import CriticalFK.P1153Node
import CriticalFK.P872Outline

/-! P1153: the fixed list of cuts of one node. Cuts are appended one by one: a time window
where the limit path has no large jump, or the next large jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01
open P872 (Cut InteriorSeeds CutsGood)

/-- The clauses of `CutsGood` without the one on the end of the route. -/
def Pre (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (s : ℝ) (u : Seeds)
    (cuts : List Cut) (b e : ℕ → ℕ) : Prop :=
  e 0 = 0 ∧ ∀ n c, cuts[n]? = some c → c.steps x a P κ u n = some (b (n + 1), e (n + 1)) ∧
      e n < b (n + 1) ∧ ((b (n + 1) : ℝ) - e n ≤ s * F05.peelingTime P) ∧
      ∀ i ev, e n ≤ i → i < b (n + 1) → (requestTrace x a)[i]? = some ev →
        (stepSize ev.step : ℝ) ≤ κ * P

theorem Pre.snoc {x a P κ s u cuts b e} (h : Pre x a P κ s u cuts b e) {c : Cut} {b' e' : ℕ}
    (h1 : c.steps x a P κ u cuts.length = some (b', e')) (h2 : e cuts.length < b')
    (h3 : (b' : ℝ) - e cuts.length ≤ s * F05.peelingTime P)
    (h4 : ∀ i ev, e cuts.length ≤ i → i < b' → (requestTrace x a)[i]? = some ev →
      (stepSize ev.step : ℝ) ≤ κ * P) :
    Pre x a P κ s u (cuts ++ [c]) (Function.update b (cuts.length + 1) b')
      (Function.update e (cuts.length + 1) e') := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h.1, fun n d hd => ?_⟩
  rcases Nat.lt_trichotomy n cuts.length with hn | rfl | hn
  · rw [List.getElem?_append_left hn] at hd
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.2 n d hd
  · simp only [List.getElem?_concat_length, Option.some.injEq] at hd
    subst hd
    rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]
    exact ⟨h1, h2, h3, h4⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hd
    cases hd

variable {Ω : Type} [MeasurableSpace Ω]

/-- The cuts are good from some size on and end between the times `α` and `β`; the next large
step comes after the time `ρ`. -/
def At (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (κ : ℚ) (s : ℝ) (cuts : List Cut)
    (α β ρ : ℝ) : Prop :=
  ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, ∃ b e : ℕ → ℕ,
    Pre (p.finite j ω) a (p.scale j) κ s u cuts b e ∧
    α * F05.peelingTime (p.scale j) ≤ e cuts.length ∧
    e cuts.length ≤ β * F05.peelingTime (p.scale j) ∧
    ∀ i ev, e cuts.length ≤ i → (requestTrace (p.finite j ω) a)[i]? = some ev →
      (κ : ℝ) * p.scale j < stepSize ev.step → ρ * F05.peelingTime (p.scale j) < i

/-- What is known of one node with a cutoff `κ`. -/
structure Ctx (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (g : ℝ≥0 → ℝ) (K : ℝ≥0) (κ : ℚ)
    (J : Finset ℝ≥0) (ε₀ : ℝ) : Prop where
  scale : Tendsto p.scale atTop atTop
  ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R
  pos : 0 < ε₀
  sep : ∀ ε ≤ ε₀, Sep g K κ J ε

theorem margin {ι : Type*} (J : Finset ι) (f : ι → ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ J, 0 < f τ → ε < f τ := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert σ J _ ih =>
    obtain ⟨ε, h1, h2⟩ := ih
    by_cases h : 0 < f σ
    · refine ⟨min ε (f σ / 2), lt_min h1 (by positivity), fun τ hτ hf => ?_⟩
      rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (h2 τ hτ hf)
    · refine ⟨ε, h1, fun τ hτ hf => ?_⟩
      rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact absurd hf h
      · exact h2 τ hτ hf

section
variable {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {g : ℝ≥0 → ℝ} {K : ℝ≥0} {κ : ℚ}
  {J : Finset ℝ≥0} {ε₀ s : ℝ} {cuts : List Cut} {α β ρ : ℝ}

theorem Ctx.time_ev (C : Ctx p ω a g K κ J ε₀) (B : ℝ) :
    ∀ᶠ j in atTop, B < F05.peelingTime (p.scale j) :=
  (P873.peelingTime_atTop.comp C.scale).eventually_gt_atTop B

/-- A matching, with the large steps as jumps in `J`. -/
theorem Ctx.match_ev (C : Ctx p ω a g K κ J ε₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, 0 < p.scale j ∧ 0 < F05.peelingTime (p.scale j) ∧
      ∃ R, Matched (p.finite j ω) a (p.scale j) g K (min ε ε₀) R ∧
      Sep g K κ J (min ε ε₀) ∧
      (∀ i τ, R i τ → (τ - ε) * F05.peelingTime (p.scale j) ≤ i ∧
        i ≤ (τ + ε) * F05.peelingTime (p.scale j)) ∧
      (∀ i ev, (requestTrace (p.finite j ω) a)[i]? = some ev →
        (κ : ℝ) * p.scale j < stepSize ev.step → ∃ τ ∈ J, R i τ) := by
  filter_upwards [C.ev _ (lt_min hε C.pos), C.scale.eventually_gt_atTop 0, C.time_ev 0]
    with j ⟨R, M⟩ hP hT
  refine ⟨hP, hT, R, M, C.sep _ (min_le_right _ _), fun i τ h => ?_, fun i ev he hb => ?_⟩
  · have h1 := abs_le.mp ((M.near h).trans (min_le_left _ _))
    rw [← div_le_iff₀ hT, ← le_div_iff₀ hT]
    constructor <;> linarith
  · obtain ⟨τ, h⟩ := M.all i (List.getElem?_eq_some_iff.mp he).1
    exact ⟨τ, (big_iff M (C.sep _ (min_le_right _ _)) hP h he).mp hb, h⟩

/-- Append a time window without large jumps. -/
theorem At.time (C : Ctx p ω a g K κ J ε₀) (H : At p ω a κ s cuts α β ρ) {lo hi : ℚ} {lo' : ℝ}
    (hβ : β < lo) (hlh : lo < hi) (hs : hi - α ≤ s)
    (hJ : ∀ τ ∈ J, ¬ (ρ ≤ τ ∧ (τ : ℝ) ≤ hi)) (hlo : lo' < lo) :
    At p ω a κ s (cuts ++ [.time lo hi]) lo' hi lo' := by
  intro u hu
  obtain ⟨ε₁, h1, h1'⟩ := margin J fun τ => ρ - τ
  obtain ⟨ε₂, h2, h2'⟩ := margin J fun τ => τ - hi
  filter_upwards [H u hu, C.match_ev (lt_min h1 h2), C.time_ev (1 / (lo - lo')),
    C.time_ev (1 / (lo - β))] with j ⟨b, e, hpre, e1, e2, e3⟩ ⟨hP, hT, R, M, S, hnear, hbig⟩ t1 t2
  set T := F05.peelingTime (p.scale j)
  rw [div_lt_iff₀ (by linarith), mul_sub] at t1 t2
  set m := mosaicTime (u, []) (.mark lo hi cuts.length) with hm
  have hlh' : (lo : ℝ) < hi := by exact_mod_cast hlh
  have m1 : (lo : ℝ) < m ∧ m < hi := by
    have := hu cuts.length
    simp only [hm, mosaicTime]
    constructor <;> nlinarith [this.1, this.2]
  have m2 : T * lo < T * m := mul_lt_mul_of_pos_left m1.1 hT
  have m3 : T * m < T * hi := mul_lt_mul_of_pos_left m1.2 hT
  have m4 : (0 : ℝ) ≤ T * m := by
    have : (0:ℝ) ≤ e cuts.length := by positivity
    linarith [mul_comm β T]
  set l := ⌊T * m⌋₊ with hl
  have l1 : (l : ℝ) ≤ T * m := Nat.floor_le m4
  have l2 : T * m < l + 1 := Nat.lt_floor_add_one _
  have hel : e cuts.length < l := by
    have : (e cuts.length : ℝ) < l := by linarith [mul_comm β T]
    exact_mod_cast this
  refine ⟨_, _, hpre.snoc (b' := l) (e' := l) rfl hel ?_ ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hs hT.le
    rw [sub_mul] at this
    linarith [mul_comm (hi : ℝ) T]
  · intro i ev hi1 hi2 he
    by_contra hn
    obtain ⟨τ, hτ, hR⟩ := hbig i ev he (not_le.mp hn)
    have h3 := e3 i ev hi1 he (not_le.mp hn)
    obtain ⟨h4, h5⟩ := hnear i τ hR
    have h6 : (i : ℝ) < hi * T := by
      have : (i : ℝ) < l := by exact_mod_cast hi2
      linarith [mul_comm (hi : ℝ) T]
    have h7 : ρ < τ + min ε₁ ε₂ := lt_of_mul_lt_mul_right (h3.trans_le h5) hT.le
    have h8 : (τ : ℝ) - min ε₁ ε₂ < hi := lt_of_mul_lt_mul_right (h4.trans_lt h6) hT.le
    refine hJ τ hτ ⟨?_, ?_⟩
    · by_contra h9
      have := h1' τ hτ (by linarith)
      linarith [min_le_left ε₁ ε₂]
    · by_contra h9
      have := h2' τ hτ (by linarith)
      linarith [min_le_right ε₁ ε₂]
  · simp only [List.length_append, List.length_singleton, Function.update_self]
    have h3 : lo' * T < l := by linarith [mul_comm lo' T]
    refine ⟨h3.le, by linarith [mul_comm (hi : ℝ) T], fun i ev hi1 _ _ => h3.trans_le ?_⟩
    exact_mod_cast hi1

/-- Append the next large jump. -/
theorem At.jump (C : Ctx p ω a g K κ J ε₀) (H : At p ω a κ s cuts α β ρ) {τ : ℝ≥0} (hτ : τ ∈ J)
    {α' β' ρ' : ℝ} (hβ : β < τ) (hJ : ∀ σ ∈ J, ρ ≤ σ → τ ≤ σ) (hs : β' - α ≤ s)
    (hα' : α' < τ) (hβ' : τ < β') (hJ' : ∀ σ ∈ J, τ < σ → ρ' < σ) :
    At p ω a κ s (cuts ++ [.jump (decide (0 < g τ)) (rk g J τ)]) α' β' ρ' := by
  intro u hu
  obtain ⟨ε₁, h1, h1'⟩ := margin J fun σ => ρ - σ
  obtain ⟨ε₂, h2, h2'⟩ := margin J fun σ => σ - ρ'
  set ε := min (min ε₁ ε₂) (min (τ - β) (min (τ - α') (β' - τ)) / 2) with hε
  have hε0 : 0 < ε := lt_min (lt_min h1 h2)
    (half_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
  have g1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have g2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have g3 : ε ≤ (τ - β) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have g4 : ε ≤ (τ - α') / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
  have g5 : ε ≤ (β' - τ) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
  filter_upwards [H u hu, C.match_ev hε0, C.time_ev (1 / ((β' - τ) / 2))]
    with j ⟨b, e, hpre, e1, e2, e3⟩ ⟨hP, hT, R, M, S, hnear, hbig⟩ t1
  set T := F05.peelingTime (p.scale j)
  rw [div_lt_iff₀ (by linarith)] at t1
  obtain ⟨hK, hκ⟩ := (S.mem τ).mp hτ
  obtain ⟨i, hR⟩ := M.find τ hK (S.small.trans hκ)
  obtain ⟨n1, n2⟩ := hnear i τ hR
  have k1 : e cuts.length < i := by
    have : β * T < (τ - ε) * T := mul_lt_mul_of_pos_right (by linarith) hT
    have : (e cuts.length : ℝ) < i := by linarith
    exact_mod_cast this
  have k2 : ((i + 1 : ℕ) : ℝ) ≤ β' * T := by
    have : (τ + ε) * T ≤ (β' - (β' - τ) / 2) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT.le
    push_cast
    rw [sub_mul] at this
    linarith [mul_comm ((β' - τ) / 2) T]
  have k3 : α' * T ≤ ((i + 1 : ℕ) : ℝ) := by
    have : α' * T ≤ (τ - ε) * T := mul_le_mul_of_nonneg_right (by linarith) hT.le
    push_cast
    linarith
  have hst : (Cut.jump (decide (0 < g τ)) (rk g J τ)).steps (p.finite j ω) a (p.scale j) κ u
      cuts.length = some (i, i + 1) := by
    simp only [Cut.steps, jump_rank M S hP hR hτ, Option.map_some]
  refine ⟨_, _, hpre.snoc hst k1 ?_ ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hs hT.le
    rw [sub_mul] at this
    push_cast at k2
    linarith
  · intro i' ev hi1 hi2 he
    by_contra hn
    obtain ⟨σ, hσ, hR'⟩ := hbig i' ev he (not_le.mp hn)
    have h3 := e3 i' ev hi1 he (not_le.mp hn)
    have h4 := (M.mono hR' hR).mp hi2
    have h7 : ρ < σ + ε := lt_of_mul_lt_mul_right (h3.trans_le (hnear i' σ hR').2) hT.le
    refine absurd h4 (not_lt.mpr (hJ σ hσ ?_))
    by_contra h9
    have := h1' σ hσ (by linarith)
    linarith
  · simp only [List.length_append, List.length_singleton, Function.update_self]
    refine ⟨k3, k2, fun i' ev hi1 he hb => ?_⟩
    obtain ⟨σ, hσ, hR'⟩ := hbig i' ev he hb
    have h4 := (M.mono hR hR').mp (by omega)
    have h5 := h2' σ hσ (by linarith [hJ' σ hσ h4])
    exact (mul_lt_mul_of_pos_right (by linarith) hT).trans_le (hnear i' σ hR').1

end

end CriticalFK.P1153
