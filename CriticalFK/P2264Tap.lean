import CriticalFK.P2181Rule

/-! P2264, lists and limits. `Tap P R`: near the slot 0 of a consumer (numbers c with 0 ≤ c ≤ δ P) either no slot is common, or all are, with numbers D + τ c in the source.
`Dry P R`: no slot with 1 ≤ c ≤ δ P is common. From `Tap` on one list and `Dry` on the other one follows the rule `P2181.Tip` for both (`tip_self`, `tip_other`). Arcs whose ends are far from X give `Tap` at X (`tap_arcs`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2264
open I01 P965 P1645 P1647 P2181

variable {P : ℕ → ℝ} {F G G' : ℕ → List (ℕ × ℕ)} {R R' : ℕ → ℤ → ℤ → Prop}

def Tap (P : ℕ → ℝ) (R : ℕ → ℤ → ℤ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ((∀ᶠ j in atTop, ∀ c d : ℤ, 0 ≤ c → (c : ℝ) ≤ δ * P j → ¬ R j c d) ∨
    ∃ (τ : ℤ) (D : ℕ → ℤ) (φ : ℝ), (τ = 1 ∨ τ = -1) ∧ Tendsto (fun j => (D j : ℝ) / P j) atTop (𝓝 φ) ∧
      ∀ᶠ j in atTop, ∀ c d : ℤ, 0 ≤ c → (c : ℝ) ≤ δ * P j → (R j c d ↔ d = D j + τ * c))

def Dry (P : ℕ → ℝ) (R : ℕ → ℤ → ℤ → Prop) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ c d : ℤ, 1 ≤ c → (c : ℝ) ≤ δ * P j → ¬ R j c d

/-- Two relations are the same near the slot 0. -/
def Alike (P : ℕ → ℝ) (R R' : ℕ → ℤ → ℤ → Prop) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ c d : ℤ, 0 ≤ c → (c : ℝ) ≤ δ * P j → (R j c d ↔ R' j c d)

/-- Common slots of two lists: the number c in the consumer G, the number d in the source F. -/
def Sl (F G : ℕ → List (ℕ × ℕ)) (j : ℕ) (c d : ℤ) : Prop := ∃ a b : ℕ, (a : ℤ) = d ∧ (b : ℤ) = c ∧ Hit (F j) (G j) a b

theorem small {δ ε : ℝ} (hP : Tendsto P atTop atTop) (h : δ ≤ ε) : ∀ᶠ j in atTop, ∀ c : ℤ, (c : ℝ) ≤ δ * P j → (c : ℝ) ≤ ε * P j := by
  filter_upwards [hP.eventually_ge_atTop 0] with j hj c hc using hc.trans (mul_le_mul_of_nonneg_right h hj)

theorem Tap.congr (hP : Tendsto P atTop atTop) (h : Tap P R) (e : Alike P R R') : Tap P R' := by
  obtain ⟨δ, h0, h⟩ := h
  obtain ⟨ε, h1, e⟩ := e
  refine ⟨min δ ε, lt_min h0 h1, h.imp (fun h => ?_) ?_⟩
  · filter_upwards [h, e, small hP (min_le_left δ ε), small hP (min_le_right δ ε)] with j a b s t c d h2 h3 h4
    exact a c d h2 (s c h3) ((b c d h2 (t c h3)).2 h4)
  · rintro ⟨τ, D, φ, h2, h3, h⟩
    refine ⟨τ, D, φ, h2, h3, ?_⟩
    filter_upwards [h, e, small hP (min_le_left δ ε), small hP (min_le_right δ ε)] with j a b s t c d h2 h3
    rw [← b c d h2 (t c h3), a c d h2 (s c h3)]

theorem Dry.congr (hP : Tendsto P atTop atTop) (h : Dry P R) (e : Alike P R R') : Dry P R' := by
  obtain ⟨δ, h0, h⟩ := h
  obtain ⟨ε, h1, e⟩ := e
  refine ⟨min δ ε, lt_min h0 h1, ?_⟩
  filter_upwards [h, e, small hP (min_le_left δ ε), small hP (min_le_right δ ε)] with j a b s t c d h2 h3 h4
  exact a c d h2 (s c h3) ((b c d (by omega) (t c h3)).2 h4)

/-! ### What a long run shows -/

/-- A place of a long run gives common slots. -/
theorem com_hit (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) :
    ∃ d c : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) ∧ Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 (o + sg σ * φ)) := by
  obtain ⟨L, h1, α, β, h2, h3, h4, h5, v, h6, h7⟩ := h
  have hφ : 0 < φ := h2.trans_lt h3
  have hd : Tendsto (fun j => (⌊φ * P j⌋₊ : ℝ) / P j) atTop (𝓝 φ) := (tendsto_nat_floor_mul_div_atTop hφ.le).comp hP
  have key : ∀ᶠ j in atTop, ∃ c : ℕ, Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊ := by
    filter_upwards [h7, hF.2, hd.eventually_const_lt h3, hd.eventually_lt_const h4, (hd.eventually_lt h1 (h4.trans h5)), hP.eventually_gt_atTop 0, hd.eventually_const_lt hφ] with j a1 a2 a3 a4 a5 a6 a7
    rw [lt_div_iff₀ a6] at a3 a7
    rw [div_lt_iff₀ a6] at a4
    rw [div_lt_div_iff_of_pos_right a6] at a5
    have b1 : 1 ≤ ⌊φ * P j⌋₊ := by rw [zero_mul] at a7; exact_mod_cast a7
    obtain ⟨w, hw⟩ := a2.1 _ b1 (by exact_mod_cast a5)
    obtain ⟨⟨w', c⟩, c1, c2, c3⟩ := a1 _ hw a3.le a4.le
    obtain rfl : w' = w := c2
    exact ⟨c, ⟨w', hw, c1⟩, by unfold sg; dsimp only at c3; linarith⟩
  have key' : ∀ j, ∃ c : ℕ, (∃ c : ℕ, Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊) → Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊ := fun j => by
    by_cases h : ∃ c : ℕ, Hit (F j) (G j) ⌊φ * P j⌋₊ c ∧ (c : ℤ) = v j + sg σ * ⌊φ * P j⌋₊
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using key'
  have hc' := key.mono fun j hj => hc j hj
  refine ⟨_, c, hc'.mono fun j h => h.1, hd, (h6.add (hd.const_mul (sg σ : ℝ))).congr' (hc'.mono fun j h => ?_)⟩
  have : (c j : ℝ) = v j + sg σ * (⌊φ * P j⌋₊ : ℝ) := by exact_mod_cast h.2
  dsimp only; rw [this]; ring

/-- The numbers of a long run in the consumer are of the order of the scale. -/
theorem com_pos (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) : 0 < o + sg σ * φ := by
  have ge : ∀ {ψ}, Com P F G σ o ψ → 0 ≤ o + sg σ * ψ := fun h => by
    obtain ⟨d, c, -, -, h3⟩ := com_hit hP hF h
    exact ge_of_tendsto h3 ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  obtain ⟨L, h1, α, β, h2, h3, h4, h5, h6⟩ := h
  have a := ge (ψ := (φ + β) / 2) ⟨L, h1, α, β, h2, by linarith, by linarith, h5, h6⟩
  have b := ge (ψ := (φ + α) / 2) ⟨L, h1, α, β, h2, by linarith, by linarith, h5, h6⟩
  rcases sg_cases σ with e | e <;> rw [e] at a b ⊢ <;> push_cast at a b ⊢ <;> linarith

/-- Common slots near the place (φ,0). -/
theorem vis_near (hP : Tendsto P atTop atTop) (hF : Full P F) {φ : ℝ} (h : Vis P F G φ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d c : ℕ → ℕ) (ψ v : ℝ), (∀ᶠ j in atTop, Hit (F j) (G j) (d j) (c j)) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 ψ) ∧ Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v) ∧
      |ψ - φ| < ε ∧ 0 < v ∧ v < ε := by
  obtain ⟨σ, o, ψ, h1, h2, h3⟩ := h ε hε
  obtain ⟨d, c, h4, h5, h6⟩ := com_hit hP hF h1
  rw [sub_zero] at h3
  exact ⟨d, c, ψ, _, h4, h5, h6, h2, com_pos hP hF h1, (abs_lt.1 h3).2⟩

theorem range (hP : Tendsto P atTop atTop) {c : ℕ → ℕ} {v δ : ℝ} (h : Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v)) (h0 : 0 < v) (h1 : v < δ) :
    ∀ᶠ j in atTop, (1 : ℤ) ≤ c j ∧ (((c j : ℕ) : ℤ) : ℝ) ≤ δ * P j := by
  filter_upwards [h.eventually_const_lt h0, h.eventually_lt_const h1, hP.eventually_gt_atTop 0] with j a b c'
  rw [lt_div_iff₀ c', zero_mul] at a
  rw [div_lt_iff₀ c'] at b
  exact ⟨by exact_mod_cast a, by push_cast; exact b.le⟩

/-- A dry list shows nothing at its slot 0. -/
theorem Dry.vis (hP : Tendsto P atTop atTop) (hF : Full P F) (h : Dry P (Sl F G)) {φ : ℝ} : ¬ Vis P F G φ 0 := fun hv => by
  obtain ⟨δ, h0, h⟩ := h
  obtain ⟨d, c, ψ, v, h1, -, h3, -, h5, h6⟩ := vis_near hP hF hv h0
  obtain ⟨j, a, b, e⟩ := (h.and (h1.and (range hP h3 h5 h6))).exists
  exact a _ _ e.1 e.2 ⟨_, _, rfl, rfl, b⟩

/-- **What the list shows at its slot 0 is common there.** -/
theorem Tap.hits (hP : Tendsto P atTop atTop) (hF : Full P F) (h : Tap P (Sl F G)) {φ : ℝ} (hv : Vis P F G φ 0) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, Hit (F j) (G j) (d j) 0) ∧ Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) := by
  obtain ⟨δ, h0, h | ⟨τ, D, φ₀, hτ, hD, h⟩⟩ := h
  · obtain ⟨d, c, ψ, v, h1, -, h3, -, h5, h6⟩ := vis_near hP hF hv h0
    obtain ⟨j, a, b, e⟩ := (h.and (h1.and (range hP h3 h5 h6))).exists
    exact (a _ _ (by omega) e.2 ⟨_, _, rfl, rfl, b⟩).elim
  · have e0 : φ₀ = φ := eq_of_forall_dist_le fun ε hε => by
      obtain ⟨d, c, ψ, v, h1, h2, h3, h4, h5, h6⟩ := vis_near hP hF hv (lt_min h0 (half_pos hε))
      have e1 : ψ = φ₀ + τ * v := by
        refine tendsto_nhds_unique h2 ((hD.add (h3.const_mul (τ : ℝ))).congr' ?_)
        filter_upwards [h, h1, range hP h3 h5 (h6.trans_le (min_le_left _ _))] with j a b e
        have := (a _ _ (by omega) e.2).1 ⟨_, _, rfl, rfl, b⟩
        have : (d j : ℝ) = D j + τ * (c j : ℝ) := by exact_mod_cast this
        rw [this]; ring
      have h7 := h4.trans_le (min_le_right _ _)
      have h8 := h6.trans_le (min_le_right _ _)
      rw [abs_lt] at h7
      rw [Real.dist_eq, abs_le]
      rcases hτ with rfl | rfl <;> push_cast at e1 <;> constructor <;> linarith
    subst e0
    have key : ∀ᶠ j in atTop, ∃ d : ℕ, (d : ℤ) = D j ∧ Hit (F j) (G j) d 0 := by
      filter_upwards [h, hP.eventually_ge_atTop 0] with j a b
      obtain ⟨d, c, h1, h2, h3⟩ := (a 0 (D j) le_rfl (by push_cast; positivity)).2 (by ring)
      obtain rfl : c = 0 := by exact_mod_cast h2
      exact ⟨d, h1, h3⟩
    refine ⟨fun j => (D j).toNat, key.mono fun j ⟨d, h1, h2⟩ => by dsimp only; rw [← h1]; exact h2, hD.congr' (key.mono fun j ⟨d, h1, _⟩ => ?_)⟩
    dsimp only; rw [← h1]; simp

/-- **A common slot 0 stands at the end of a long run.** -/
theorem Tap.vis (hP : Tendsto P atTop atTop) (hF : Full P F) (hs : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (h : Tap P (Sl F G)) {d : ℕ → ℕ} {φ : ℝ}
    (hd : ∃ᶠ j in atTop, Hit (F j) (G j) (d j) 0) (hl : Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ)) : Vis P F G φ 0 := by
  obtain ⟨δ, h0, h | ⟨τ, D, φ₀, hτ, hD, h⟩⟩ := h
  · obtain ⟨j, a, b, c⟩ := (hd.and_eventually (h.and (hP.eventually_ge_atTop 0))).exists
    exact (b 0 _ le_rfl (by push_cast; positivity) ⟨_, _, rfl, rfl, a⟩).elim
  obtain rfl : φ = φ₀ := tendsto_nhds_unique_of_frequently_eq hl hD ((hd.and_eventually (h.and (hP.eventually_ge_atTop 0))).mono fun j ⟨a, b, c⟩ => by
    have := (b 0 _ le_rfl (by push_cast; positivity)).1 ⟨_, _, rfl, rfl, a⟩
    rw [mul_zero, add_zero] at this
    rw [← this]; push_cast; rfl)
  obtain ⟨⟨L, hL⟩, hF2⟩ := id hF
  -- the ends of the common piece lie in the source
  have ends : ∀ w : ℝ, 0 ≤ w → w ≤ δ → 0 ≤ φ + τ * w ∧ φ + τ * w ≤ L := fun w w0 w1 => by
    have hw : Tendsto (fun j => (⌊w * P j⌋₊ : ℝ) / P j) atTop (𝓝 w) := (tendsto_nat_floor_mul_div_atTop w0).comp hP
    have hh : Tendsto (fun j => ((D j + τ * ⌊w * P j⌋₊ : ℤ) : ℝ) / P j) atTop (𝓝 (φ + τ * w)) := (hD.add (hw.const_mul (τ : ℝ))).congr fun j => by push_cast; ring
    have key : ∀ᶠ j in atTop, 0 ≤ D j + τ * ⌊w * P j⌋₊ ∧ D j + τ * ⌊w * P j⌋₊ ≤ (F j).length := by
      filter_upwards [h, hP.eventually_ge_atTop 0, hF2] with j a b e
      obtain ⟨x, y, h1, h2, v, h3, h4⟩ := (a ⌊w * P j⌋₊ _ (by positivity) (by
        push_cast; exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right w1 b))).2 rfl
      rw [← h1]
      exact ⟨by positivity, by exact_mod_cast e.2 _ _ h3⟩
    refine ⟨ge_of_tendsto hh ?_, le_of_tendsto_of_tendsto hh hL ?_⟩
    · filter_upwards [key, hP.eventually_gt_atTop 0] with j a b
      exact div_nonneg (by exact_mod_cast a.1) b.le
    · filter_upwards [key, hP.eventually_gt_atTop 0] with j a b
      exact div_le_div_of_nonneg_right (by exact_mod_cast a.2) b.le
  intro ε hε
  obtain ⟨σ, hσ⟩ : ∃ σ, sg σ = τ := by rcases hτ with rfl | rfl; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  set v := min δ ε / 4 with hv
  have v0 : 0 < v := by have := lt_min h0 hε; positivity
  have v1 : 4 * v ≤ δ := by rw [hv]; linarith [min_le_left δ ε]
  have v2 : 4 * v ≤ ε := by rw [hv]; linarith [min_le_right δ ε]
  have e0 := ends 0 le_rfl h0.le
  have e1 := ends (4 * v) (by positivity) v1
  have hval : -(τ : ℝ) * φ + sg σ * (φ + τ * (2 * v)) = 2 * v := by rw [hσ]; rcases hτ with rfl | rfl <;> push_cast <;> ring
  have com : ∀ α β : ℝ, 0 ≤ α → α < φ + τ * (2 * v) → φ + τ * (2 * v) < β → β < L → (∀ x : ℝ, α ≤ x → x ≤ β → v ≤ τ * (x - φ) ∧ τ * (x - φ) ≤ 3 * v) →
      Com P F G σ (-(τ : ℝ) * φ) (φ + τ * (2 * v)) := fun α β h1 h2 h3 h4 h5 => by
    refine ⟨L, hL, α, β, h1, h2, h3, h4, fun j => -(τ * D j), (hD.const_mul (-(τ : ℝ))).congr fun j => by push_cast; ring, ?_⟩
    have hD1 := (hD.eventually (Metric.ball_mem_nhds φ v0))
    filter_upwards [h, hs, hP.eventually_gt_atTop 0, hD1] with j a b e q w hw w1 w2
    rw [Real.dist_eq, abs_lt] at q
    obtain ⟨g1, g2⟩ := h5 (w.2 / P j) ((le_div_iff₀ e).2 w1) ((div_le_iff₀ e).2 w2)
    have g3 : (((τ * (w.2 - D j) : ℤ) : ℝ)) = (τ * (w.2 / P j - φ) - τ * (D j / P j - φ)) * P j := by push_cast; field_simp; ring
    have g4 : 0 ≤ τ * (w.2 / P j - φ) - τ * (D j / P j - φ) ∧ τ * (w.2 / P j - φ) - τ * (D j / P j - φ) ≤ 4 * v := by
      rcases hτ with rfl | rfl <;> push_cast at g1 g2 ⊢ <;> constructor <;> linarith
    obtain ⟨x, y, k1, k2, v', k3, k4⟩ := (a (τ * (w.2 - D j)) w.2 (by
      have : (0 : ℝ) ≤ ((τ * (w.2 - D j) : ℤ) : ℝ) := by rw [g3]; exact mul_nonneg g4.1 e.le
      exact_mod_cast this) (by rw [g3]; exact mul_le_mul_of_nonneg_right (g4.2.trans v1) e.le)).2 (by rcases hτ with rfl | rfl <;> ring)
    obtain rfl : x = w.2 := by exact_mod_cast k1
    have k5 : (v', w.2) = w := same_place b k3 hw rfl
    refine ⟨(v', y), k4, show v' = w.1 from congrArg Prod.fst k5, ?_⟩
    change (y : ℤ) - sg σ * w.2 = _
    rw [k2, hσ]; ring
  refine ⟨σ, -(τ : ℝ) * φ, φ + τ * (2 * v), ?_, ?_, ?_⟩
  · rcases hτ with rfl | rfl <;> push_cast at e0 e1
    · refine com (φ + v) (φ + 3 * v) (by linarith) (by push_cast; linarith) (by push_cast; linarith) (by linarith) fun x x1 x2 => ⟨by push_cast; linarith, by push_cast; linarith⟩
    · refine com (φ - 3 * v) (φ - v) (by linarith) (by push_cast; linarith) (by push_cast; linarith) (by linarith) fun x x1 x2 => ⟨by push_cast; linarith, by push_cast; linarith⟩
  · rcases hτ with rfl | rfl <;> push_cast <;> rw [abs_lt] <;> constructor <;> linarith
  · rw [hval, sub_zero, abs_of_pos (by positivity)]; linarith

/-- The rule at the list which has the long run. -/
theorem tip_self (hP : Tendsto P atTop atTop) (hF : Full P F) (hs : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (h : Tap P (Sl F G)) {X : ℝ → Prop} (hX : ∀ φ, ¬ X φ) : Tip P F G X :=
  ⟨fun _ _ h1 h2 => .inl (h.vis hP hF hs h1 h2), fun φ hφ => (hX φ hφ).elim⟩

/-- The rule at the other list, which has the same slot 0. -/
theorem tip_other (hP : Tendsto P atTop atTop) (hF : Full P F) (hs : ∀ᶠ j in atTop, (F j).Pairwise fun a b => a.2 < b.2) (h : Tap P (Sl F G))
    (e : ∀ᶠ j in atTop, ∀ d, Hit (F j) (G j) d 0 ↔ Hit (F j) (G' j) d 0) : Tip P F G' fun φ => Vis P F G φ 0 := by
  refine ⟨fun d φ h1 h2 => .inr (h.vis hP hF hs ((h1.and_eventually e).mono fun j ⟨a, b⟩ => (b _).2 a) h2), fun φ hφ => ?_⟩
  obtain ⟨d, h1, h2⟩ := h.hits hP hF hφ
  exact ⟨d, fun _ => 0, by filter_upwards [h1, e] with j a b using (b _).1 a, h2, by simp⟩

/-! ### Arcs -/

/-- An end of an arc is before or behind a whole piece around X. -/
theorem end_side (hP : Tendsto P atTop atTop) {y X : ℕ → ℤ} (h : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((y j - X j : ℤ) : ℝ) / P j) atTop (𝓝 c)) :
    ∃ δ : ℝ, 0 < δ ∧ ((∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → y j < X j + k) ∨ ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → X j + k < y j) := by
  obtain ⟨c, hc, h⟩ := h
  rcases lt_or_gt_of_ne hc with h0 | h0
  · refine ⟨-c / 2, by linarith, .inl ?_⟩
    filter_upwards [h.eventually_lt_const (show c < c / 2 by linarith), hP.eventually_gt_atTop 0] with j a b k hk
    rw [div_lt_iff₀ b] at a
    have := (abs_le.1 hk).1
    have : ((y j : ℤ) : ℝ) < ((X j + k : ℤ) : ℝ) := by push_cast at a ⊢; linarith
    exact_mod_cast this
  · refine ⟨c / 2, by linarith, .inr ?_⟩
    filter_upwards [h.eventually_const_lt (show c / 2 < c by linarith), hP.eventually_gt_atTop 0] with j a b k hk
    rw [lt_div_iff₀ b] at a
    have := (abs_le.1 hk).2
    have : ((X j + k : ℤ) : ℝ) < ((y j : ℤ) : ℝ) := by push_cast at a ⊢; linarith
    exact_mod_cast this

/-- **Arcs whose ends are far from X.** -/
theorem tap_arcs (hP : Tendsto P atTop atTop) {τ ρ : ℤ} (hτ : τ = 1 ∨ τ = -1) (hρ : ρ = 1 ∨ ρ = -1) {X : ℕ → ℤ} (hX : ∃ c : ℝ, Tendsto (fun j => (X j : ℝ) / P j) atTop (𝓝 c)) {L : List Tri}
    (hL : ∀ a ∈ L, (∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((a.1 j - X j : ℤ) : ℝ) / P j) atTop (𝓝 c)) ∧
      (∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((a.2.1 j - X j : ℤ) : ℝ) / P j) atTop (𝓝 c)) ∧ ∃ c : ℝ, Tendsto (fun j => (a.2.2 j : ℝ) / P j) atTop (𝓝 c))
    (hR : ∀ᶠ j in atTop, ∀ h d : ℤ, R j h d ↔ ∃ a ∈ L, a.1 j ≤ h ∧ h < a.2.1 j ∧ d = a.2.2 j + τ * h) (one : ∀ᶠ j in atTop, ∀ h d d' : ℤ, R j h d → R j h d' → d = d') :
    Tap P fun j c d => R j (X j + ρ * c) d := by
  have arc : ∀ a ∈ L, ∃ δ : ℝ, 0 < δ ∧ ((∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → a.1 j ≤ X j + k ∧ X j + k < a.2.1 j) ∨
      ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → ¬ (a.1 j ≤ X j + k ∧ X j + k < a.2.1 j)) := fun a ha => by
    obtain ⟨h1, h2, -⟩ := hL a ha
    obtain ⟨δ, d0, h1⟩ := end_side hP h1
    obtain ⟨ε, e0, h2⟩ := end_side hP h2
    refine ⟨min δ ε, lt_min d0 e0, ?_⟩
    have s : ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ min δ ε * P j → |(k : ℝ)| ≤ δ * P j ∧ |(k : ℝ)| ≤ ε * P j := by
      filter_upwards [hP.eventually_ge_atTop 0] with j hj k hk
      exact ⟨hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hj), hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hj)⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact .inr (by filter_upwards [h2, s] with j a b k hk; have := a k (b k hk).2; omega)
      · exact .inl (by filter_upwards [h1, h2, s] with j a b c k hk; exact ⟨(a k (c k hk).1).le, b k (c k hk).2⟩)
    · exact .inr (by filter_upwards [h1, s] with j a b k hk; have := a k (b k hk).1; omega)
  have all : ∀ L' : List Tri, (∀ a ∈ L', a ∈ L) → ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ L', (∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → a.1 j ≤ X j + k ∧ X j + k < a.2.1 j) ∨
      ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → ¬ (a.1 j ≤ X j + k ∧ X j + k < a.2.1 j) := by
    intro L'
    induction L' with
    | nil => exact fun _ => ⟨1, one_pos, by simp⟩
    | cons a L' ih =>
      intro hs
      obtain ⟨δ, d0, h1⟩ := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
      obtain ⟨ε, e0, h2⟩ := arc a (hs a List.mem_cons_self)
      refine ⟨min δ ε, lt_min d0 e0, fun b hb => ?_⟩
      have s : ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ min δ ε * P j → |(k : ℝ)| ≤ δ * P j ∧ |(k : ℝ)| ≤ ε * P j := by
        filter_upwards [hP.eventually_ge_atTop 0] with j hj k hk
        exact ⟨hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hj), hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hj)⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h2.imp (fun h => by filter_upwards [h, s] with j a b k hk using a k (b k hk).2) fun h => by filter_upwards [h, s] with j a b k hk using a k (b k hk).2
      · exact (h1 b hb).imp (fun h => by filter_upwards [h, s] with j a b k hk using a k (b k hk).1) fun h => by filter_upwards [h, s] with j a b k hk using a k (b k hk).1
  obtain ⟨δ, d0, h⟩ := all L fun a ha => ha
  have ab : ∀ {c : ℤ} {b : ℝ}, 0 ≤ c → (c : ℝ) ≤ b → |((ρ * c : ℤ) : ℝ)| ≤ b := fun {c b} h1 h2 => by
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h1
    rcases hρ with rfl | rfl <;> push_cast
    · rwa [one_mul, abs_of_nonneg h1]
    · rwa [neg_one_mul, abs_neg, abs_of_nonneg h1]
  refine ⟨δ, d0, ?_⟩
  by_cases hin : ∃ a ∈ L, ∀ᶠ j in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → a.1 j ≤ X j + k ∧ X j + k < a.2.1 j
  · obtain ⟨a, ha, h1⟩ := hin
    obtain ⟨x, hX⟩ := hX
    obtain ⟨y, hy⟩ := (hL a ha).2.2
    refine .inr ⟨τ * ρ, fun j => a.2.2 j + τ * X j, y + τ * x, ?_, (hy.add (hX.const_mul (τ : ℝ))).congr fun j => by push_cast; ring, ?_⟩
    · rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
    · filter_upwards [h1, hR, one] with j a1 a2 a3 c d c0 c1
      have k := a1 (ρ * c) (ab c0 c1)
      have h2 : R j (X j + ρ * c) (a.2.2 j + τ * X j + τ * ρ * c) := (a2 _ _).2 ⟨a, ha, k.1, k.2, by ring⟩
      exact ⟨fun h3 => a3 _ _ _ h3 h2, fun h3 => h3 ▸ h2⟩
  · left
    have out : ∀ L' : List Tri, (∀ a ∈ L', a ∈ L) → ∀ᶠ j in atTop, ∀ a ∈ L', ∀ k : ℤ, |(k : ℝ)| ≤ δ * P j → ¬ (a.1 j ≤ X j + k ∧ X j + k < a.2.1 j) := by
      intro L'
      induction L' with
      | nil => exact fun _ => .of_forall fun j => by simp
      | cons a L' ih =>
        intro hs
        filter_upwards [ih fun b hb => hs b (List.mem_cons_of_mem _ hb), (h a (hs a List.mem_cons_self)).resolve_left fun h => hin ⟨a, hs a List.mem_cons_self, h⟩] with j a1 a2 b hb
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [a2, a1 b hb]
    filter_upwards [out L fun a ha => ha, hR] with j a1 a2 c d c0 c1 h3
    obtain ⟨a, ha, k1, k2, -⟩ := (a2 _ _).1 h3
    exact a1 a ha _ (ab c0 c1) ⟨k1, k2⟩

end CriticalFK.P2264
