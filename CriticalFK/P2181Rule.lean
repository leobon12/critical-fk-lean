import CriticalFK.P2181Same

/-! P2181: `Vis`, the part of the trace which the common places show. If every common slot with a number ≥ 1 belongs to a long run (`Broad`), and the slots with the number 0 follow a rule X, then the trace is `Vis` and X
(`trace_rule`), and without a long run there is at most one common slot (`clear_of`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 P965 P1645 P1647

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)}

/-- (φ,v) is a limit of common places: φ on the source, v on the consumer. -/
def Vis (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (φ v : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ σ o ψ, Com P F G σ o ψ ∧ |ψ - φ| < ε ∧ |o + sg σ * ψ - v| < ε

/-- Common slots with a number ≥ 1 on the side of the consumer belong to long runs. -/
def Broad (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ (d c : ℕ → ℕ) (φ v : ℝ), (∃ᶠ j in atTop, Hit (F j) (G j) (d j) (c j) ∧ 1 ≤ c j) → Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) → Tendsto (fun j => (c j : ℝ) / P j) atTop (𝓝 v) → Vis P F G φ v

/-- The common slot with the number 0 of the consumer stands at the end of a long run, or at a place of X; at the places of X there is one. -/
def Tip (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (X : ℝ → Prop) : Prop :=
  (∀ (d : ℕ → ℕ) (φ : ℝ), (∃ᶠ j in atTop, Hit (F j) (G j) (d j) 0) → Tendsto (fun j => (d j : ℝ) / P j) atTop (𝓝 φ) → Vis P F G φ 0 ∨ X φ) ∧ ∀ φ, X φ → Trace P F G φ 0

theorem vis_trace (hP : Tendsto P atTop atTop) (hR : Runs P F G) (hF : Full P F) {φ v : ℝ} (h : Vis P F G φ v) : Trace P F G φ v := by
  obtain ⟨σ, N, lo, hi, c, l, r, o, R⟩ := runs_listed hP hR
  have key : ∀ ε : ℝ, 0 < ε → ∃ i ψ, l i ≤ ψ ∧ ψ ≤ r i ∧ |ψ - φ| < ε ∧ |o i + sg σ * ψ - v| < ε := fun ε hε => by
    obtain ⟨σ', a, ψ, h1, h2, h3⟩ := h ε hε
    obtain ⟨rfl, ⟨i, h4, h5, rfl⟩, -⟩ := turned_of R hP hF h1
    exact ⟨i, ψ, h4, h5, h2, h3⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ ε : ℝ, 0 < ε → ∃ ψ, l i ≤ ψ ∧ ψ ≤ r i ∧ |ψ - φ| < ε ∧ |o i + sg σ * ψ - v| < ε := by
    by_contra h0
    push Not at h0
    choose e he h1 using h0
    obtain ⟨i₀, -⟩ := key 1 one_pos
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
    obtain ⟨i, ψ, h2, h3, h4, h5⟩ := key (Finset.univ.inf' hne e) ((Finset.lt_inf'_iff hne).2 fun i _ => he i)
    have h6 : Finset.univ.inf' hne e ≤ e i := Finset.inf'_le _ (Finset.mem_univ i)
    exact absurd (h5.trans_le h6) (not_lt.2 (h1 i ψ h2 h3 (h4.trans_le h6)))
  refine (R.trace_iff hP).2 ⟨i, ?_, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, h1, -, h3, -⟩ := hi ε hε
    linarith [(abs_lt.1 h3).2]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, -, h2, h3, -⟩ := hi ε hε
    linarith [(abs_lt.1 h3).1]
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨ψ, -, -, h3, h4⟩ := hi (ε / 2) (half_pos hε)
    rw [abs_lt] at h3 h4
    rw [Real.dist_eq, abs_le]
    rcases sg_cases σ with e | e <;> rw [e] at h4 ⊢ <;> push_cast at h4 ⊢ <;> constructor <;> linarith

/-- **The rule of the trace.** -/
theorem trace_rule (hP : Tendsto P atTop atTop) (hR : Runs P F G) (hF : Full P F) (B : Broad P F G) {X : ℝ → Prop} (T : Tip P F G X) (φ v : ℝ) :
    Trace P F G φ v ↔ Vis P F G φ v ∨ (v = 0 ∧ X φ) := by
  constructor
  · rintro ⟨d, c, h1, h2, h3⟩
    by_cases h0 : ∃ᶠ j in atTop, c j = 0
    · have hv : v = 0 := by
        refine (tendsto_nhds_unique_of_frequently_eq h3 tendsto_const_nhds (h0.mono fun j hj => ?_))
        rw [hj]; simp
      subst hv
      exact (T.1 d φ ((h0.and_eventually h1).mono fun j ⟨a, b⟩ => a ▸ b) h2).imp id fun h => ⟨rfl, h⟩
    · exact .inl (B d c φ v ((h1.and (not_frequently.1 h0)).mono fun j ⟨a, b⟩ => ⟨a, by omega⟩).frequently h2 h3)
  · rintro (h | ⟨rfl, h⟩)
    · exact vis_trace hP hR hF h
    · exact T.2 φ h

/-- **Without a long run there is at most one common slot.** -/
theorem clear_of (hP : Tendsto P atTop atTop) (hR : Runs P F G) (hF : Full P F) (B : Broad P F G) (hG : ∀ᶠ j in atTop, (G j).Pairwise fun a b => a.2 < b.2) (h1 : ∀ᶠ j in atTop, One (F j))
    (L : ∀ σ o φ, Com P F G σ o φ → Lone P F G σ) : Clear P F G := by
  refine ⟨L, or_iff_not_imp_left.2 fun h0 => ?_⟩
  obtain ⟨σ, N, lo, hi, c, l, r, o, R⟩ := runs_listed hP hR
  have hlr : ∀ i, l i = r i := fun i => by
    by_contra hne
    obtain ⟨φ, h2, h3⟩ := exists_between (lt_of_le_of_ne (R.le hP i).2 hne)
    exact h0 ⟨_, _, _, R.com hP hF h2 h3⟩
  have zero : ∀ i, ∀ᶠ j in atTop, ∀ d b : ℕ, lo i j ≤ d → (d : ℤ) < hi i j → (b : ℤ) = c i j + sg σ * d → b = 0 := fun i => by
    by_contra h2
    rw [not_eventually] at h2
    -- a place of this run with a number ≥ 1, where there is one
    let q : ℕ → ℕ × ℕ → Prop := fun j a => lo i j ≤ a.1 ∧ (a.1 : ℤ) < hi i j ∧ (a.2 : ℤ) = c i j + sg σ * a.1
    have ex : ∀ᶠ j in atTop, ∃ a, q j a := by
      filter_upwards [R.alive, R.nat] with j a1 a2
      obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (a1 i).1
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a2 i (lo i j) le_rfl (a1 i).2)
      exact ⟨(x, b), by dsimp only; omega, by dsimp only; have := (a1 i).2; omega, by dsimp only; rw [← hb, hx]⟩
    let f : ℕ → ℕ × ℕ := fun j => if h : ∃ a, q j a ∧ 1 ≤ a.2 then h.choose else if h : ∃ a, q j a then h.choose else (0, 0)
    have f1 : ∀ᶠ j in atTop, q j (f j) := ex.mono fun j hj => by
      simp only [f]
      split_ifs with h
      · exact h.choose_spec.1
      · exact hj.choose_spec
    have f2 : ∃ᶠ j in atTop, 1 ≤ (f j).2 := h2.mono fun j hj => by
      push Not at hj
      obtain ⟨d, b, h3, h4, h5, h6⟩ := hj
      have h : ∃ a, q j a ∧ 1 ≤ a.2 := ⟨(d, b), ⟨h3, h4, h5⟩, Nat.one_le_iff_ne_zero.2 h6⟩
      simp only [f]; rw [dite_eq_left h]
      exact h.choose_spec.2
    have hd : Tendsto (fun j => ((f j).1 : ℝ) / P j) atTop (𝓝 (l i)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (R.lim_lo i) (hlr i ▸ R.lim_hi i) ?_ ?_
      · filter_upwards [f1, hP.eventually_gt_atTop 0] with j a1 a2
        exact div_le_div_of_nonneg_right (by exact_mod_cast a1.1) a2.le
      · filter_upwards [f1, hP.eventually_gt_atTop 0] with j a1 a2
        exact div_le_div_of_nonneg_right (by exact_mod_cast a1.2.1.le) a2.le
    have hc : Tendsto (fun j => ((f j).2 : ℝ) / P j) atTop (𝓝 (o i + sg σ * l i)) := by
      refine ((R.lim_c i).add (hd.const_mul (sg σ : ℝ))).congr' (f1.mono fun j a => ?_)
      dsimp only
      rw [← Int.cast_natCast (R := ℝ) (f j).2, a.2.2]; push_cast; ring
    obtain ⟨σ', a, ψ, h3, -⟩ := B _ _ _ _ ((f2.and_eventually (f1.and R.hit)).mono fun j ⟨a, b, c⟩ => ⟨(c _ _).2 ⟨i, b⟩, a⟩) hd hc 1 one_pos
    exact h0 ⟨_, _, _, h3⟩
  filter_upwards [eventually_all.2 zero, R.hit, h1, hG, R.sorted] with j a1 a2 a3 a4 a5 d b d' b' h2 h3
  obtain ⟨i, e1, e2, e3⟩ := (a2 _ _).1 h2
  obtain ⟨k, e1', e2', e3'⟩ := (a2 _ _).1 h3
  have hb := a1 i d b e1 e2 e3
  have hb' := a1 k d' b' e1' e2' e3'
  subst hb; subst hb'
  obtain ⟨v, h4, h5⟩ := h2
  obtain ⟨w, h6, h7⟩ := h3
  have : v = w := congrArg Prod.fst (same_place a4 h5 h7 rfl)
  subst this
  exact ⟨a3 v d d' h4 h6, rfl⟩

/-- No common slot at all, or one. -/
theorem clear_few (h : ∀ᶠ j in atTop, ∀ d c d' c', Hit (F j) (G j) d c → Hit (F j) (G j) d' c' → d = d' ∧ c = c') : Clear P F G := by
  refine ⟨fun σ o φ _ d c d' c' h1 h2 _ => ?_, .inr h⟩
  filter_upwards [h, h1, h2] with j a1 a2 a3
  obtain ⟨e1, e2⟩ := a1 _ _ _ _ a2 a3
  rw [e1, e2]

theorem trace_none (h : ∀ᶠ j in atTop, ∀ d c, ¬ Hit (F j) (G j) d c) (φ v : ℝ) : ¬ Trace P F G φ v := by
  rintro ⟨d, c, h1, -⟩
  obtain ⟨j, a1, a2⟩ := (h.and h1).exists
  exact a1 _ _ a2

end CriticalFK.P2181
