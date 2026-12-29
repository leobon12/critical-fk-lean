import CriticalFK.P1893Seq
import CriticalFK.P1645Tame

/-! P1988: the choice of one target. Readings `R` of two sequences of charts in turn, each constant or of the order of the scale, and a
place `t i` in the first charts: along a subsequence there are places `T i` in the second charts such that the places, in turn, keep their
distance from each reading or go away from it. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open P965 (Fixed Sharp)
open P1645 (Tame)
open P1893 (inter inter_even inter_odd inter_all inter_tendsto)

/-- The numbers of the chosen charts of both sequences, in the sequence of the two in turn. -/
def mix (φ : ℕ → ℕ) (j : ℕ) : ℕ := 2 * φ (j / 2) + j % 2

theorem mix_even (φ : ℕ → ℕ) (i : ℕ) : mix φ (2 * i) = 2 * φ i := by simp [mix]
theorem mix_odd (φ : ℕ → ℕ) (i : ℕ) : mix φ (2 * i + 1) = 2 * φ i + 1 := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [mix, h1, h2]

theorem mix_mono {φ : ℕ → ℕ} (h : StrictMono φ) : StrictMono (mix φ) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [mix_even, mix_odd]; omega
  · rw [mix_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, mix_even]
    have := h (Nat.lt_succ_self i); simp only [Nat.succ_eq_add_one] at this; omega

theorem mix_comp (φ ψ : ℕ → ℕ) : mix (φ ∘ ψ) = mix φ ∘ mix ψ := by
  funext j
  revert j
  refine inter_all (fun i => ?_) fun i => ?_
  · simp only [Function.comp_apply, mix_even]
  · simp only [Function.comp_apply, mix_odd]

theorem inter_mix {α : Type*} (f g : ℕ → α) (φ : ℕ → ℕ) : inter (f ∘ φ) (g ∘ φ) = inter f g ∘ mix φ := by
  funext j
  revert j
  refine inter_all (fun i => ?_) fun i => ?_
  · simp only [Function.comp_apply, mix_even, inter_even]
  · simp only [Function.comp_apply, mix_odd, inter_odd]

theorem fixed_comp {α : Type*} {y : ℕ → α} (h : Fixed y) {θ : ℕ → ℕ} (hθ : StrictMono θ) : Fixed (y ∘ θ) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, hθ.tendsto_atTop.eventually h⟩

theorem sharp_comp {y : ℕ → ℤ} (h : Sharp y) {θ : ℕ → ℕ} (hθ : StrictMono θ) : Sharp (y ∘ θ) := by
  rcases h with h | h | h
  · exact .inl (fixed_comp h hθ)
  · exact .inr (.inl (h.comp hθ.tendsto_atTop))
  · exact .inr (.inr (h.comp hθ.tendsto_atTop))

theorem sharp_congr {y y' : ℕ → ℤ} (h : Sharp y) (e : y =ᶠ[atTop] y') : Sharp y' := by
  rcases h with ⟨d, h⟩ | h | h
  · exact .inl ⟨d, (h.and e).mono fun _ h => h.2 ▸ h.1⟩
  · exact .inr (.inl (h.congr' e))
  · exact .inr (.inr (h.congr' e))

theorem sharp_add {y : ℕ → ℤ} (h : Sharp y) (k : ℤ) : Sharp fun j => y j + k := by
  rcases h with ⟨d, h⟩ | h | h
  · exact .inl ⟨d + k, h.mono fun _ h => by simp only [h]⟩
  · exact .inr (.inl (tendsto_atTop_add_const_right _ k h))
  · exact .inr (.inr (tendsto_atBot_add_const_right _ k h))

/-- The sign of a sharp sequence settles; so it is read off at the first charts. -/
theorem sharp_sign {y : ℕ → ℤ} (h : Sharp y) (k : ℤ) (h1 : ∀ i, k ≤ y (2 * i)) : ∀ᶠ j in atTop, k ≤ y j := by
  have he : Tendsto (fun i : ℕ => 2 * i) atTop atTop := (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
  rcases h with ⟨d, h⟩ | h | h
  · obtain ⟨i, hi⟩ := (he.eventually h).exists
    exact h.mono fun j hj => by rw [hj, ← hi]; exact h1 i
  · exact h.eventually_ge_atTop k
  · obtain ⟨i, hi⟩ := (he.eventually (h.eventually_lt_atBot k)).exists
    exact absurd (h1 i) (not_le.2 hi)

section real
variable {S : ℕ → ℝ}

theorem top_div (hS : Tendsto S atTop atTop) {y : ℕ → ℤ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun j => (y j : ℝ) / S j) atTop (𝓝 c)) : Sharp y := Tame.sharp hS (.inr ⟨c, hc, h⟩)

/-- One target: no reading stays near a subsequence of the places `t`. -/
theorem choose_far {Q Q' : ℕ → ℝ} (hQ : Tendsto (inter Q Q') atTop atTop) {R : Set (ℕ → ℤ)}
    (hs : ∀ r ∈ R, ∀ r' ∈ R, (fun j => r j - r' j) ∈ R) (ht : ∀ r ∈ R, Tame (inter Q Q') r) {t : ℕ → ℤ} {B : ℕ → ℤ} (hB : B ∈ R)
    (h0 : ∀ i, 0 ≤ t i ∧ t i ≤ B (2 * i)) (hf : ∀ r ∈ R, Tendsto (fun i => |t i - r (2 * i)|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : ℕ → ℤ, ∀ r ∈ R, Sharp fun j => inter (t ∘ φ) T j - r (mix φ j) := by
  have he : Tendsto (fun i : ℕ => 2 * i) atTop atTop := (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
  have ho : Tendsto (fun i : ℕ => 2 * i + 1) atTop atTop := (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
  have hQ0 : Tendsto Q atTop atTop := (hQ.comp he).congr fun i => inter_even _ _ _
  have hQ1 : Tendsto Q' atTop atTop := (hQ.comp ho).congr fun i => inter_odd _ _ _
  obtain ⟨b, hb⟩ := (ht B hB).limit hQ
  have hb0 : Tendsto (fun i => (B (2 * i) : ℝ) / Q i) atTop (𝓝 b) := (hb.comp he).congr fun i => by simp only [Function.comp_apply, inter_even]
  -- the places have a limit along a subsequence
  obtain ⟨θ, -, φ, hφ, hθ⟩ : ∃ θ ∈ Icc (0 : ℝ) (b + 1), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((fun i => (t i : ℝ) / Q i) ∘ φ) atTop (𝓝 θ) := by
    refine isCompact_Icc.tendsto_subseq' (Eventually.frequently ?_)
    filter_upwards [hQ0.eventually_gt_atTop 0, hb0.eventually (gt_mem_nhds (lt_add_one b))] with i h1 h2
    have h3 : (0 : ℝ) ≤ t i := by exact_mod_cast (h0 i).1
    have h4 : (t i : ℝ) ≤ B (2 * i) := by exact_mod_cast (h0 i).2
    exact ⟨by positivity, (div_le_div_of_nonneg_right h4 h1.le).trans h2.le⟩
  have hQφ := hQ.comp (mix_mono hφ).tendsto_atTop
  by_cases hr : ∃ r ∈ R, Tendsto (fun j => (r j : ℝ) / inter Q Q' j) atTop (𝓝 θ)
  · -- a reading r with the same limit: go away from it on the same side
    obtain ⟨r, hrR, hrl⟩ := hr
    have hsg : ∃ (ψ : ℕ → ℕ) (σ : ℤ), StrictMono ψ ∧ (σ = 1 ∨ σ = -1) ∧ Tendsto (fun i => σ * (t (φ (ψ i)) - r (2 * φ (ψ i)))) atTop atTop := by
      have hab := (hf r hrR).comp hφ.tendsto_atTop
      by_cases hp : ∃ᶠ i in atTop, 0 ≤ t (φ i) - r (2 * φ i)
      · obtain ⟨ψ, h1, h2⟩ := extraction_of_frequently_atTop hp
        exact ⟨ψ, 1, h1, .inl rfl, (hab.comp h1.tendsto_atTop).congr fun i => by
          simp only [Function.comp_apply, abs_of_nonneg (h2 i), one_mul]⟩
      · obtain ⟨ψ, h1, h2⟩ := extraction_of_eventually_atTop (not_frequently.1 hp)
        exact ⟨ψ, -1, h1, .inr rfl, (hab.comp h1.tendsto_atTop).congr fun i => by
          simp only [Function.comp_apply, abs_of_neg (not_le.1 (h2 i)), neg_mul, one_mul]⟩
    obtain ⟨ψ, σ, hψ, hσ, hψ2⟩ := hsg
    have hχ := hφ.comp hψ
    refine ⟨φ ∘ ψ, hχ, fun i => r (2 * φ (ψ i) + 1) + σ * ⌊√(Q' (φ (ψ i)))⌋, fun r' hr' => ?_⟩
    have hroot : Tendsto (fun i => ⌊√(Q' (φ (ψ i)))⌋) atTop atTop :=
      tendsto_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (hQ1.comp hχ.tendsto_atTop))
    -- the distance to r itself
    have hd : Tendsto (fun j => σ * (inter (t ∘ φ ∘ ψ) (fun i => r (2 * φ (ψ i) + 1) + σ * ⌊√(Q' (φ (ψ i)))⌋) j - r (mix (φ ∘ ψ) j))) atTop atTop := by
      refine (inter_tendsto hψ2 hroot).congr (inter_all (fun i => ?_) fun i => ?_)
      · simp only [inter_even, mix_even, Function.comp_apply]
      · simp only [inter_odd, mix_odd, Function.comp_apply]
        have : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [add_sub_cancel_left, ← mul_assoc, this, one_mul]
    rcases ht _ (hs r hrR r' hr') with ⟨d, h1⟩ | ⟨c, hc, h1⟩
    · -- r' keeps its distance from r
      have h1 := (mix_mono hχ).tendsto_atTop.eventually h1
      have h2 : Sharp fun j => inter (t ∘ φ ∘ ψ) (fun i => r (2 * φ (ψ i) + 1) + σ * ⌊√(Q' (φ (ψ i)))⌋) j - r (mix (φ ∘ ψ) j) := by
        rcases hσ with rfl | rfl
        · exact .inr (.inl (hd.congr fun j => one_mul _))
        · exact .inr (.inr ((tendsto_neg_atTop_atBot.comp hd).congr fun j => by simp only [Function.comp_apply]; ring))
      exact sharp_congr (sharp_add h2 d) (h1.mono fun j hj => by simp only at hj ⊢; rw [← hj]; ring)
    · -- r' goes away from r with the speed of the scale
      have h2 : Tendsto (fun j => ((inter (t ∘ φ ∘ ψ) (fun i => r (2 * φ (ψ i) + 1) + σ * ⌊√(Q' (φ (ψ i)))⌋) j : ℤ) : ℝ) / inter Q Q' (mix (φ ∘ ψ) j))
          atTop (𝓝 θ) := by
        refine (inter_tendsto (hθ.comp hψ.tendsto_atTop) (?_ : Tendsto (fun i => ((r (2 * φ (ψ i) + 1) + σ * ⌊√(Q' (φ (ψ i)))⌋ : ℤ) : ℝ) /
          Q' (φ (ψ i))) atTop (𝓝 θ))).congr (inter_all (fun i => ?_) fun i => ?_)
        · have h3 : Tendsto (fun i => (r (2 * φ (ψ i) + 1) : ℝ) / Q' (φ (ψ i))) atTop (𝓝 θ) :=
            ((hrl.comp ho).comp hχ.tendsto_atTop).congr fun i => by simp only [Function.comp_apply, inter_odd]
          have h4 : Tendsto (fun i => (⌊√(Q' (φ (ψ i)))⌋ : ℝ) / Q' (φ (ψ i))) atTop (𝓝 0) := by
            have h5 : Tendsto (fun i => (√(Q' (φ (ψ i))))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hQ1.comp hχ.tendsto_atTop))
            refine squeeze_zero' ?_ ?_ h5
            · filter_upwards [(hQ1.comp hχ.tendsto_atTop).eventually_gt_atTop 0] with i hi
              have h7 : (0 : ℝ) < Q' (φ (ψ i)) := hi
              have : (0 : ℝ) ≤ ⌊√(Q' (φ (ψ i)))⌋ := by exact_mod_cast Int.floor_nonneg.2 (Real.sqrt_nonneg _)
              positivity
            · filter_upwards [(hQ1.comp hχ.tendsto_atTop).eventually_gt_atTop 0] with i hi
              have h7 : (0 : ℝ) < Q' (φ (ψ i)) := hi
              have h8 := Real.sqrt_pos.2 h7
              rw [div_le_iff₀ h7]
              refine (Int.floor_le _).trans (le_of_eq ?_)
              rw [eq_comm, inv_mul_eq_div, div_eq_iff h8.ne', Real.mul_self_sqrt h7.le]
          have := h3.add (h4.const_mul (σ : ℝ))
          rw [mul_zero, add_zero] at this
          exact this.congr fun i => by push_cast; ring
        · simp only [inter_even, mix_even, Function.comp_apply]
        · simp only [inter_odd, mix_odd, Function.comp_apply]
      have h3 : Tendsto (fun j => ((r (mix (φ ∘ ψ) j) - r' (mix (φ ∘ ψ) j) : ℤ) : ℝ) / inter Q Q' (mix (φ ∘ ψ) j)) atTop (𝓝 c) :=
        h1.comp (mix_mono hχ).tendsto_atTop
      have h4 : Tendsto (fun j => (r (mix (φ ∘ ψ) j) : ℝ) / inter Q Q' (mix (φ ∘ ψ) j)) atTop (𝓝 θ) := hrl.comp (mix_mono hχ).tendsto_atTop
      refine top_div (hQ.comp (mix_mono hχ).tendsto_atTop) hc ?_
      have h5 := (h2.sub h4).add h3
      rw [sub_self, zero_add] at h5
      exact h5.congr fun j => by simp only [Function.comp_apply]; push_cast; ring
  · -- no reading has the limit θ
    refine ⟨φ, hφ, fun i => ⌊θ * Q' (φ i)⌋, fun r hrR => ?_⟩
    obtain ⟨ρ, hρ⟩ := (ht r hrR).limit hQ
    have hne : θ - ρ ≠ 0 := fun h => hr ⟨r, hrR, by rwa [sub_eq_zero.1 h]⟩
    refine top_div hQφ hne ?_
    have h2 : Tendsto (fun j => ((inter (t ∘ φ) (fun i => ⌊θ * Q' (φ i)⌋) j : ℤ) : ℝ) / inter Q Q' (mix φ j)) atTop (𝓝 θ) := by
      refine (inter_tendsto hθ (?_ : Tendsto (fun i => ((⌊θ * Q' (φ i)⌋ : ℤ) : ℝ) / Q' (φ i)) atTop (𝓝 θ))).congr (inter_all (fun i => ?_) fun i => ?_)
      · have h5 : Tendsto (fun i => (Q' (φ i))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (hQ1.comp hφ.tendsto_atTop)
        have h6 := tendsto_const_nhds (x := θ).sub h5
        rw [sub_zero] at h6
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h6 tendsto_const_nhds ?_ ?_
        · filter_upwards [(hQ1.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i hi
          have h7 : (0 : ℝ) < Q' (φ i) := hi
          rw [le_div_iff₀ h7, sub_mul, inv_mul_cancel₀ h7.ne']
          exact (Int.sub_one_lt_floor _).le
        · filter_upwards [(hQ1.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i hi
          have h7 : (0 : ℝ) < Q' (φ i) := hi
          rw [div_le_iff₀ h7]
          exact Int.floor_le _
      · simp only [inter_even, mix_even, Function.comp_apply]
      · simp only [inter_odd, mix_odd]
    have h3 : Tendsto (fun j => (r (mix φ j) : ℝ) / inter Q Q' (mix φ j)) atTop (𝓝 ρ) := hρ.comp (mix_mono hφ).tendsto_atTop
    exact (h2.sub h3).congr fun j => by simp only [Function.comp_apply]; push_cast; ring

/-- **The choice of one target.** -/
theorem choose_one {Q Q' : ℕ → ℝ} (hQ : Tendsto (inter Q Q') atTop atTop) {R : Set (ℕ → ℤ)}
    (hs : ∀ r ∈ R, ∀ r' ∈ R, (fun j => r j - r' j) ∈ R) (ht : ∀ r ∈ R, Tame (inter Q Q') r) {t : ℕ → ℤ} {B : ℕ → ℤ} (hB : B ∈ R)
    (h0 : ∀ i, 0 ≤ t i ∧ t i ≤ B (2 * i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : ℕ → ℤ, ∀ r ∈ R, Sharp fun j => inter (t ∘ φ) T j - r (mix φ j) := by
  by_cases hf : ∀ r ∈ R, Tendsto (fun i => |t i - r (2 * i)|) atTop atTop
  · exact choose_far hQ hs ht hB h0 hf
  push Not at hf
  obtain ⟨r, hr, hn⟩ := hf
  -- along a subsequence the distance from r is one number k
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∃ᶠ i in atTop, |t i - r (2 * i)| < K := by
    by_contra hno
    push Not at hno
    exact hn (tendsto_atTop.2 fun K => (hno K).mono fun i hi => hi)
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hK
  obtain ⟨ψ, hψ, h2⟩ := P1893.subseq_of_finite (fun i => t (φ i) - r (2 * φ i)) (finite_Ioo (-K) K) fun i => abs_lt.1 (h1 i)
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun i => r (2 * φ (ψ i) + 1) + (t (φ (ψ 0)) - r (2 * φ (ψ 0))), fun r' hr' => ?_⟩
  have h3 : ∀ j, inter (t ∘ φ ∘ ψ) (fun i => r (2 * φ (ψ i) + 1) + (t (φ (ψ 0)) - r (2 * φ (ψ 0)))) j - r (mix (φ ∘ ψ) j) = t (φ (ψ 0)) - r (2 * φ (ψ 0)) := by
    refine inter_all (fun i => ?_) fun i => ?_
    · simp only [inter_even, mix_even, Function.comp_apply]; exact h2 i 0
    · simp only [inter_odd, mix_odd, Function.comp_apply]; ring
  exact sharp_congr (sharp_add (sharp_comp ((ht _ (hs r hr r' hr')).sharp hQ) (mix_mono (hφ.comp hψ))) (t (φ (ψ 0)) - r (2 * φ (ψ 0))))
    (.of_forall fun j => by have := h3 j; simp only [Function.comp_apply] at this ⊢; linarith)
end real

/-- **Finitely many targets, one after the other.** -/
theorem choose_all {A : Type*} {Q Q' : ℕ → ℝ} (hQ : Tendsto (inter Q Q') atTop atTop) (R : A → Set (ℕ → ℤ)) (t : A → ℕ → ℤ) (B : A → ℕ → ℤ) :
    ∀ L : List A, (∀ a ∈ L, (∀ r ∈ R a, ∀ r' ∈ R a, (fun j => r j - r' j) ∈ R a) ∧ (∀ r ∈ R a, Tame (inter Q Q') r) ∧ B a ∈ R a ∧
      ∀ i, 0 ≤ t a i ∧ t a i ≤ B a (2 * i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : A → ℕ → ℤ, ∀ a ∈ L, ∀ r ∈ R a, Sharp fun j => inter (t a ∘ φ) (T a) j - r (mix φ j)
  | [], _ => ⟨id, strictMono_id, fun _ _ => 0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: L, h => by
    obtain ⟨φ, hφ, T, hT⟩ := choose_all hQ R t B L fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨h1, h2, h3, h4⟩ := h a List.mem_cons_self
    have hm := mix_mono hφ
    obtain ⟨ψ, hψ, U, hU⟩ := choose_one (Q := Q ∘ φ) (Q' := Q' ∘ φ) (R := {r | ∃ r0 ∈ R a, r = r0 ∘ mix φ}) (t := t a ∘ φ) (B := B a ∘ mix φ)
      (by rw [inter_mix]; exact hQ.comp hm.tendsto_atTop) (by rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩; exact ⟨_, h1 r hr r' hr', rfl⟩)
      (by
        rintro _ ⟨r, hr, rfl⟩
        rw [inter_mix]
        rcases h2 r hr with h | ⟨c, hc, h⟩
        · exact .inl (fixed_comp h hm)
        · exact .inr ⟨c, hc, h.comp hm.tendsto_atTop⟩) ⟨_, h3, rfl⟩
      (fun i => by simp only [Function.comp_apply, mix_even]; exact h4 _)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun b => if b = a then U else T b ∘ ψ, fun b hb r hr => ?_⟩
    by_cases hba : b = a
    · subst hba
      simp only [ite_true]
      refine sharp_congr (hU _ ⟨r, hr, rfl⟩) (.of_forall fun j => ?_)
      simp only [mix_comp, Function.comp_apply]; rfl
    · simp only [hba, ite_false]
      refine sharp_congr (sharp_comp (hT b ((List.mem_cons.1 hb).resolve_left hba) r hr) (mix_mono hψ)) (.of_forall fun j => ?_)
      have e := congrFun (inter_mix (t b ∘ φ) (T b) ψ) j
      simp only [Function.comp_apply, mix_comp] at e ⊢
      rw [← e]; rfl

#print axioms choose_all
end CriticalFK.P1988
