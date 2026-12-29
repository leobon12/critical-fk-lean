import CriticalFK.P1499Jump
import CriticalFK.P578Plan

/-! P1499: `P578.Gap2`, the lattice mass of a gap. Two blocks bring the walk near the end
point, one coordinate each and with at most one large step; the last block ends exactly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal Topology
namespace CriticalFK.P1499
open CriticalFK.I01 CriticalFK.P578

/-- The word moves the coordinate `a` by nearly `x` and the other one by nearly nothing. -/
def Near (a : Fin 2) (x D : ℝ) (w : List Move) : Prop :=
  (∀ j ≤ w.length, ∀ b, |(wsum (w.take j) b : ℝ)| ≤ (if b = a then |x| else 0) + D) ∧
    ∀ b, |(wsum w b : ℝ) - (if b = a then x else 0)| ≤ D

theorem side_iff (a b : Fin 2) : sideOf a = (if b = 0 then F14.Side.left else .right) ↔ b = a := by
  fin_cases a <;> fin_cases b <;> simp [sideOf]

theorem wsum_step {a : Fin 2} {m : Move} (h : (raw m).1 = sideOf a) (v : List Move) (b : Fin 2) :
    (wsum (m :: v) b : ℝ) = (if b = a then ((raw m).2 : ℝ) else 0) + wsum v b := by
  have h1 : wsum (m :: v) b = (if b = a then (raw m).2 else 0) + wsum v b := by
    unfold wsum
    rw [List.map_cons, List.sum_cons]
    congr 1
    change (if (raw m).1 = (if b = 0 then F14.Side.left else .right) then (raw m).2 else 0) = _
    rw [h]
    exact if_congr (side_iff a b) rfl rfl
  rw [h1]; push_cast; rfl

theorem near_small {a : Fin 2} {x D : ℝ} {w : List Move} (hx : |x| ≤ D / 2)
    (hw : Stays w (D / 2)) : Near a x D w := by
  have h0 := abs_nonneg x
  constructor
  · intro j hj b
    have := hw j hj b
    split_ifs <;> linarith
  · intro b
    have h1 := hw w.length le_rfl b
    rw [List.take_length] at h1
    split_ifs
    · linarith [abs_sub (wsum w b : ℝ) x]
    · rw [sub_zero]; linarith

theorem near_jump {a : Fin 2} {x D : ℝ} {u v : List Move} {m : Move}
    (hu : Stays u (D / 16)) (hv : Stays v (D / 16)) (hm : raw m ∈ band (sideOf a) x (D / 4)) :
    Near a x D (u ++ m :: v) := by
  obtain ⟨h1,h2⟩ := hm
  have hD : 0 ≤ D := by linarith [abs_nonneg (((raw m).2 : ℝ) - x)]
  have hy : |((raw m).2 : ℝ)| ≤ |x| + D / 4 := by
    linarith [abs_sub_abs_le_abs_sub ((raw m).2 : ℝ) x]
  have hx := abs_nonneg x
  have ends : ∀ {w : List Move}, Stays w (D / 16) → ∀ b, |(wsum w b : ℝ)| ≤ D / 16 := fun h b => by
    have := h _ le_rfl b
    rwa [List.take_length] at this
  constructor
  · intro j hj b
    rw [List.take_append]
    rcases Nat.lt_or_ge u.length j with hlt | hle
    · obtain ⟨k,hk⟩ : ∃ k, j - u.length = k + 1 := ⟨j - u.length - 1, by omega⟩
      rw [hk, List.take_succ_cons, List.take_of_length_le hlt.le, wsum_append, Int.cast_add,
        wsum_step h1]
      have g1 := ends hu b
      have g2 := hv k (by simp only [List.length_append, List.length_cons] at hj; omega) b
      have g3 := abs_add_le (wsum u b : ℝ)
        ((if b = a then ((raw m).2 : ℝ) else 0) + wsum (v.take k) b)
      have g4 := abs_add_le (if b = a then ((raw m).2 : ℝ) else 0) (wsum (v.take k) b : ℝ)
      split_ifs at * <;> (try simp only [abs_zero] at *) <;> linarith
    · rw [Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil]
      have := hu j hle b
      split_ifs <;> linarith
  · intro b
    rw [wsum_append, Int.cast_add, wsum_step h1]
    have g1 := abs_le.1 (ends hu b)
    have g2 := abs_le.1 (ends hv b)
    have g3 := abs_le.1 h2
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- A block brings one coordinate near a prescribed place with probability bounded below. -/
theorem near_ge {δ M b B : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hb : 0 < b) : ∃ c r₀ : ℝ, 0 < c ∧
    ∀ r ≥ r₀, ∀ n : ℕ, b * r ≤ n → (n : ℝ) ≤ B * r → ∀ (a : Fin 2) (x : ℝ),
      |x| ≤ M * unitPerimeter r →
        ENNReal.ofReal c ≤ massOf (fun w => w.length = n ∧ Near a x (δ * unitPerimeter r) w) := by
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨c₁,r₁,hc₁,H₁⟩ := small_ge (half_pos hδ) hB
  obtain ⟨c₂,r₂,hc₂,H₂⟩ := small_ge (δ := δ / 16) (by positivity) hB
  obtain ⟨c₃,r₃,hc₃,H₃⟩ := jump_ge (θ := δ / 4) (by positivity) hM
  refine ⟨min c₁ (b * (c₂ * c₂) * c₃),max (Real.exp 8) (max r₁ (max r₂ r₃)),by positivity,
    fun r hr n hn1 hn2 a x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r0,r1,r2,r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r0
  have hP : 0 < unitPerimeter r := hr0.trans_le (P393.clock_upper r0).1
  have hn3 : (n : ℝ) ≤ (|B| + 1) * r := by nlinarith [le_abs_self B]
  specialize H₁ r r1 n hn3
  specialize H₂ r r2
  specialize H₃ r r3 (sideOf a) x
  set P := unitPerimeter r with hPdef
  by_cases hs : |x| ≤ δ * P / 2
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (H₁.trans (massOf_mono ?_))
    rintro w ⟨h1,h2⟩
    exact ⟨h1,near_small hs (by convert h2 using 1; ring)⟩
  · rw [not_le] at hs
    have h3 := H₃ (by linarith) hx
    have e16 : δ / 16 * P = δ * P / 16 := by ring
    have e4 : δ / 4 * P = δ * P / 4 := by ring
    rw [e16] at H₂
    rw [e4] at h3
    have hD : 0 < δ * P := by positivity
    have key := jump_lower (ρ := δ * P / 16) n
      (fun _ _ m => raw m ∈ band (sideOf a) x (δ * P / 4)) (fun _ _ _ => 1)
      (fun w => if Near a x (δ * P) w then 1 else 0)
      (fun m => 2 * (δ * P / 16) < |((S08.forgetStep m.1).2 : ℝ)|)
      (fun u v m hm => by
        have h4 := hm.2
        have h5 := abs_sub_abs_le_abs_sub x ((raw m).2 : ℝ)
        rw [abs_sub_comm] at h5
        change _ < |((raw m).2 : ℝ)|
        linarith)
      (fun u hu y hy => not_lt.2 (step_small hu y hy))
      (fun u v m _ hu hv hm => by rw [ite_eq_left (near_jump hu hv hm)])
      (s := ENNReal.ofReal c₂) (h := ENNReal.ofReal (c₃ / r))
      (fun k hk => H₂ k ((Nat.cast_le.2 hk).trans hn3))
      (fun u v _ _ _ => by simpa only [mul_one] using h3)
    calc ENNReal.ofReal (min c₁ (b * (c₂ * c₂) * c₃)) ≤
          n * (ENNReal.ofReal c₂ * ENNReal.ofReal c₂) * ENNReal.ofReal (c₃ / r) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc₂.le,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
          calc b * (c₂ * c₂) * c₃ = b * r * (c₂ * c₂) * (c₃ / r) := by field_simp
            _ ≤ _ := by gcongr
      _ ≤ _ := key
      _ ≤ _ := by
          rw [massOf_wt]
          refine ENNReal.tsum_le_tsum fun w => ?_
          by_cases h1 : w.length = n
          · by_cases h2 : Near a x (δ * P) w
            · rw [wt_pos ⟨h1,h2⟩, ite_eq_left h1, ite_eq_left h2, mul_one]
            · rw [ite_eq_right h2, mul_zero]; exact zero_le
          · rw [ite_eq_right h1, zero_mul]; exact zero_le

/-- Product of a block and a rest which may depend on it. -/
theorem concat_lower {k : ℕ} {S T : List Move → Prop} {R : List Move → List Move → Prop}
    {s t : ℝ≥0∞} (hs : s ≤ massOf (fun w => w.length = k ∧ S w))
    (ht : ∀ u, u.length = k → S u → t ≤ massOf (R u))
    (h : ∀ u v, u.length = k → S u → R u v → T (u ++ v)) : s * t ≤ massOf T := by
  refine le_trans ?_ (tsum_append_le k (wt T))
  refine (mul_le_mul_left hs t).trans ?_
  rw [massOf_wt, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hu : u.length = k ∧ S u
  · rw [wt_pos hu]
    refine (mul_le_mul_right (ht u hu.1 hu.2) _).trans ?_
    rw [massOf_wt, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun v => ?_
    by_cases hv : R u v
    · rw [ite_eq_left hu.1, wt_pos hv, wt_pos (h u v hu.1 hu.2 hv), wordMass_append]
    · rw [wt_neg hv, mul_zero]; exact zero_le
  · rw [wt_neg hu, zero_mul]; exact zero_le

theorem stays_append {u v : List Move} {ρ : ℝ} (hu : Stays u ρ)
    (hv : ∀ j ≤ v.length, ∀ a, |(wsum u a : ℝ) + wsum (v.take j) a| ≤ ρ) : Stays (u ++ v) ρ := by
  intro j hj a
  rw [List.take_append]
  rcases Nat.lt_or_ge u.length j with hlt | hle
  · rw [List.take_of_length_le hlt.le, wsum_append, Int.cast_add]
    exact hv _ (by rw [List.length_append] at hj; omega) a
  · rw [Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil]
    exact hu j hle a

theorem offsetMass : OffsetMass := by
  intro lam ζ κ hlam hζ hκ
  have hd : 0 < κ - ζ := sub_pos.2 hκ
  obtain ⟨η,c₁,r₁,hη,hc₁,H₁⟩ := local_ge (κ := (κ - ζ) / 2) (b := lam / 6) (B := lam)
    (by positivity) (by positivity)
  set δ := min (η / 2) ((κ - ζ) / 4) with hδdef
  have hδ : 0 < δ := by positivity
  have d1 : 2 * δ ≤ η := by linarith [min_le_left (η / 2) ((κ - ζ) / 4)]
  have d2 : 4 * δ ≤ κ - ζ := by linarith [min_le_right (η / 2) ((κ - ζ) / 4)]
  obtain ⟨c₂,r₂,hc₂,H₂⟩ := near_ge (δ := δ) (M := ζ) (b := lam / 6) (B := lam) hδ hζ (by positivity)
  refine ⟨c₂ * (c₂ * c₁),max (Real.exp 8) (max r₁ (max r₂ (12 / lam))),by positivity,
    fun r hr n hn z hz => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r0,r1,r2,r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r0
  have hP : 0 < unitPerimeter r := hr0.trans_le (P393.clock_upper r0).1
  rw [div_le_iff₀ hlam] at r3
  obtain ⟨n1,n2⟩ := abs_le.1 hn
  specialize H₁ r r1
  specialize H₂ r r2
  set P := unitPerimeter r with hPdef
  obtain ⟨k,m,rfl,k1,k2,m1,m2⟩ : ∃ k m : ℕ, n = k + (k + m) ∧ lam / 6 * r ≤ k ∧ (k : ℝ) ≤ lam * r ∧
      lam / 6 * r ≤ m ∧ (m : ℝ) ≤ lam * r := by
    have g1 : (n : ℝ) ≤ 3 * (n / 3 : ℕ) + 2 := by exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 2)
    have g2 : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 3 * (n / 3) ≤ n)
    have g3 : ((n - 2 * (n / 3) : ℕ) : ℝ) = n - 2 * (n / 3 : ℕ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨n / 3,n - 2 * (n / 3),by omega,by linarith,by linarith,?_,?_⟩ <;> rw [g3] <;> linarith
  have hδP : 0 < δ * P := by positivity
  have p1 : 2 * (δ * P) ≤ η * P := by nlinarith
  have p2 : 4 * (δ * P) ≤ κ * P - ζ * P := by nlinarith
  have e : ENNReal.ofReal (c₂ * (c₂ * c₁) / P ^ 2) =
      ENNReal.ofReal c₂ * (ENNReal.ofReal c₂ * ENNReal.ofReal (c₁ / P ^ 2)) := by
    rw [← ENNReal.ofReal_mul hc₂.le, ← ENNReal.ofReal_mul hc₂.le]
    congr 1; ring
  rw [e]
  refine le_trans ?_ (le_of_eq (tsum_congr fun w => by congr) : massOf (fun w =>
    w.length = k + (k + m) ∧ (∀ a, wsum w a = z a) ∧ Stays w (κ * P)) ≤ _)
  refine concat_lower (R := fun u v => v.length = k + m ∧ (∀ a, wsum u a + wsum v a = z a) ∧
      Stays (u ++ v) (κ * P)) (H₂ k k1 k2 0 (z 0) (hz 0)) (fun u hu hu' => ?_) ?_
  · refine concat_lower (R := fun v w => w.length = m ∧
        ((∀ a, wsum w a = z a - wsum u a - wsum v a) ∧ Stays w ((κ - ζ) / 2 * P)))
      (H₂ k k1 k2 1 (z 1) (hz 1)) (fun v hv hv' => ?_) ?_
    · refine H₁ m m1 m2 (fun a => z a - wsum u a - wsum v a) fun a => ?_
      have g1 := abs_le.1 (hu'.2 a)
      have g2 := abs_le.1 (hv'.2 a)
      push_cast
      fin_cases a <;> simp at g1 g2 ⊢ <;> rw [abs_le] <;> constructor <;> linarith
    · rintro v w hv hv' ⟨hw,hw1,hw2⟩
      refine ⟨by rw [List.length_append, hv, hw], fun a => ?_, ?_⟩
      · rw [wsum_append, hw1 a]; ring
      · rw [← List.append_assoc]
        have hz0 := abs_le.1 (hz 0)
        have hz1 := abs_le.1 (hz 1)
        have b1 : ∀ j ≤ u.length, ∀ a, |(wsum (u.take j) a : ℝ)| ≤ ζ * P + δ * P := fun j hj a => by
          refine (hu'.1 j hj a).trans ?_
          have := hz 0
          split_ifs
          · linarith
          · linarith [abs_nonneg (z 0 : ℝ)]
        have g1 := fun a => abs_le.1 (hu'.2 a)
        refine stays_append (stays_append (fun j hj a => (b1 j hj a).trans (by linarith)) ?_) ?_
        · intro j hj a
          have g2 := abs_le.1 (hv'.1 j hj a)
          have g3 := g1 a
          have := hz 1
          rw [abs_le]
          fin_cases a <;> simp at g2 g3 ⊢ <;> constructor <;> linarith
        · intro j hj a
          have g2 := abs_le.1 (hv'.2 a)
          have g3 := g1 a
          have g4 := abs_le.1 (hw2 j hj a)
          rw [wsum_append, abs_le]
          push_cast
          fin_cases a <;> simp at g2 g3 g4 ⊢ <;> constructor <;> linarith
  · rintro u v hu - ⟨hv,h1,h2⟩
    exact ⟨by rw [List.length_append, hu, hv], fun a => by rw [wsum_append, h1 a], h2⟩

theorem Gap2_of : CriticalFK.P578.Gap2 := offsetMass

end CriticalFK.P1499
