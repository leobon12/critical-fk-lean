import CriticalFK.S22DefsIntegrationWeights
import CriticalFK.S21DefsEnumeration
import CriticalFK.P404Excess
import CriticalFK.P412Bridge

/-! P583: the sum over the positions of one forced move, (11.18), p.209. The neighborhoods
depend on the code only. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P583

/-- Integers in a real interval. -/
theorem slots_card {H : ℕ} (x y : ℝ) (hxy : x ≤ y) (S : Finset (Fin H))
    (hS : ∀ k ∈ S, x ≤ (k.val : ℝ) ∧ (k.val : ℝ) ≤ y) : (S.card : ℝ) ≤ y - x + 1 := by
  have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc ⌈x⌉ ⌊y⌋)
    (fun k => (k.val : ℤ))
    (fun k hk => by
      have := hS k hk
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Int.ceil_le.2 (by exact_mod_cast this.1), Int.le_floor.2 (by exact_mod_cast this.2)⟩)
    (fun a _ b _ h => Fin.ext (by simpa using h))
  rw [Int.card_Icc] at h
  have h1 := Int.floor_le y
  have h2 := Int.le_ceil x
  have h3 : (S.card : ℝ) ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) := by exact_mod_cast h
  refine h3.trans ?_
  have h4 : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) : ℝ) = ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) := by
    rw [Int.toNat_eq_max]
  rw [show (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) : ℝ) by norm_cast, h4]
  push_cast
  exact max_le (by linarith) (by linarith)

section Near
variable {R J n A B H : ℕ} (c : S21.AddressCode R J n A B) (depth : Fin n → ℕ)
  (s : S21.Scales) (U : ℝ)

/-- Positions near an occupied box of level `l`, up to four units of the next level. -/
def nearBox (l b : ℕ) : Finset (Fin H) := Finset.univ.filter fun k =>
  U + ((b : ℝ) + S21.gridBox s.T U 0 * (R:ℝ)^l) * s.r l - 4 * s.r (l+1) ≤ k.val ∧
  (k.val : ℝ) ≤ U + ((b : ℝ) + S21.gridBox s.T U 0 * (R:ℝ)^l) * s.r l + s.r l + 4 * s.r (l+1)
def near (l : ℕ) : Finset (Fin H) := (c.boxes depth l).biUnion fun b => nearBox (R := R) s U l b

theorem near_card (l : ℕ) (h1 : 1 ≤ s.r (l+1)) (h0 : s.r l = R * s.r (l+1)) :
    ((near (H := H) c depth s U l).card : ℝ) ≤ (c.boxes depth l).card * ((R + 9) * s.r (l+1)) := by
  have h2 : 0 ≤ s.r l := by rw [h0]; positivity
  calc _ ≤ ∑ b ∈ c.boxes depth l, ((nearBox (R := R) (H := H) s U l b).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ c.boxes depth l, (R + 9) * s.r (l+1) := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine (slots_card _ _ ?_ _ fun k hk => (Finset.mem_filter.1 hk).2).trans ?_
        · linarith
        · rw [h0]; linarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The normalization cost of a forced position, for a fixed code. -/
def majorant (θ : ℝ) (i : ℕ) (k : Fin H) : ℝ :=
  1 + ∑ l ∈ Finset.range (J+1), if i < l+1 ∧ k ∈ near c depth s U l
    then (s.r i / s.r (l+1))^θ else 0

variable {c depth s U}

theorem majorant_nonneg (hr : ∀ j, 0 < s.r j) (θ : ℝ) (i : ℕ) (k : Fin H) :
    0 ≤ majorant c depth s U θ i k := by
  unfold majorant
  refine add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ?_)
  split_ifs
  · exact Real.rpow_nonneg (div_pos (hr _) (hr _)).le _
  · exact le_rfl

/-- A leaf active at level `l` has its box among the boxes of the code. -/
theorem mem_near {F : S21.Leaves n} (hT : 0 < s.T) (hR2 : 2 ≤ s.R)
    (hE : S21.Encodes c F s U) {l : ℕ} {e : Fin n} (hl : l ≤ F.depth e) {k : Fin H}
    (hk : |(k.val : ℝ) - F.time e| ≤ 4 * s.r (l+1)) : k ∈ near c F.depth s U l := by
  obtain ⟨rfl, rfl, -, hE⟩ := hE
  have hR0 : 0 < s.R := by omega
  have key : ((c.box F.depth e l : ℕ) : ℤ) =
      S21.gridBox (s.r l) U (F.time e) - S21.gridBox s.T U 0 * (s.R : ℤ)^l := by
    have hp : (((s.R ^ (F.depth e - l) : ℕ)) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hR0 _).ne'
    rw [S21.AddressCode.box, Int.natCast_div, hE e, P412.gridBox_nest_pow s hT hR2 U _ hl]
    have e1 : (s.R : ℤ) ^ F.depth e = (s.R : ℤ) ^ l * ((s.R ^ (F.depth e - l) : ℕ) : ℤ) := by
      push_cast; rw [← pow_add]; congr 1; omega
    rw [e1, ← mul_assoc, Int.sub_mul_ediv_right _ _ hp]
  have h1 := P404.box_bounds (P404.r_pos hT hR2 l) (rfl : S21.gridBox (s.r l) U (F.time e) = _)
  have h2 : ((S21.gridBox (s.r l) U (F.time e) : ℤ) : ℝ) =
      (c.box F.depth e l : ℝ) + S21.gridBox s.T U 0 * (s.R:ℝ)^l := by
    have h3 : S21.gridBox (s.r l) U (F.time e) =
      ((c.box F.depth e l : ℕ) : ℤ) + S21.gridBox s.T U 0 * (s.R : ℤ)^l := by rw [key]; ring
    rw [h3]; push_cast; ring
  rw [h2] at h1
  refine Finset.mem_biUnion.2 ⟨c.box F.depth e l, Finset.mem_image.2 ⟨e, by simpa using hl, rfl⟩, ?_⟩
  rw [abs_le] at hk
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, by linarith⟩

/-- (11.18) in unnormalized form, for the positions `S` of one box of width `r(i)`. -/
theorem majorant_sum (hs : s.R = R) (hR : 2 ≤ R) (hT : 0 < s.T) (h1 : ∀ j ≤ J+1, 1 ≤ s.r j)
    {θ : ℝ} (S : Finset (Fin H)) {i : ℕ} (hS : (S.card : ℝ) ≤ 2 * s.r i) :
    (s.r i)⁻¹ * ∑ k ∈ S, majorant c depth s U θ i k ≤
      2 + ∑ l ∈ Finset.range (J+1), if i < l+1 then
        ((R:ℝ)^(-(1-θ)))^(l+1-i) * ((R+9) * (c.boxes depth l).card) else 0 := by
  have hr : ∀ j, 0 < s.r j := P404.r_pos hT (by omega)
  have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have e1 : ∑ k ∈ S, majorant c depth s U θ i k = S.card +
      ∑ l ∈ Finset.range (J+1), ∑ k ∈ S, if i < l+1 ∧ k ∈ near c depth s U l
        then (s.r i / s.r (l+1))^θ else 0 := by
    simp only [majorant, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
  rw [e1, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun l hl => ?_)
  · rw [inv_mul_le_iff₀ (hr i)]; linarith
  have hl' : l + 1 ≤ J + 1 := by have := Finset.mem_range.1 hl; omega
  by_cases hil : i < l+1
  swap
  · simp [hil]
  simp only [hil, true_and, ite_true]
  have h0 : s.r l = R * s.r (l+1) := by
    unfold S21.Scales.r; rw [hs, pow_succ]; field_simp
  set x := s.r i / s.r (l+1) with hx
  have hx0 : 0 < x := div_pos (hr _) (hr _)
  have hxR : x = (R:ℝ)^(l+1-i) := by
    have : (R:ℝ)^(l+1) = (R:ℝ)^i * (R:ℝ)^(l+1-i) := by rw [← pow_add]; congr 1; omega
    rw [hx]; unfold S21.Scales.r; rw [hs, this]; field_simp
  have h2 : ∑ k ∈ S, (if k ∈ near c depth s U l then x^θ else 0) ≤
      (c.boxes depth l).card * ((R + 9) * s.r (l+1)) * x^θ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (near_card (H := H) c depth s U l (h1 _ hl') h0))
      (Real.rpow_nonneg hx0.le _)
    exact_mod_cast Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2
  have h3 : ((R:ℝ)^(-(1-θ)))^(l+1-i) = x⁻¹ * x^θ := by
    rw [hxR, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast (R:ℝ) (l+1-i),
      ← Real.rpow_neg hR0.le, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    congr 1; ring
  calc _ ≤ (s.r i)⁻¹ * ((c.boxes depth l).card * ((R + 9) * s.r (l+1)) * x^θ) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hr i).le)
    _ = _ := by rw [h3, hx, inv_div]; ring

end Near

/-- The weight of a position in a plan is at most the majorant of the code. -/
theorem positionWeight_le {R J n A B e k w f H : ℕ} {c : S21.AddressCode R J n A B} {U θ : ℝ}
    (p : S22.IntegrationPlan n e k w f H) (hT : 0 < p.scales.T) (hR2 : 2 ≤ p.scales.R)
    (hθ : 0 ≤ θ) (hE : S21.Encodes c p.equalities.leaves p.scales U)
    (ht : ∀ a, (p.tests a).level ≤ p.equalities.leaves.depth (p.tests a).center) (i : Fin f) :
    p.positionWeight θ i ≤
      majorant c p.equalities.leaves.depth p.scales U θ (p.finest i) (p.forcedTime i) := by
  have hr : ∀ j, 0 < p.scales.r j := P404.r_pos hT hR2
  have hnn : ∀ l ∈ Finset.range (J+1), 0 ≤ (if p.finest i < l+1 ∧
      p.forcedTime i ∈ near c p.equalities.leaves.depth p.scales U l
      then (p.scales.r (p.finest i) / p.scales.r (l+1))^θ else 0) := fun l _ => by
    split_ifs
    · exact Real.rpow_nonneg (div_pos (hr _) (hr _)).le _
    · exact le_rfl
  have h1 : 1 ≤ majorant c p.equalities.leaves.depth p.scales U θ (p.finest i) (p.forcedTime i) :=
    le_add_of_nonneg_right (Finset.sum_nonneg hnn)
  unfold S22.IntegrationPlan.positionWeight
  refine csSup_le ⟨1, by simp⟩ ?_
  rintro x (hx | ⟨a, rfl⟩)
  · rw [Set.mem_singleton_iff.1 hx]; exact h1
  dsimp only
  split_ifs with hc
  swap
  · exact h1
  set l := (p.tests a).level with hl
  by_cases hf : p.finest i < l+1
  · have hlJ : l ∈ Finset.range (J+1) := by
      have h2 := (hE.2.2.1 (p.tests a).center).1
      exact Finset.mem_range.2 (Nat.lt_succ_of_le ((ht a).trans h2))
    have hn : p.forcedTime i ∈ near c p.equalities.leaves.depth p.scales U l := by
      refine mem_near hT hR2 hE (ht a) ?_
      have h3 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hc).1)
      have h4 := Int.ceil_le.1 h3.1
      have h5 := Int.le_floor.1 h3.2
      push_cast at h4 h5
      rw [abs_le]; constructor <;> linarith
    unfold majorant
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (Finset.single_le_sum hnn hlJ)
    rw [ite_eq_left ⟨hf, hn⟩]
  · refine le_trans (Real.rpow_le_one (div_pos (hr _) (hr _)).le ?_ hθ) h1
    rw [div_le_one (hr _)]
    unfold S21.Scales.r
    exact div_le_div_of_nonneg_left hT.le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p.scales.R)) (by omega))

end CriticalFK.P583
