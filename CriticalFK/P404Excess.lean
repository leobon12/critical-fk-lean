import CriticalFK.P404Nodes
import CriticalFK.P412Bridge

/-! Second part of L11.4, deterministic half: the box-minus-node excess of leaves
`G` which lie in the terminal boxes of `F`, for one fixed grid translation. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P404
open CriticalFK.S21

/-- The time `t` is within `r/R^4` of a division of the grid. -/
def Near (r : ℝ) (R : ℕ) (t U : ℝ) : Prop :=
  ∃ k : ℤ, |t - U - k * r| < r / (R : ℝ) ^ 4

/-- Regular nodes whose center is close to a division of the grid. -/
def split {n : ℕ} (F : Leaves n) (s : Scales) (j : ℕ) (U : ℝ) : Finset (Fin n) :=
  (F.nodes (s.r j) j).filter fun v =>
    ∃ c, F.center (s.r j) s.R j v = some c ∧ Near (s.r j) s.R (F.time c) U

/-- Entries whose terminal depth is less than five levels away. -/
def shallow {n : ℕ} (F : Leaves n) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e => j ≤ F.depth e ∧ F.depth e < j + 5

theorem box_nest (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U x y : ℝ) {j d : ℕ}
    (h : j ≤ d) (hxy : gridBox (s.r d) U x = gridBox (s.r d) U y) :
    gridBox (s.r j) U x = gridBox (s.r j) U y := by
  rw [P412.gridBox_nest_pow s hT hR U x h, P412.gridBox_nest_pow s hT hR U y h, hxy]

theorem box_bounds {r U t : ℝ} (hr : 0 < r) {k : ℤ} (h : gridBox r U t = k) :
    U + k * r ≤ t ∧ t < U + k * r + r := by
  have h1 := Int.floor_le ((t - U) / r)
  have h2 := Int.lt_floor_add_one ((t - U) / r)
  unfold gridBox at h
  rw [h, le_div_iff₀ hr] at h1
  rw [h, div_lt_iff₀ hr] at h2
  constructor <;> linarith

theorem boxes_eq {n : ℕ} (F G : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U : ℝ)
    (hd : G.depth = F.depth)
    (hb : ∀ e, gridBox (s.r (F.depth e)) U (G.time e) = gridBox (s.r (F.depth e)) U (F.time e))
    (j : ℕ) : G.boxes s U j = F.boxes s U j := by
  unfold Leaves.boxes Leaves.active
  rw [hd]
  refine Finset.image_congr fun e he => ?_
  have he' : j ≤ F.depth e := by simpa using he
  exact box_nest s hT hR U _ _ he' (hb e)

/-- Boxes which are not the first box of their node. -/
def later {n : ℕ} (G : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) : Finset ℤ :=
  (G.boxes s U j).filter fun k => ∃ e f, j ≤ G.depth e ∧ j ≤ G.depth f ∧
    gridBox (s.r j) U (G.time e) = k ∧ gridBox (s.r j) U (G.time f) < k ∧
    G.node (s.r j) e = G.node (s.r j) f

theorem m_le_later {n : ℕ} (G : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (j : ℕ) : G.m s U j ≤ (G.nodes (s.r j) j).card + (later G s U j).card := by
  obtain ⟨ν, hν⟩ := exists_boxNode G (r_pos hT hR j) U
  have h1 : (G.boxes s U j \ later G s U j).card ≤ ((G.nodes (s.r j) j).image some).card := by
    refine Finset.card_le_card_of_injOn ν ?_ ?_
    · intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hk).1
      rw [hν]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)
    · have key : ∀ k ∈ G.boxes s U j \ later G s U j, ∀ l ∈ G.boxes s U j \ later G s U j,
          ν k = ν l → ¬ k < l := by
        intro k hk l hl hkl hlt
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hk).1
        obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.1 hl
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl1
        rw [hν, hν, Option.some.injEq] at hkl
        refine hl2 (Finset.mem_filter.2 ⟨hl1, e, f, ?_, ?_, rfl, hlt, hkl.symm⟩)
        · simpa [Leaves.active] using he
        · simpa [Leaves.active] using hf
      intro k hk l hl hkl
      exact le_antisymm (not_lt.1 (key l hl k hk hkl.symm)) (not_lt.1 (key k hk l hl hkl))
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
  have h2 := Finset.card_le_card_sdiff_add_card (s := G.boxes s U j) (t := later G s U j)
  unfold Leaves.m
  omega

theorem mem_irr {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) (k : ℤ) :
    k ∈ F.irregularBoxes s U j ↔ ∃ e, j ≤ F.depth e ∧
      ¬ F.Regular (s.r j) s.R j (F.node (s.r j) e) ∧ gridBox (s.r j) U (F.time e) = k := by
  simp [Leaves.irregularBoxes, Leaves.active, and_assoc]

theorem near_unique {r : ℝ} (hr : 0 < r) {R : ℕ} (hR : 2 ≤ R) {x : ℝ} {k l : ℤ}
    (h1 : |x - k * r| < r / (R : ℝ) ^ 4) (h2 : |x - l * r| < r / (R : ℝ) ^ 4) : k = l := by
  have h := (small_radius hr hR).2
  rw [abs_lt] at h1 h2
  have h3 : ((k : ℝ) - l) * r < 1 * r := by linarith
  have h4 : ((l : ℝ) - k) * r < 1 * r := by linarith
  have h5 := lt_of_mul_lt_mul_right h3 hr.le
  have h6 := lt_of_mul_lt_mul_right h4 hr.le
  have h7 : k - l < 1 := by exact_mod_cast h5
  have h8 : l - k < 1 := by exact_mod_cast h6
  omega

theorem deep_radius {s : Scales} (hT : 0 < s.T) (hR : 2 ≤ s.R) {j d : ℕ} (h : j + 5 ≤ d) :
    s.r d ≤ s.r j / (s.R : ℝ) ^ 4 := by
  have h1 : (1 : ℝ) ≤ s.R := by exact_mod_cast (by omega : 1 ≤ s.R)
  unfold Scales.r
  rw [div_div, ← pow_add]
  exact div_le_div_of_nonneg_left hT.le (by positivity) (pow_le_pow_right₀ h1 (by omega))

theorem later_bound {n : ℕ} (F G : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U : ℝ)
    (hd : G.depth = F.depth)
    (hb : ∀ e, gridBox (s.r (F.depth e)) U (G.time e) = gridBox (s.r (F.depth e)) U (F.time e))
    (j : ℕ) : (later G s U j).card ≤ (G.irregularBoxes s U j).card +
      (F.irregularBoxes s U j).card + 2 * (shallow F j).card + (split F s j U).card := by
  have hr := r_pos hT hR j
  obtain ⟨hρ0, hρ⟩ := small_radius hr hR
  set β : Fin n → ℤ := fun e => gridBox (s.r j) U (F.time e) with hβ
  let φ : Fin n → ℤ := fun v => if h : ∃ k : ℤ, ∃ c, F.center (s.r j) s.R j v = some c ∧
    |(F.time c : ℝ) - U - k * s.r j| < s.r j / (s.R : ℝ) ^ 4 then h.choose else 0
  have hφ : ∀ (v c : Fin n) (k : ℤ), F.center (s.r j) s.R j v = some c →
      |(F.time c : ℝ) - U - k * s.r j| < s.r j / (s.R : ℝ) ^ 4 → φ v = k := by
    intro v c k hc hk
    have h : ∃ k : ℤ, ∃ c, F.center (s.r j) s.R j v = some c ∧
      |(F.time c : ℝ) - U - k * s.r j| < s.r j / (s.R : ℝ) ^ 4 := ⟨k, c, hc, hk⟩
    obtain ⟨c', hc', hk'⟩ := h.choose_spec
    have e1 : φ v = h.choose := by simp only [φ, h, dite_eq_left]
    rw [hc, Option.some.injEq] at hc'
    subst hc'
    rw [e1]
    exact near_unique hr hR hk' hk
  have hsub : later G s U j ⊆ G.irregularBoxes s U j ∪ F.irregularBoxes s U j ∪
      ((shallow F j).image β ∪ (shallow F j).image fun e => β e + 1) ∪
      (split F s j U).image φ := by
    intro k hk
    obtain ⟨_, e, f, he, hf, hek, hfk, hef⟩ := Finset.mem_filter.1 hk
    simp only [Finset.mem_union]
    by_cases hG : G.Regular (s.r j) s.R j (G.node (s.r j) e)
    swap
    · exact .inl (.inl (.inl ((mem_irr G s U j k).2 ⟨e, he, hG, hek⟩)))
    obtain ⟨c, hc1, hc2⟩ := hG
    have h1 := abs_lt.1 ((regular_block G hr hR hc2 e).1 hc1.symm)
    have h2 := abs_lt.1 ((regular_block G hr hR hc2 f).1 (hef.symm.trans hc1.symm))
    have h3 := box_bounds hr hek
    have h4 := box_bounds hr (rfl : gridBox (s.r j) U (G.time f) = _)
    have hfk1 : gridBox (s.r j) U (G.time f) = k - 1 := by
      have h5 : ((k : ℝ) - gridBox (s.r j) U (G.time f)) * s.r j < 2 * s.r j := by linarith
      have h6 := lt_of_mul_lt_mul_right h5 hr.le
      have h7 : k - gridBox (s.r j) U (G.time f) < 2 := by exact_mod_cast h6
      omega
    rw [hd] at he hf
    have be : gridBox (s.r j) U (F.time e) = k :=
      (box_nest s hT hR U _ _ he (hb e)).symm.trans hek
    have bf : gridBox (s.r j) U (F.time f) = k - 1 :=
      (box_nest s hT hR U _ _ hf (hb f)).symm.trans hfk1
    by_cases de : F.depth e < j + 5
    · refine .inl (.inr (.inl (Finset.mem_image.2 ⟨e, ?_, be⟩)))
      simp [shallow, he, de]
    by_cases df : F.depth f < j + 5
    · refine .inl (.inr (.inr (Finset.mem_image.2 ⟨f, ?_, ?_⟩)))
      · simp [shallow, hf, df]
      · simp only [hβ, bf]; ring
    have ce := abs_lt.1 ((box_close (r_pos hT hR _) (hb e)).trans_le
      (deep_radius hT hR (not_lt.1 de)))
    have cf := abs_lt.1 ((box_close (r_pos hT hR _) (hb f)).trans_le
      (deep_radius hT hR (not_lt.1 df)))
    have hn : F.node (s.r j) e = F.node (s.r j) f := by
      refine node_of_close F _ e f (abs_le.2 ⟨?_, ?_⟩) <;> linarith
    by_cases hF : F.Regular (s.r j) s.R j (F.node (s.r j) e)
    swap
    · exact .inl (.inl (.inr ((mem_irr F s U j k).2 ⟨e, he, hF, be⟩)))
    obtain ⟨c', hc', hc1', hc2'⟩ := center_spec F _ _ _ _ hF
    have g1 := abs_lt.1 ((regular_block F hr hR hc2' e).1 hc1'.symm)
    have g2 := abs_lt.1 ((regular_block F hr hR hc2' f).1 (hn.symm.trans hc1'.symm))
    have g3 := box_bounds hr be
    have g4 := box_bounds hr bf
    push_cast at g4
    have hnear : |(F.time c' : ℝ) - U - k * s.r j| < s.r j / (s.R : ℝ) ^ 4 := by
      rw [abs_lt]; constructor <;> linarith
    refine .inr (Finset.mem_image.2 ⟨F.node (s.r j) e, ?_, hφ _ c' k hc' hnear⟩)
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ?_, c', hc', k, hnear⟩
    simpa [Leaves.active] using he
  have a1 := Finset.card_le_card hsub
  have a2 := Finset.card_union_le (G.irregularBoxes s U j ∪ F.irregularBoxes s U j ∪
      ((shallow F j).image β ∪ (shallow F j).image fun e => β e + 1)) ((split F s j U).image φ)
  have a3 := Finset.card_union_le (G.irregularBoxes s U j ∪ F.irregularBoxes s U j)
      ((shallow F j).image β ∪ (shallow F j).image fun e => β e + 1)
  have a4 := Finset.card_union_le (G.irregularBoxes s U j) (F.irregularBoxes s U j)
  have a5 := Finset.card_union_le ((shallow F j).image β) ((shallow F j).image fun e => β e + 1)
  have a6 := Finset.card_image_le (s := shallow F j) (f := β)
  have a7 := Finset.card_image_le (s := shallow F j) (f := fun e => β e + 1)
  have a8 := Finset.card_image_le (s := split F s j U) (f := φ)
  omega

theorem shallow_sum {n : ℕ} (F : Leaves n) (N : ℕ) :
    ∑ j ∈ Finset.range N, (shallow F j).card ≤ 5 * n := by
  simp only [shallow, Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _e : Fin n, 5 := Finset.sum_le_sum fun e _ => by
        rw [← Finset.card_filter]
        calc _ ≤ (Finset.Icc (F.depth e - 4) (F.depth e)).card :=
              Finset.card_le_card fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
          _ ≤ 5 := by rw [Nat.card_Icc]; omega
    _ = _ := by simp [mul_comm]

/-- The representative stays in the terminal box, between the box start and the leaf. -/
theorem representative_mem (X : ℤ → Fin 2 → ℤ) {a q : ℤ} (h : a ≤ q) (P : ℝ) :
    a ≤ representative X a q P ∧ representative X a q P ≤ q := by
  unfold representative
  dsimp only
  split_ifs with hS
  · obtain ⟨k, hk, he⟩ := Finset.mem_image.1 (Finset.max'_mem _ hS)
    rw [← he]
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
    omega
  · exact ⟨le_rfl, h⟩

theorem representative_box {n : ℕ} (F : Leaves n) (replace : Fin n → Bool)
    (X : ℤ → Fin 2 → ℤ) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U : ℝ) (e : Fin n)
    (h0 : 0 ≤ F.time e) :
    gridBox (s.r (F.depth e)) U ((representativeLeaves F replace X s U).time e) =
      gridBox (s.r (F.depth e)) U (F.time e) := by
  have hr := r_pos hT hR (F.depth e)
  unfold representativeLeaves
  dsimp only
  split_ifs with hrep
  · obtain ⟨h1, h2⟩ := box_bounds hr (rfl : gridBox (s.r (F.depth e)) U (F.time e) = _)
    have ha : max 0 ⌈U + gridBox (s.r (F.depth e)) U (F.time e) * s.r (F.depth e)⌉ ≤ F.time e :=
      max_le h0 (Int.ceil_le.2 h1)
    obtain ⟨h3, h4⟩ := representative_mem X ha (s.P (F.depth e))
    have h5 : U + gridBox (s.r (F.depth e)) U (F.time e) * s.r (F.depth e) ≤
        (representative X (max 0 ⌈U + gridBox (s.r (F.depth e)) U (F.time e) *
          s.r (F.depth e)⌉) (F.time e) (s.P (F.depth e)) : ℝ) :=
      Int.ceil_le.1 ((le_max_right _ _).trans h3)
    have h6 : (representative X (max 0 ⌈U + gridBox (s.r (F.depth e)) U (F.time e) *
          s.r (F.depth e)⌉) (F.time e) (s.P (F.depth e)) : ℝ) ≤ F.time e := by exact_mod_cast h4
    rw [gridBox, Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> linarith
  · rfl

end CriticalFK.P404
