import CriticalFK.P1956Step
import CriticalFK.P1406Walk

/-! P1985: the least (or greatest) value of one side of the free walk over a macroscopic time is rarely taken during a short time at the
beginning. Recursion: cut the word at an intermediate time; with a fixed probability the second part falls far below all of the first part. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1985
open P33 P1956

/-- Side a of the walk after j steps. -/
def pos {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) (j : ℕ) : ℝ := if a = 0 then (S08.wordVector v j).1 else (S08.wordVector v j).2

/-- Coordinate of an end point. -/
def cor (z : ℤ × ℤ) (a : Fin 2) : ℝ := if a = 0 then (z.1 : ℝ) else z.2

theorem pos_zero {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) : pos v a 0 = 0 := by simp [pos, S08.wordVector]

theorem pos_end {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) : pos v a n = cor (S12.integerEndpoint v) a := by
  unfold pos cor; rw [wordVector_end]

theorem abs_pos_le {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) (j : ℕ) : |pos v a j| ≤ ‖S08.wordVector v j‖ := by
  unfold pos; rw [Prod.norm_def]; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem vector_append_left {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove) {j : ℕ} (hj : j ≤ m) :
    S08.wordVector (Fin.append u v) j = S08.wordVector u j := by
  unfold S08.wordVector
  rw [Fin.sum_univ_add]
  have : ∀ i : Fin r, ¬ m + i.val < j := fun i => by omega
  simp [this]

theorem vector_append_right {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove) (j : ℕ) :
    S08.wordVector (Fin.append u v) (m + j) = S08.wordVector u m + S08.wordVector v j := by
  unfold S08.wordVector
  rw [Fin.sum_univ_add]
  have : ∀ i : Fin m, i.val < m + j := fun i => by omega
  simp [this]

theorem pos_append_left {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove) (a : Fin 2) {j : ℕ} (hj : j ≤ m) :
    pos (Fin.append u v) a j = pos u a j := by unfold pos; rw [vector_append_left u v hj]

theorem pos_append_right {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove) (a : Fin 2) (j : ℕ) :
    pos (Fin.append u v) a (m + j) = pos u a m + pos v a j := by
  unfold pos; rw [vector_append_right u v j]; split_ifs <;> rfl

theorem append_apply (m r : ℕ) (A : Set (Fin (m + r) → S08.RawMove)) :
    words (m + r) A = ((words m).prod (words r)) {p | Fin.append p.1 p.2 ∈ A} := by
  change wordLaw rawWeight (m + r) A = _
  rw [← word_append tail, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  rfl

/-- First part outside. -/
theorem split_first {m r : ℕ} (A : Set (Fin (m + r) → S08.RawMove)) (U : Set (Fin m → S08.RawMove)) {q : ℝ≥0∞}
    (h0 : ∀ u v, Fin.append u v ∈ A → u ∈ U) (h : ∀ u ∈ U, words r {v | Fin.append u v ∈ A} ≤ q) : words (m + r) A ≤ q * words m U := by
  rw [append_apply, Measure.prod_apply (Set.to_countable _).measurableSet, ← lintegral_indicator_const (Set.to_countable U).measurableSet]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ U
  · rw [indicator_of_mem hu]; exact h u hu
  · have : Prod.mk u ⁻¹' {p : (Fin m → S08.RawMove) × (Fin r → S08.RawMove) | Fin.append p.1 p.2 ∈ A} = ∅ := by
      ext v; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun hv => hu (h0 u v hv)
    rw [this, measure_empty]; exact zero_le

/-- Second part outside. -/
theorem split_second {m r : ℕ} (A : Set (Fin (m + r) → S08.RawMove)) (V : Set (Fin r → S08.RawMove)) {q : ℝ≥0∞}
    (h0 : ∀ u v, Fin.append u v ∈ A → v ∈ V) (h : ∀ v ∈ V, words m {u | Fin.append u v ∈ A} ≤ q) : words (m + r) A ≤ q * words r V := by
  rw [append_apply, Measure.prod_apply_symm (Set.to_countable _).measurableSet, ← lintegral_indicator_const (Set.to_countable V).measurableSet]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ V
  · rw [indicator_of_mem hv]; exact h v hv
  · have : (fun u => (u, v)) ⁻¹' {p : (Fin m → S08.RawMove) × (Fin r → S08.RawMove) | Fin.append p.1 p.2 ∈ A} = ∅ := by
      ext u; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun hu => hv (h0 u v hu)
    rw [this, measure_empty]; exact zero_le

/-- The clock at a smaller scale. -/
theorem clock_scale {s P : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hP : 1 / s ^ 2 < P) (h1 : 1 < s * P) :
    s * F05.peelingTime P ≤ F05.peelingTime (s * P) ∧ F05.peelingTime (s * P) ≤ 2 * (s * F05.peelingTime P) := by
  have hP0 : 0 < P := lt_trans (by positivity) hP
  have hle : s * P ≤ P := mul_le_of_le_one_left hP0.le hs1
  have l1 := Real.log_pos h1
  have l2 : Real.log (s * P) ≤ Real.log P := Real.log_le_log (by positivity) hle
  have l3 : Real.log P ≤ 2 * Real.log (s * P) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log hP0 ?_
    rw [div_lt_iff₀ (by positivity)] at hP
    norm_num
    nlinarith
  have l4 : 0 < Real.log P := l1.trans_le l2
  unfold F05.peelingTime
  constructor
  · rw [show s * (Real.pi ^ 2 / 2 * P / Real.log P) = Real.pi ^ 2 / 2 * (s * P) / Real.log P by ring]
    exact div_le_div_of_nonneg_left (by positivity) l1 l2
  · rw [show 2 * (s * (Real.pi ^ 2 / 2 * P / Real.log P)) = Real.pi ^ 2 / 2 * (s * P) / (Real.log P / 2) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **The walk falls** (or rises) by about its natural size with a probability which does not depend on the time. -/
theorem falls : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, s / 2 ≤ duration P n → duration P n ≤ 2 * s →
    ∀ (a : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) → ENNReal.ofReal c ≤ words n {v | σ * pos v a n < -(s * P)} := by
  have hK : IsCompact (Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c, Q₀, hc, H⟩ := joint_mass_ge tail (a := 1 / 4) (A := 3) (by norm_num) (by norm_num) hK
  refine ⟨c / 2, by positivity, fun s hs hs1 => ⟨max (Q₀ / s) (max (1 / s ^ 2 + 1) (4 / s)), fun P hP h1 n hn hn' a σ hσ => ?_⟩⟩
  have hP0 : 0 < P := by linarith
  have e1 : Q₀ ≤ s * P := by have := (le_max_left _ _).trans hP; rw [div_le_iff₀ hs] at this; linarith
  have e2 : 1 / s ^ 2 < P := by have := (le_max_left _ _).trans ((le_max_right _ _).trans hP); linarith
  have e3 : 4 ≤ s * P := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hP); rw [div_le_iff₀ hs] at this; linarith
  obtain ⟨t1, t2⟩ := clock_scale hs hs1 e2 (by linarith)
  have hT := P1298.peelingTime_pos h1
  have hT' := P1298.peelingTime_pos (show 1 < s * P by linarith)
  unfold duration at hn hn'
  rw [le_div_iff₀ hT] at hn
  rw [div_le_iff₀ hT] at hn'
  have hd : duration (s * P) n ∈ Icc (1 / 4 : ℝ) 3 := by
    unfold duration
    rw [mem_Icc, le_div_iff₀ hT', div_le_iff₀ hT']
    constructor <;> nlinarith
  set Q := s * P with hQ
  have hQ0 : 0 < Q := by linarith
  let g : ℤ × ℤ → ℤ × ℤ := fun x => if a = 0 then (-σ * x.1, x.2) else (x.2, -σ * x.1)
  have hσ0 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hg : Function.Injective g := by
    intro x y h
    have hs0 : -σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [g] at h
    split_ifs at h <;> rw [Prod.mk.injEq] at h
    · exact Prod.ext (mul_left_cancel₀ hs0 h.1) h.2
    · exact Prod.ext (mul_left_cancel₀ hs0 h.2) h.1
  let S : Finset (ℤ × ℤ) := (Finset.Ioc ⌈Q⌉ ⌊2 * Q⌋ ×ˢ Finset.Icc 0 ⌊Q⌋).image g
  have hσr : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hS : ∀ z ∈ S, σ * cor z a < -Q ∧ c / Q ^ 2 ≤ endMass rawWeight n z := by
    intro z hz
    obtain ⟨⟨x, y⟩, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hx
    obtain ⟨x1, x2⟩ := Finset.mem_Ioc.1 hx
    obtain ⟨y1, y2⟩ := Finset.mem_Icc.1 hy
    dsimp only at x1 x2 y1 y2
    have x1 : Q < x := (Int.le_ceil Q).trans_lt (by exact_mod_cast x1)
    have x2 : (x:ℝ) ≤ 2 * Q := Int.le_floor.1 x2
    have y2 : (y:ℝ) ≤ Q := Int.le_floor.1 y2
    have y1 : (0:ℝ) ≤ y := by exact_mod_cast y1
    have b1 : |((-σ * x : ℤ) : ℝ) / Q| ≤ 2 := by
      push_cast; rw [abs_div, abs_mul, abs_neg, hσr, one_mul, abs_of_pos hQ0, abs_of_pos (by linarith), div_le_iff₀ hQ0]; exact x2
    have b2 : |(y : ℝ) / Q| ≤ 2 := by
      rw [abs_div, abs_of_pos hQ0, abs_of_nonneg y1, div_le_iff₀ hQ0]; linarith
    refine ⟨?_, H Q e1 (by linarith) n hd _ ?_⟩
    · have hs2 : (σ:ℝ) * σ = 1 := by exact_mod_cast hσ0
      have : (σ:ℝ) * cor (g (x, y)) a = -(x:ℝ) := by
        simp only [g, cor]; split_ifs <;> push_cast <;> linear_combination -(x:ℝ) * hs2
      rw [this]; linarith
    · have b1' := abs_le.1 b1
      have b2' := abs_le.1 b2
      simp only [g, S12.scaledEndpoint]
      split_ifs
      · exact ⟨⟨b1'.1, b1'.2⟩, ⟨b2'.1, b2'.2⟩⟩
      · exact ⟨⟨b2'.1, b2'.2⟩, ⟨b1'.1, b1'.2⟩⟩
  have hcard : Q ^ 2 / 2 ≤ (S.card : ℝ) := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_product, Int.card_Ioc, Int.card_Icc]
    have c1 : Q / 2 ≤ ((⌊2 * Q⌋ - ⌈Q⌉).toNat : ℝ) := by
      have : ((⌊2 * Q⌋ - ⌈Q⌉ : ℤ) : ℝ) ≤ ((⌊2 * Q⌋ - ⌈Q⌉).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
      push_cast at this
      linarith [Int.lt_floor_add_one (2 * Q), Int.ceil_lt_add_one Q]
    have c2 : Q ≤ ((⌊Q⌋ + 1 - 0).toNat : ℝ) := by
      have : ((⌊Q⌋ + 1 - 0 : ℤ) : ℝ) ≤ ((⌊Q⌋ + 1 - 0).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
      push_cast at this
      linarith [Int.lt_floor_add_one Q]
    push_cast
    calc Q ^ 2 / 2 = Q / 2 * Q := by ring
      _ ≤ _ := by gcongr
  have hdis : words n (⋃ z ∈ S, {v | S12.integerEndpoint v = z}) = ∑ z ∈ S, words n {v | S12.integerEndpoint v = z} :=
    measure_biUnion_finset (fun x _ y _ hxy => by
      rw [Function.onFun, Set.disjoint_left]; intro v h2 h3; exact hxy (h2.symm.trans h3)) fun _ _ => (Set.to_countable _).measurableSet
  calc ENNReal.ofReal (c / 2) ≤ ∑ z ∈ S, ENNReal.ofReal (c / Q ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c / 2 = Q ^ 2 / 2 * (c / Q ^ 2) := by field_simp
          _ ≤ _ := by gcongr
    _ ≤ ∑ z ∈ S, words n {v | S12.integerEndpoint v = z} := Finset.sum_le_sum fun z hz => by
        change _ ≤ wordLaw rawWeight n _
        rw [← ofReal_endMass tail]; exact ENNReal.ofReal_le_ofReal (hS z hz).2
    _ = _ := hdis.symm
    _ ≤ _ := by
        refine measure_mono fun v hv => ?_
        obtain ⟨z, hz, hv⟩ := mem_iUnion₂.1 hv
        have hv : S12.integerEndpoint v = z := hv
        change (σ:ℝ) * pos v a n < _
        rw [pos_end, hv]; exact (hS z hz).1

/-- The least value of σ · side a over all n steps is taken during the first k steps. -/
def Early (n k : ℕ) (a : Fin 2) (σ : ℤ) : Set (Fin n → S08.RawMove) := {v | ∃ j ≤ k, ∀ i ≤ n, σ * pos v a j ≤ σ * pos v a i}

/-- One step of the recursion. -/
theorem early_step {m r k : ℕ} (hk : k ≤ m) (a : Fin 2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} {q : ℝ≥0∞}
    (h : words r {v | -(2 * x) ≤ σ * pos v a r} ≤ q) :
    words (m + r) (Early (m + r) k a σ) ≤ q * words m (Early m k a σ) + words m {v | ∃ j ≤ m, x < ‖S08.wordVector v j‖} := by
  have hσr : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let B : Set (Fin m → S08.RawMove) := {v | ∃ j ≤ m, x < ‖S08.wordVector v j‖}
  let A₁ : Set (Fin (m + r) → S08.RawMove) := {v | ∃ u w, v = Fin.append u w ∧ u ∈ Early m k a σ ∧ u ∉ B ∧ -(2 * x) ≤ σ * pos w a r}
  let A₂ : Set (Fin (m + r) → S08.RawMove) := {v | ∃ u w, v = Fin.append u w ∧ u ∈ B}
  have inj : ∀ {u u' : Fin m → S08.RawMove} {w w' : Fin r → S08.RawMove}, Fin.append u w = Fin.append u' w' → u = u' ∧ w = w' := by
    intro u u' w w' h
    constructor
    · funext i; simpa using congrFun h (Fin.castAdd r i)
    · funext i; simpa using congrFun h (Fin.natAdd m i)
  have hsub : Early (m + r) k a σ ⊆ A₁ ∪ A₂ := by
    intro v hv
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Fin.append u w := ⟨fun i => v (Fin.castAdd r i), fun i => v (Fin.natAdd m i), Fin.append_castAdd_natAdd.symm⟩
    by_cases hu : u ∈ B
    · exact Or.inr ⟨u, w, rfl, hu⟩
    obtain ⟨j, hj, h2⟩ := hv
    rw [pos_append_left u w a (hj.trans hk)] at h2
    refine Or.inl ⟨u, w, rfl, ⟨j, hj, fun i hi => ?_⟩, hu, ?_⟩
    · have := h2 i (by omega); rwa [pos_append_left u w a hi] at this
    · have h3 := h2 (m + r) le_rfl
      rw [pos_append_right] at h3
      have b : ∀ i ≤ m, |(σ:ℝ) * pos u a i| ≤ x := fun i hi => by
        rw [abs_mul, hσr, one_mul]
        refine (abs_pos_le u a i).trans (not_lt.1 fun h => hu ⟨i, hi, h⟩)
      have b1 := abs_le.1 (b j (hj.trans hk))
      have b2 := abs_le.1 (b m le_rfl)
      rw [mul_add] at h3
      linarith [b1.1, b2.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine split_first A₁ _ (fun u w h => ?_) fun u _ => ?_
    · obtain ⟨u', w', e, h1, -⟩ := h
      rw [(inj e).1]; exact h1
    · refine (measure_mono fun w hw => ?_).trans h
      obtain ⟨u', w', e, -, -, h1⟩ := hw
      rw [(inj e).2]; exact h1
  · refine (split_first A₂ B (q := 1) (fun u w h => ?_) fun u _ => ?_).trans (by rw [one_mul])
    · obtain ⟨u', w', e, h1⟩ := h
      rw [(inj e).1]; exact h1
    · have := words_probability r; exact prob_le_one

theorem early_iterate {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (H : ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, s / 2 ≤ duration P n → duration P n ≤ 2 * s →
    ∀ (a : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) → ENNReal.ofReal c ≤ words n {v | σ * pos v a n < -(s * P)}) (m : ℕ) :
    ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ θ P₀ : ℝ, 0 < θ ∧ ∀ P ≥ P₀, 1 < P → ∀ n k : ℕ, s ≤ duration P n → duration P n ≤ 2 * s →
      duration P k ≤ θ → ∀ (a : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) → words n (Early n k a σ) ≤ ENNReal.ofReal ((1 - c) ^ m + η) := by
  induction m with
  | zero =>
    refine fun η hη s hs _ => ⟨1, 0, one_pos, fun P _ _ n k _ _ _ a σ _ => ?_⟩
    have := words_probability n
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by simp [hη.le])
  | succ m ih =>
    intro η hη s hs hs1
    obtain ⟨P₁, H1⟩ := H s hs hs1
    obtain ⟨δ, P₂, hδ, H2⟩ := P33.walk_short_oscillation tail (ε := s / 2) (η := η / 2) (by positivity) (by positivity)
    let s' := min (s / 4) (δ / 2)
    have hs' : 0 < s' := by positivity
    have hs1' : s' ≤ s / 4 := min_le_left _ _
    have hs2' : s' ≤ δ / 2 := min_le_right _ _
    obtain ⟨θ, P₃, hθ, H3⟩ := ih (η / 2) (by positivity) s' hs' (by linarith)
    obtain ⟨P₄, H4⟩ := eventually_atTop.1 (P33.tendsto_peelingTime.eventually_ge_atTop (1 / s'))
    refine ⟨min θ s', max (max P₁ P₂) (max P₃ P₄), by positivity, fun P hP h1 n k hn hn' hk a σ hσ => ?_⟩
    have g1 := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
    have g2 := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
    have g3 := (le_max_left _ _).trans ((le_max_right _ _).trans hP)
    have g4 := H4 P ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
    have hT := P1298.peelingTime_pos h1
    set T := F05.peelingTime P
    rw [div_le_iff₀ hs'] at g4
    let M := ⌈s' * T⌉₊
    have m1 : s' * T ≤ M := Nat.le_ceil _
    have m2 : (M : ℝ) < s' * T + 1 := Nat.ceil_lt_add_one (by positivity)
    have d1 : s' ≤ duration P M := (le_div_iff₀ hT).2 m1
    have d2 : duration P M ≤ 2 * s' := (div_le_iff₀ hT).2 (by linarith)
    have hkM : k ≤ M := by
      have : (k:ℝ) ≤ s' * T := (div_le_iff₀ hT).1 (hk.trans (min_le_right _ _))
      exact_mod_cast this.trans m1
    have hn1 : s * T ≤ n := (le_div_iff₀ hT).1 hn
    have hn2 : (n:ℝ) ≤ 2 * s * T := (div_le_iff₀ hT).1 hn'
    have hM2 : (M:ℝ) ≤ s / 2 * T := by nlinarith
    have hMn : M ≤ n := by
      have : (M:ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hMn
    push_cast at hn1 hn2
    have r1 : s / 2 ≤ duration P r := (le_div_iff₀ hT).2 (by linarith)
    have r2 : duration P r ≤ 2 * s := (div_le_iff₀ hT).2 (by linarith [M.cast_nonneg (α := ℝ)])
    have hfall : words r {v | -(2 * (s / 2 * P)) ≤ σ * pos v a r} ≤ ENNReal.ofReal (1 - c) := by
      have := words_probability r
      have h5 := H1 P g1 h1 r r1 r2 a σ hσ
      have e : {v : Fin r → S08.RawMove | -(2 * (s / 2 * P)) ≤ σ * pos v a r} = {v | σ * pos v a r < -(s * P)}ᶜ := by
        ext v; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]; rw [show 2 * (s / 2 * P) = s * P by ring]
      rw [e, prob_compl_eq_one_sub (Set.to_countable _).measurableSet, ENNReal.ofReal_sub _ hc.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left h5 _
    refine (early_step hkM a hσ hfall).trans ((add_le_add (mul_le_mul_right (H3 P g3 h1 M k d1 d2 (hk.trans (min_le_left _ _)) a σ hσ) _)
      (H2 P g2 h1 M (by linarith)).le).trans ?_)
    have hc2 : 0 ≤ 1 - c := by linarith
    rw [← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_succ]; nlinarith

/-- **The extreme value of a side is not taken at the beginning.** -/
theorem early_small {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) : ∃ θ P₀ : ℝ, 0 < θ ∧ ∀ P ≥ P₀, 1 < P → ∀ n k : ℕ, s ≤ duration P n →
    duration P n ≤ 2 * s → duration P k ≤ θ → ∀ (a : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) → words n (Early n k a σ) ≤ ENNReal.ofReal ε := by
  obtain ⟨c, hc, H⟩ := falls
  let c' := min c (1 / 2)
  have hc' : 0 < c' := by positivity
  have h1 : c' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show 1 - c' < 1 by linarith)
  obtain ⟨θ, P₀, hθ, h⟩ := early_iterate hc' (by linarith) (fun s hs hs1 => by
    obtain ⟨P₀, h⟩ := H s hs hs1
    exact ⟨P₀, fun P hP hP1 n hn hn' a σ hσ => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h P hP hP1 n hn hn' a σ hσ)⟩) m (ε / 2)
    (half_pos hε) s hs hs1
  exact ⟨θ, P₀, hθ, fun P hP hP1 n k h1 h2 h3 a σ hσ => (h P hP hP1 n k h1 h2 h3 a σ hσ).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end CriticalFK.P1985
