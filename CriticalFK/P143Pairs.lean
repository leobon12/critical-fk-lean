import CriticalFK.P143Cells

/-! # P143, part 15. Records of two independent paths in the same cell -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP} {τ : ℝ≥0}

/-- What is used of the cells `C k` and of the grid events `D k`, for `k` in a window `W`. -/
structure Kind (μ : Measure SP) (n : ℕ) (W : Finset ℕ) (C D : ℕ → Set SP) : Prop where
  mC : ∀ k, MeasurableSet (C k)
  mD : ∀ k, MeasurableSet (D k)
  conv : ∀ J ⊆ W, μ (⋃ k ∈ J, C k) ≤ 2 * μ (⋃ k ∈ J, D k)
  renew : Renews μ D (stayP μ) 0 n
  prob : ∀ l, n + 1 ≤ l → μ (D l) ≤ stayP μ n

lemma kind_back (hμ : IsC μ) (hτ : 0 < τ) (n : ℕ) (W : Finset ℕ) :
    Kind μ n W (cell τ n) (backMin τ n) where
  mC := measurable_cell hμ n
  mD := measurable_backMin hμ n
  conv J _ := cells_le hμ n J
  renew := backMin_renews hμ hτ n n
  prob l hl := (backMin_prob hμ hτ (by omega)).le

/-- Cells of the path read backwards from the grid time `K`. -/
def fcell (τ : ℝ≥0) (n K k : ℕ) : Set SP := back (pt τ K) ⁻¹' cell τ n (K - k + 1)

lemma back_grid (hμ : IsC μ) (τ : ℝ≥0) (K : ℕ) : ∀ᵐ w ∂μ, ∀ j ≤ K,
    (back (pt τ K) w).val (pt τ j) = w.val (pt τ (K - j)) - w.val (pt τ K) := by
  filter_upwards [rev_grid hμ τ K] with w hw j hj
  rw [back, neg_val, hw j hj]
  ring

/-- The grid events for records seen from the right, with the index of the cell. -/
def fgrid (τ : ℝ≥0) (n k : ℕ) : Set SP := if k = 0 then ∅ else fwdMin τ n (k - 1)

lemma kind_fwd (hμ : IsC μ) (hτ : 0 < τ) (n K : ℕ) (W : Finset ℕ)
    (hW : ∀ k ∈ W, 1 ≤ k ∧ k + n ≤ K) :
    Kind μ n W (fcell τ n K) (fgrid τ n) where
  mC k := (back_preserving hμ _).measurable (measurable_cell hμ n _)
  mD k := by
    unfold fgrid
    split_ifs
    · exact MeasurableSet.empty
    · exact measurable_fwdMin hμ n _
  conv J hJ := by
    have hB := back_preserving hμ (pt τ K)
    have e1 : ⋃ k ∈ J, fcell τ n K k =
        back (pt τ K) ⁻¹' ⋃ k ∈ J.image (fun k => K - k + 1), cell τ n k := by
      ext w; simp [fcell]
    have hm1 : MeasurableSet (⋃ k ∈ J.image (fun k => K - k + 1), cell τ n k) :=
      Finset.measurableSet_biUnion _ fun k _ => measurable_cell hμ n k
    have hm2 : MeasurableSet (⋃ k ∈ J.image (fun k => K - k + 1), backMin τ n k) :=
      Finset.measurableSet_biUnion _ fun k _ => measurable_backMin hμ n k
    rw [e1, hB.measure_preimage hm1.nullMeasurableSet]
    refine (cells_le hμ n _).trans ?_
    rw [← hB.measure_preimage hm2.nullMeasurableSet]
    gcongr 2 * ?_
    apply measure_mono_ae
    filter_upwards [back_grid hμ τ K] with w hw hmem
    have hmem' : back (pt τ K) w ∈ ⋃ k ∈ J.image (fun k => K - k + 1), backMin τ n k := hmem
    simp only [mem_iUnion, Finset.mem_image, exists_prop] at hmem'
    obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := hmem'
    obtain ⟨h1, h2⟩ := hW k (hJ hk)
    refine mem_iUnion₂.2 ⟨k, hk, ?_⟩
    rw [fgrid, if_neg (by omega)]
    intro j hj
    have h3 := h j hj (by omega)
    rw [hw _ (by omega), hw _ (by omega)] at h3
    rw [show K - (K - k + 1) = k - 1 by omega, show K - (K - k + 1 - j) = k - 1 + j by omega] at h3
    linarith
  renew k r h0 h1 J hJ := by
    by_cases hk : k = 0
    · simp [fgrid, hk]
    · have h := fwdMin_renews hμ hτ n n (k - 1) r (Nat.zero_le _) h1
        ((J.filter (· ≠ 0)).image fun j => j - 1) (by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        have h2 := hJ i (Finset.mem_filter.1 hi).1
        have h3 := (Finset.mem_filter.1 hi).2
        omega)
      have e : ⋂ j ∈ (J.filter (· ≠ 0)).image (fun j => j - 1), (fwdMin τ n j)ᶜ =
          ⋂ j ∈ J, (fgrid τ n j)ᶜ := by
        rw [Finset.set_biInter_finset_image]
        ext w
        simp only [mem_iInter, Finset.mem_filter, fgrid]
        refine forall_congr' fun j => ?_
        by_cases hj : j = 0 <;> simp [hj]
      rw [e, show k - 1 + r = k + r - 1 by omega] at h
      rw [show fgrid τ n k = fwdMin τ n (k - 1) from if_neg hk,
        show fgrid τ n (k + r) = fwdMin τ n (k + r - 1) from if_neg (by omega)]
      exact h
  prob l hl := by
    rw [fgrid, if_neg (by omega)]
    exact (fwdMin_prob hμ hτ n _).le

lemma pair_conv (hμ : IsC μ) {n : ℕ} {W : Finset ℕ} {C D C' D' : ℕ → Set SP}
    (h : Kind μ n W C D) (h' : Kind μ n W C' D') :
    (μ.prod μ) (⋃ k ∈ W, C k ×ˢ C' k) ≤ 4 * (μ.prod μ) (⋃ k ∈ W, D k ×ˢ D' k) := by
  have := hμ.prob
  have m1 : MeasurableSet (⋃ k ∈ W, C k ×ˢ C' k) :=
    Finset.measurableSet_biUnion _ fun k _ => (h.mC k).prod (h'.mC k)
  have m2 : MeasurableSet (⋃ k ∈ W, C k ×ˢ D' k) :=
    Finset.measurableSet_biUnion _ fun k _ => (h.mC k).prod (h'.mD k)
  have m3 : MeasurableSet (⋃ k ∈ W, D k ×ˢ D' k) :=
    Finset.measurableSet_biUnion _ fun k _ => (h.mD k).prod (h'.mD k)
  have e1 : ∀ (B : ℕ → Set SP) (x : SP), Prod.mk x ⁻¹' (⋃ k ∈ W, C k ×ˢ B k) =
      ⋃ k ∈ W.filter (fun k => x ∈ C k), B k := by
    intro B x; ext y; simp only [mem_preimage, mem_iUnion, mem_prod, exists_prop, Finset.mem_filter]
    exact ⟨fun ⟨k, a, b, c⟩ => ⟨k, ⟨a, b⟩, c⟩, fun ⟨k, ⟨a, b⟩, c⟩ => ⟨k, a, b, c⟩⟩
  have e2 : ∀ (B : ℕ → Set SP) (y : SP), (fun x => (x, y)) ⁻¹' (⋃ k ∈ W, B k ×ˢ D' k) =
      ⋃ k ∈ W.filter (fun k => y ∈ D' k), B k := by
    intro B y; ext x; simp only [mem_preimage, mem_iUnion, mem_prod, exists_prop, Finset.mem_filter]
    exact ⟨fun ⟨k, a, b, c⟩ => ⟨k, ⟨a, c⟩, b⟩, fun ⟨k, ⟨a, c⟩, b⟩ => ⟨k, a, b, c⟩⟩
  have s1 : (μ.prod μ) (⋃ k ∈ W, C k ×ˢ C' k) ≤ 2 * (μ.prod μ) (⋃ k ∈ W, C k ×ˢ D' k) := by
    rw [Measure.prod_apply m1, Measure.prod_apply m2,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left m2)]
    apply lintegral_mono
    intro x
    beta_reduce
    rw [e1, e1]
    exact h'.conv _ (Finset.filter_subset _ _)
  have s2 : (μ.prod μ) (⋃ k ∈ W, C k ×ˢ D' k) ≤ 2 * (μ.prod μ) (⋃ k ∈ W, D k ×ˢ D' k) := by
    rw [Measure.prod_apply_symm m2, Measure.prod_apply_symm m3,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right m3)]
    apply lintegral_mono
    intro y
    beta_reduce
    rw [e2, e2]
    exact h.conv _ (Finset.filter_subset _ _)
  calc _ ≤ 2 * (2 * (μ.prod μ) (⋃ k ∈ W, D k ×ˢ D' k)) := s1.trans (mul_le_mul_right s2 2)
    _ = _ := by rw [← mul_assoc]; norm_num

/-- The window of cells in `[A d, (A+1) d)` for the mesh `d / (n+1)`. -/
def win (A n : ℕ) : Finset ℕ := Finset.Ico (A * (n + 1) + 1) (A * (n + 1) + 1 + (n + 1))

theorem common_cells_null (hμ : IsC μ) {A : ℕ} (hA : 1 ≤ A) {C D C' D' : ℕ → ℕ → Set SP}
    (h : ∀ n, Kind μ n (win A n) (C n) (D n)) (h' : ∀ n, Kind μ n (win A n) (C' n) (D' n)) :
    (μ.prod μ) (⋂ n : ℕ, ⋃ k ∈ win A n, C n k ×ˢ C' n k) = 0 := by
  have := hμ.prob
  set Z := ⋂ n : ℕ, ⋃ k ∈ win A n, C n k ×ˢ C' n k with hZ
  let u : ℕ → ℝ≥0∞ := stayP μ
  have hut : ∀ n, u n ≠ ⊤ := fun n => measure_ne_top _ _
  have h0 : ∀ n, (μ.prod μ) Z ≤ 4 * (μ.prod μ) (⋃ k ∈ win A n, D n k ×ˢ D' n k) := fun n =>
    (measure_mono (iInter_subset _ n)).trans (pair_conv hμ (h n) (h' n))
  have hl : ∀ n l, A * (n + 1) + 1 ≤ l → μ (D n l) * μ (D' n l) ≤ u n * u n := by
    intro n l hl
    have : n + 1 ≤ A * (n + 1) := Nat.le_mul_of_pos_left _ hA
    exact mul_le_mul' ((h n).prob l (by omega)) ((h' n).prob l (by omega))
  have b1 : ∀ n, 1 ≤ n → (μ.prod μ) Z ≤ ((12 * n : ℕ) : ℝ≥0∞) * (u n * u n) := by
    intro n hn
    calc _ ≤ 4 * ∑ k ∈ win A n, u n * u n := by
          refine (h0 n).trans (mul_le_mul_right ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun k hk => ?_)) 4)
          rw [Measure.prod_prod]
          exact hl n k (Finset.mem_Ico.1 hk).1
      _ = ((4 * (n + 1) : ℕ) : ℝ≥0∞) * (u n * u n) := by
          rw [Finset.sum_const, win, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, ← mul_assoc]
          push_cast; ring
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast (by omega : 4 * (n + 1) ≤ 12 * n)) _
  have b2 : ∀ n, 1 ≤ n → (∑ r ∈ Finset.Icc 0 n, u r * u r) * (μ.prod μ) Z ≤
      ((12 * n : ℕ) : ℝ≥0∞) * (u n * u n) := by
    intro n hn
    have h1 := second_moment (h n).mD (h' n).mD (h n).renew (h' n).renew (A * (n + 1) + 1) (n + 1)
    have h2 : (∑ l ∈ Finset.range (A * (n + 1) + 1 + (n + 1) + n),
        if A * (n + 1) + 1 ≤ l then μ (D n l) * μ (D' n l) else 0) ≤
        ((2 * n + 1 : ℕ) : ℝ≥0∞) * (u n * u n) := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ l ∈ (Finset.range (A * (n + 1) + 1 + (n + 1) + n)).filter
              (fun l => A * (n + 1) + 1 ≤ l), u n * u n :=
            Finset.sum_le_sum fun l hl' => hl n l (Finset.mem_filter.1 hl').2
        _ = _ := by
            have e : (Finset.range (A * (n + 1) + 1 + (n + 1) + n)).filter
                (fun l => A * (n + 1) + 1 ≤ l) =
                Finset.Ico (A * (n + 1) + 1) (A * (n + 1) + 1 + (n + 1) + n) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
            rw [e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            congr 2
            omega
    calc _ ≤ (∑ r ∈ Finset.Icc 0 n, u r * u r) *
          (4 * (μ.prod μ) (⋃ k ∈ win A n, D n k ×ˢ D' n k)) := mul_le_mul_right (h0 n) _
      _ = 4 * ((∑ r ∈ Finset.Icc 0 n, u r * u r) *
          (μ.prod μ) (⋃ k ∈ win A n, D n k ×ˢ D' n k)) := by ring
      _ ≤ 4 * (((2 * n + 1 : ℕ) : ℝ≥0∞) * (u n * u n)) := mul_le_mul_right (h1.trans h2) 4
      _ = ((4 * (2 * n + 1) : ℕ) : ℝ≥0∞) * (u n * u n) := by push_cast; ring
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast (by omega : 4 * (2 * n + 1) ≤ 12 * n)) _
  have hC : ∀ n : ℕ, (n : ℝ) * (u n).toReal ^ 2 ≤ 1 := by
    intro n
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (stayP_bound hμ n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_add
      (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    change (n : ℝ) * (stayP μ n).toReal ^ 2 ≤ 1
    nlinarith [mul_self_nonneg (stayP μ n).toReal]
  have hreal : ((μ.prod μ) Z).toReal = 0 := by
    refine soft_zero (f := fun n => (u n).toReal ^ 2) (fun n => sq_nonneg _) ENNReal.toReal_nonneg
      (show (0 : ℝ) < 12 by norm_num) 0 hC ?_ ?_
    · intro n hn _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (hut n) (hut n))) (b1 n hn)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
      push_cast at h
      linarith
    · intro n hn _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (hut n) (hut n))) (b2 n hn)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (hut r) (hut r)] at h
      simp only [ENNReal.toReal_mul, ← pow_two, ENNReal.toReal_pow] at h
      push_cast at h
      linarith
  exact (ENNReal.toReal_eq_zero_iff _).1 hreal |>.resolve_right (measure_ne_top _ _)

end CriticalFK.P143
