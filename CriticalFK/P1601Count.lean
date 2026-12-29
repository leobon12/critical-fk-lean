import CriticalFK.P348Final

/-! P1601: in the big disk of P348 the number of aligned candidates for N is at most 2^(24 N), up to a summable probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1601
open MoT.S03S2 S10 S15 P348 P348.Fix

variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

theorem C1_nonneg : 0 ≤ F.C1 := le_max_right _ _

/-- One place: the reading is below y. -/
theorem low_all {y : ℝ} (hy : 0 ≤ y) (j : ℕ) {n : ℤ × ℤ} (hn : n ∈ box F.R' g.gridMesh F.M j) :
    S01.diskLaw 0 F.Rb {k | -(quantumCircle k (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j)) < y} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (Real.log F.M * j)) + 2 * y + 2 * F.C1)) := by
  have hP := P53.disk_probability 0 F.hRb0
  have hT := F.T1
  have hC := C1_nonneg F
  by_cases h : 0 < j ∧ F.C1 ≤ Real.log F.M * j ∧ y ≤ Real.log F.M * j
  · obtain ⟨h1, h2, h3⟩ := h
    refine (low_one F.e.hRo F.hM2 (F.lat_in hn) hy (le_max_left _ _) hC h2 h3 h1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h4 : (1 : ℝ) ≤ Real.log F.M * j := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast h1
      nlinarith
    have h5 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    nlinarith [Real.one_le_sqrt.2 h4]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ -(2 * (Real.log F.M * j)) + 2 * y + 2 * F.C1 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; push_cast; linarith
      · by_cases h2 : F.C1 ≤ Real.log F.M * j
        · have h3 := not_le.1 fun h3 => h ⟨h0, h2, h3⟩
          linarith
        · linarith [not_le.1 h2]
    linarith [Real.one_le_exp h1]

/-- Aligned candidates. -/
def acnt (N : ℕ) (G : Finset ℤ) (s : Om F.Rb) : Finset GridCode :=
  (F.cnd N G).filter fun c => Aligned g (qO s) (F.w / 4) (gridShell g c)

theorem aligned_prob {y : ℝ} (hy : 0 ≤ y) {i : ℤ} (hi : labelHeight g.displacement i + F.w / 4 < y) (j : ℕ) {n : ℤ × ℤ}
    (hn : n ∈ box F.R' g.gridMesh F.M j) :
    omLaw F.Rb {s | Aligned g (qO s) (F.w / 4) (gridShell g (cd F.k0 j n i))} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (Real.log F.M * j)) + 2 * y + 2 * F.C1)) := by
  have hP := P53.disk_probability 0 F.hRb0
  have mp : MeasurePreserving (fun s : Om F.Rb => s.1.1) (omLaw F.Rb) (S01.diskLaw 0 F.Rb) := measurePreserving_fst.comp measurePreserving_fst
  have h1 := Measure.le_map_apply (μ := omLaw F.Rb) mp.measurable.aemeasurable
    {k | -(quantumCircle k (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j)) < y}
  rw [mp.map_eq] at h1
  refine le_trans (measure_mono fun s hs => ?_) (h1.trans (low_all F hy j hn))
  have h2 := hs.2
  rw [cd_shell] at h2
  simp only [qO] at h2
  rw [abs_le, ← F.hRo, mul_comm F.e.Ro] at h2
  change -(quantumCircle s.1.1 (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j)) < y
  linarith [h2.1]

theorem measurable_alignedO (c : GridCode) : MeasurableSet {s : Om F.Rb | Aligned g (qO s) (F.w / 4) (gridShell g c)} := by
  have m1 : Measurable fun s : Om F.Rb => qO s (gridShell g c).center (g.outerCircle * (gridShell g c).radius) :=
    (P40.measurable_circle _ _ _).comp (measurable_fst.comp measurable_fst)
  unfold Aligned
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_le ((m1.add_const _).add_const _).abs measurable_const

theorem mean_acnt {N : ℕ} {G : Finset ℤ} {y : ℝ} (hy : 0 ≤ y) (hG : ∀ i ∈ G, labelHeight g.displacement i + F.w / 4 < y) :
    ∫⁻ s, ((acnt F N G s).card : ℝ≥0∞) ∂omLaw F.Rb ≤
      ((JJ N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.card * F.Cg * (2 * Real.exp (2 * y + 2 * F.C1))) := by
  let A : GridCode → Set (Om F.Rb) := fun c => {s | Aligned g (qO s) (F.w / 4) (gridShell g c)}
  have e1 : ∀ s, ((acnt F N G s).card : ℝ≥0∞) = ∑ c ∈ F.cnd N G, (A c).indicator 1 s := fun s => by
    unfold acnt
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : Aligned g (qO s) (F.w / 4) (gridShell g c)
    · rw [ite_eq_left h, indicator_of_mem (show s ∈ A c from h)]; rfl
    · rw [ite_eq_right h, indicator_of_notMem (show s ∉ A c from h)]
  simp only [e1]
  rw [lintegral_finsetSum _ fun c _ => measurable_one.indicator (measurable_alignedO F c)]
  simp only [lintegral_indicator_one (measurable_alignedO F _)]
  let D : Finset (Σ _ : ℕ, (ℤ × ℤ) × ℤ) := (Finset.range (JJ N + 1)).sigma fun j => box F.R' g.gridMesh F.M j ×ˢ G
  let f : (Σ _ : ℕ, (ℤ × ℤ) × ℤ) → GridCode := fun p => cd F.k0 p.1 p.2.1 p.2.2
  have hsub : F.cnd N G ⊆ D.image f := fun c hc => by
    obtain ⟨j, hj, n, hn, i, hi, rfl, -⟩ := mem_cand.1 hc
    exact Finset.mem_image.2 ⟨⟨j, n, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj), Finset.mem_product.2 ⟨hn, hi⟩⟩, rfl⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_image fun p _ p' _ h => by
    obtain ⟨j, n, i⟩ := p; obtain ⟨j', n', i'⟩ := p'
    obtain ⟨rfl, rfl, rfl⟩ := cd_inj F.hk0 h; rfl, Finset.sum_sigma]
  have h1 : ∀ j ∈ Finset.range (JJ N + 1), ∑ p ∈ box F.R' g.gridMesh F.M j ×ˢ G, omLaw F.Rb (A (f ⟨j, p⟩)) ≤
      ENNReal.ofReal (G.card * F.Cg * (2 * Real.exp (2 * y + 2 * F.C1))) := fun j _ => by
    refine (Finset.sum_le_card_nsmul _ _ _ fun p hp => aligned_prob F hy (hG _ (Finset.mem_product.1 hp).2) j (Finset.mem_product.1 hp).1).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.card_product]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := F.card_box' j
    rw [Nat.cast_mul]
    generalize Real.log F.M * j = t at h2 ⊢
    generalize ((box F.R' g.gridMesh F.M j).card : ℝ) = b at h2 ⊢
    calc _ = b * (G.card * (2 * Real.exp (-(2 * t) + 2 * y + 2 * F.C1))) := by ring
      _ ≤ F.Cg * Real.exp (2 * t) * (G.card * (2 * Real.exp (-(2 * t) + 2 * y + 2 * F.C1))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = G.card * F.Cg * (2 * (Real.exp (2 * t) * Real.exp (-(2 * t) + 2 * y + 2 * F.C1))) := by ring
      _ = _ := by rw [← Real.exp_add]; rw [show 2 * t + (-(2 * t) + 2 * y + 2 * F.C1) = 2 * y + 2 * F.C1 by ring]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]

/-- **Few aligned candidates.** -/
theorem few_acnt (hd : g.displacement = 0) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
    omLaw F.Rb {s | 2 ^ (24 * N) < (acnt F N (Finset.Icc (N : ℤ) (2 * N)) s).card} ≤ C * (1 / 2) ^ N := by
  have hlog := log2_half
  have hC := C1_nonneg F
  have hCg : 0 ≤ F.Cg := sq_nonneg _
  have hq : (0 : ℝ) < F.q := by exact_mod_cast F.hq
  have hw : 0 < F.w := mul_pos hq (by linarith)
  refine ⟨ENNReal.ofReal (2 * (F.Cg * (2 * Real.exp (2 * F.w + 2 * F.C1)))), ENNReal.ofReal_ne_top, fun N => ?_⟩
  have h1 := mean_acnt F (N := N) (G := Finset.Icc (N : ℤ) (2 * N)) (y := 2 * N * Real.log 2 + F.w) (by positivity) (fun i hi => by
    have h2 : (i : ℝ) ≤ 2 * N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    unfold labelHeight
    rw [hd]
    have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log 2)
    linarith)
  have hcard : ((Finset.Icc (N : ℤ) (2 * N)).card : ℝ) ≤ 2 ^ N := by
    rw [Int.card_Icc, show (2 * (N : ℤ) + 1 - N).toNat = N + 1 by omega]
    exact_mod_cast Nat.lt_two_pow_self
  have hJ : ((JJ N + 1 : ℕ) : ℝ) ≤ 2 * 2 ^ (16 * N) := by
    unfold JJ; push_cast
    have : (1 : ℝ) ≤ 2 ^ (16 * N) := one_le_pow₀ (by norm_num)
    linarith
  have hexp : Real.exp (2 * (2 * N * Real.log 2 + F.w) + 2 * F.C1) = 2 ^ (4 * N) * Real.exp (2 * F.w + 2 * F.C1) := by
    rw [show 2 * (2 * N * Real.log 2 + F.w) + 2 * F.C1 = ((4 * N : ℕ) : ℝ) * Real.log 2 + (2 * F.w + 2 * F.C1) by push_cast; ring, Real.exp_add,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  set K : ℝ := F.Cg * (2 * Real.exp (2 * F.w + 2 * F.C1)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h2 : ∫⁻ s, ((acnt F N (Finset.Icc (N : ℤ) (2 * N)) s).card : ℝ≥0∞) ∂omLaw F.Rb ≤ ENNReal.ofReal (2 * K * 2 ^ (21 * N)) := by
    refine h1.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hexp]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = ((JJ N + 1 : ℕ) : ℝ) * (((Finset.Icc (N : ℤ) (2 * N)).card : ℝ) * (2 ^ (4 * N) * K)) := by rw [hK]; ring
      _ ≤ 2 * 2 ^ (16 * N) * (2 ^ N * (2 ^ (4 * N) * K)) := by gcongr
      _ = _ := by rw [show 21 * N = 16 * N + N + 4 * N by ring, pow_add, pow_add]; ring
  have h3 := mul_meas_ge_le_lintegral₀ (μ := omLaw F.Rb) (f := fun s => ((acnt F N (Finset.Icc (N : ℤ) (2 * N)) s).card : ℝ≥0∞)) (by
    unfold acnt
    simp only [Finset.card_filter]; push_cast
    exact (Finset.measurable_fun_sum _ fun c _ => Measurable.ite (measurable_alignedO F c) measurable_const measurable_const).aemeasurable)
    (ENNReal.ofReal (2 ^ (24 * N)))
  have hp : (0 : ℝ) < 2 ^ (24 * N) := by positivity
  have h4 : omLaw F.Rb {s | 2 ^ (24 * N) < (acnt F N (Finset.Icc (N : ℤ) (2 * N)) s).card} ≤
      omLaw F.Rb {s | ENNReal.ofReal (2 ^ (24 * N)) ≤ ((acnt F N (Finset.Icc (N : ℤ) (2 * N)) s).card : ℝ≥0∞)} := by
    refine measure_mono fun s hs => ?_
    change ENNReal.ofReal (2 ^ (24 * N)) ≤ _
    rw [show ((2 : ℝ) ^ (24 * N)) = ((2 ^ (24 * N) : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact_mod_cast (le_of_lt hs)
  refine h4.trans ?_
  have h5 := h3.trans h2
  have h6 : ENNReal.ofReal (2 * K * 2 ^ (21 * N)) ≤ ENNReal.ofReal (2 ^ (24 * N)) * (ENNReal.ofReal (2 * K) * (1 / 2) ^ N) := by
    rw [show ((1 : ℝ≥0∞) / 2) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : (2 : ℝ) ^ (24 * N) * (1 / 2) ^ N = 2 ^ (23 * N) := by
      rw [show 24 * N = 23 * N + N by ring, pow_add, mul_assoc, ← mul_pow]; norm_num
    have h8 : (2 : ℝ) ^ (21 * N) ≤ 2 ^ (23 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 2 * K * 2 ^ (23 * N) := by gcongr
      _ = _ := by rw [← h7]; ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 (h5.trans h6)

end CriticalFK.P1601
