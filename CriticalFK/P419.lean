import CriticalFK.P419Levels
import CriticalFK.P419Allocation
import CriticalFK.S22StatementsIntegration

/-! The restricted Lemma 11.12 (forward origin), and the list of results. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P419

/-- The nested integration: one constant and one gain for each tested level. -/
theorem weighted_le {s : S21.Scales} {t₀ : ℝ} {bits : ℕ → S21.Bit} {sing : ℕ → Bool}
    {C c θ K B : ℝ} (hg : Good s t₀) (hθ : 0 < θ)
    (hK : ∀ T D : ℝ, t₀ ≤ T → 0 ≤ D → ∀ n : ℕ, (n : ℝ) ≤ T →
      S21.rawIntegral n (fun v => S22.momentWeight θ (D + osc v) (P421.scale T)) ≤
        ENNReal.ofReal K * S22.momentWeight θ D (P421.scale T))
    (hB : ∀ (L : Finset ℕ) (j : ℕ), j ≤ s.J → (∀ i ∈ L, j < i) →
      weighted s bits sing C c θ (insert j L) j (edge s j) ≤
        ENNReal.ofReal B * weighted s bits sing C c θ L (j + 1) (edge s (j + 1)))
    (L : Finset ℕ) :
    ∀ m ≤ s.J + 1, (∀ j ∈ L, m ≤ j) → (∀ j ∈ L, j ≤ s.J) →
      weighted s bits sing C c θ L m (edge s m) ≤
        ENNReal.ofReal K * (ENNReal.ofReal K * ENNReal.ofReal B) ^ L.card := by
  induction L using Finset.induction_on_min with
  | empty =>
    intro m hm _ _
    have h := hK (s.r m) 0 (hg.large hm) le_rfl (edge s m) (hg.edge_le hm)
    have h1 : S22.momentWeight θ 0 (P421.scale (s.r m)) = 1 := by
      simp [S22.momentWeight, Real.zero_rpow hθ.ne']
    rw [h1, mul_one] at h
    simpa [weighted, scale_eq] using h
  | insert j L hj ih =>
    intro m hm h1 h2
    have hjJ := h2 j (Finset.mem_insert_self _ _)
    have hnot : j ∉ L := fun h => lt_irrefl _ (hj j h)
    have h3 := gap_step (bits := bits) (sing := sing) (C := C) (c := c) hg hθ hK
      (L := insert j L) (h1 j (Finset.mem_insert_self _ _))
      (show j ≤ s.J + 1 by omega) (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact (hj i hi).le)
    have h4 := ih (j + 1) (by omega) (fun i hi => hj i hi)
      (fun i hi => h2 i (Finset.mem_insert_of_mem hi))
    calc
      _ ≤ _ := h3
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal B *
          (ENNReal.ofReal K * (ENNReal.ofReal K * ENNReal.ofReal B) ^ L.card)) := by
        gcongr
        exact (hB L j hjJ hj).trans (by gcongr)
      _ = _ := by rw [Finset.card_insert_of_notMem hnot, pow_succ]; ring

/-- The original tests imply the tests read before the time `edge s 0`. -/
theorem origin_le {s : S21.Scales} {t₀ : ℝ} (hg : Good s t₀) {θ C c : ℝ}
    {levels : Finset ℕ} (hJ : ∀ j ∈ levels, j ≤ s.J) (bits : ℕ → S21.Bit) (sing : ℕ → Bool)
    {n : ℕ} (hn : 2 * s.T ≤ n) :
    S21.forwardOriginMass s levels bits sing C c n ≤
      weighted s bits sing C c θ levels 0 (edge s 0) := by
  have hT := hg.T_pos
  have he : edge s 0 ≤ n := by
    have h1 := hg.edge_le (Nat.zero_le (s.J + 1))
    rw [S21.r_zero] at h1
    exact_mod_cast (show (edge s 0 : ℝ) ≤ n by linarith)
  have hN : n = edge s 0 + (n - edge s 0) := by omega
  have hw (w : Word n) (a : Fin 2) (t : ℕ) : S21.wordPath w (t : ℤ) a = pos w a t := by
    unfold S21.wordPath pos S22.shellCoordinate
    simp
  have hw0 (w : Word n) (a : Fin 2) : S21.wordPath w 0 a = 0 := by
    have := hw w a 0
    rwa [Nat.cast_zero, pos_zero] at this
  have hm : S21.forwardOriginMass s levels bits sing C c n ≤
      S21.rawIntegral n fun w =>
        if ∀ j ∈ levels, Test s bits sing C c j w then 1 else 0 := by
    refine rawIntegral_mono fun w => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · refine absurd (fun j hj => ?_) h2
      have h := h1 j hj
      have hj' := hJ j hj
      have hr1 : 0 ≤ s.r (j + 1) := by
        linarith [hg.large (show j + 1 ≤ s.J + 1 by omega), hg.t]
      have hr0 : 0 ≤ s.r j := by linarith [hg.large (show j ≤ s.J + 1 by omega), hg.t]
      unfold Test
      split_ifs at h ⊢ with hs
      · obtain ⟨u, a, hu, hu0, h⟩ := h
        obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (hu0 rfl)
        refine ⟨t, Nat.le_floor ?_, a, ?_⟩
        · have := (le_abs_self _).trans hu
          exact_mod_cast this
        · rw [zero_add, hw0, hw] at h
          simpa using h
      · intro t ht1 ht2
        have h3 := h.2 (t : ℤ) (by
          have := (Nat.lt_of_floor_lt ht1).le
          exact_mod_cast this) (by
          have := (Nat.le_floor_iff hr0).mp ht2
          push_cast
          linarith)
        rw [S21.Bit.sign, ite_eq_left h.1, one_mul, zero_add, hw0, hw] at h3
        simpa using h3
    · exact bot_le
    · exact le_rfl
  refine hm.trans ?_
  rw [rawIntegral_split (fun n w => if ∀ j ∈ levels, Test s bits sing C c j w then 1 else 0) hN]
  refine rawIntegral_mono fun u => ?_
  have ht (v : Word (n - edge s 0)) :
      (∀ i ∈ levels, Test s bits sing C c i (Fin.append u v)) ↔
        ∀ i ∈ levels, Test s bits sing C c i u :=
    forall_congr' fun i => forall_congr' fun _ =>
      test_append (hg.edge_anti (Nat.zero_le _)) (hg.edge_anti (Nat.zero_le _)) u v
  simp only [ht]
  split_ifs
  · rw [rawIntegral_one, S22.momentWeight]
    refine ENNReal.one_le_ofReal.mpr ?_
    have : 0 ≤ osc u / s.P 0 := div_nonneg (osc_nonneg u) (hg.P_pos (Nat.zero_le _)).le
    have := Real.rpow_nonneg this θ
    linarith
  · rw [rawIntegral_zero]

theorem L11_12_origin_of : CriticalFK.S22.L11_12_origin := by
  intro l _ C c _ hl hl2 _ _ hC hc _
  -- the fractional power is ours: it does not enter the conclusion
  obtain ⟨θ, hθ, hθ1⟩ := exists_between (show 2 * l < 1 by linarith)
  have hθ0 : 0 < θ := by linarith
  obtain ⟨K, hK, T₁, hT₁, HK⟩ := ordinary hθ0 hθ1
  obtain ⟨B₁, hB₁, R₀, hR₀, H1⟩ := bit_bound hl hl2 hθ hθ1 hC
  obtain ⟨B₂, hB₂, H2⟩ := singular_bound hθ0 hθ1 hc
  let B := max B₁ B₂
  have hB : 0 < B := lt_max_of_lt_left hB₁
  refine ⟨max 1 K, max 0 (Real.log (K * B)), le_max_left _ _, le_max_left _ _, R₀, by omega,
    fun R hR => ?_⟩
  obtain ⟨T₂, hT₂, H1⟩ := H1 R hR
  obtain ⟨T₃, hT₃, H2⟩ := H2 R (hR₀.trans hR)
  have h64 : (64 : ℝ) ≤ R := by exact_mod_cast hR₀.trans hR
  let t₀ := max T₁ (max T₂ T₃)
  have ht1 : T₁ ≤ t₀ := le_max_left _ _
  have ht2 : T₂ ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht3 : T₃ ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have ht64 : 64 ≤ t₀ := by nlinarith
  refine ⟨t₀, by linarith, fun s n hsR hlast _ hn levels bits sing hJ => ?_⟩
  have hg : Good s t₀ := ⟨by omega, by linarith, hlast⟩
  have hR0 : (0 : ℝ) < R := by linarith
  have hstep (L : Finset ℕ) (j : ℕ) (hj : j ≤ s.J) (hL : ∀ i ∈ L, j < i) :
      weighted s bits sing C c θ (insert j L) j (edge s j) ≤
        ENNReal.ofReal (B * (R : ℝ) ^ (-l)) *
          weighted s bits sing C c θ L (j + 1) (edge s (j + 1)) := by
    refine tested_step hg ht64 hθ0 hC.le (fun T D n a hT hD h1 h2 => ?_)
      (fun T D n hT h1 h2 hD => ?_) hj hL
    · rw [hsR]
      refine (H1 T D n a (ht2.trans hT) hD h1 h2).trans ?_
      gcongr
      exact le_max_left _ _
    · rw [hsR]
      refine (H2 T D n (ht3.trans hT) h1 h2 hD).trans ?_
      gcongr
      · exact le_max_right _ _
      · linarith
      · linarith
  refine (origin_le hg hJ bits sing hn).trans ((weighted_le hg hθ0
    (fun T D hT => HK T D (ht1.trans hT)) hstep levels 0 (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) hJ).trans ?_)
  have hR' : 0 < (R : ℝ) ^ (-l) := Real.rpow_pos_of_pos hR0 _
  rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hK.le]
  apply ENNReal.ofReal_le_ofReal
  have hexp : K * (B * (R : ℝ) ^ (-l)) ≤
      Real.exp (-l * s.g + max 0 (Real.log (K * B))) := by
    rw [Real.exp_add, S21.Scales.g, hsR, ← mul_assoc, mul_comm]
    have h1 : (R : ℝ) ^ (-l) = Real.exp (-l * Real.log R) := by
      rw [Real.rpow_def_of_pos hR0, mul_comm]
    rw [h1]
    gcongr
    calc K * B = Real.exp (Real.log (K * B)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  calc
    _ ≤ max 1 K * Real.exp (-l * s.g + max 0 (Real.log (K * B))) ^ levels.card := by
      gcongr
      exact le_max_right _ _
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm (levels.card : ℝ)]

example : CriticalFK.S22.RawWeightCompatibility := RawWeightCompatibility_of
example : CriticalFK.S22.RawIntegralNormalization := RawIntegralNormalization_of
example : CriticalFK.S22.RawAllocationIdentification := RawAllocationIdentification_of
example : CriticalFK.S22.DyadicBinPartition := DyadicBinPartition_of
example : CriticalFK.S22.L11_12_origin := L11_12_origin_of

#print axioms RawWeightCompatibility_of
#print axioms RawIntegralNormalization_of
#print axioms RawAllocationIdentification_of
#print axioms DyadicBinPartition_of
#print axioms L11_12_origin_of

end CriticalFK.P419
