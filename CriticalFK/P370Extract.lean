import CriticalFK.S17StatementsGrowthRepaired
import CriticalFK.P372
import CriticalFK.P366
import CriticalFK.P546Mesh

/-! P370. One extraction: lower tests which succeed at all fixed backward offsets, with
thresholds growing slower than the reference, give every finite lower factor (L9.2, lower part). -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P370
open S17

theorem amplification {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i ≥ N, k < (2 : ℝ) ^ (δ * (i : ℝ)) := by
  have ht : Tendsto (fun N : ℕ => (2 : ℝ) ^ (δ * (N : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_gt_atTop k)
  exact ⟨max N 1, le_max_right _ _, fun i hi => hN i (le_trans (le_max_left _ _) hi)⟩

/-- Infinite lower comparison from the preceding offsets. -/
theorem infinite_lower {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    {μ : Measure Ω} {E : ℤ → PassageData Ω O W} {D : Ω → P02.Distance O}
    {g : S15.ShellGeometry} {s : S15.Shell} {ξ q a b δ : ℝ}
    (hξ : 0 < ξ) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hX : ExtractionInput μ E D g s ξ (1 / 10) q a b)
    (h : ∀ i : ℕ, 1 ≤ i → ∀ᶠ n in atTop,
      μ {ω | normalizedTraversal (E i) g s n ω < ENNReal.ofReal ((2 : ℝ) ^ (δ * (i : ℝ)))} ≤
        ENNReal.ofReal q) :
    ∀ c : ℝ≥0, Lower μ (E 0) D c := by
  obtain ⟨hμ, hD, -, hread, hae, -, g', hg', hT⟩ := hX
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · exact Eventually.of_forall fun ω => lowerAt_zero _ _ _
  have hc' : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.eq h.symm))
  obtain ⟨N₀, hN1, hN₀⟩ := amplification hδ ((c : ℝ) * b)
  have hL := P546.lower_local P366.L9_2_lower_of hμ hD (hread 0).2.2
    (hread 0).1 hg'.1 hg'.2.1 hξ (by norm_num) (by norm_num) hq hq1 ha hb
    (by filter_upwards [hae] with ω hω
        exact ⟨hω.1, (hω.2 0).1⟩) hT
    {N | N₀ ≤ N} (fun N => Finset.Icc (N : ℤ) (2 * N)) ((c : ℝ) * b)
    (fun J => ⟨max N₀ J, le_max_left N₀ J, le_max_right N₀ J⟩) (mul_pos hc' hb) (by
      intro N hN
      refine ⟨⟨fun i hi => Finset.mem_Icc.1 hi, ?_⟩, fun i hi => ?_⟩
      · rw [Int.card_Icc]
        have h1 : (2 * (N : ℤ) + 1 - N).toNat = N + 1 := by omega
        rw [h1]
        push_cast
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      · obtain ⟨hi1, -⟩ := Finset.mem_Icc.1 hi
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hi1)
        have hN' : N₀ ≤ N := hN
        have hm : N₀ ≤ m := by omega
        refine (P372.measure_le_liminf μ _ (fun n => {ω | normalizedTraversal (E m) g s n ω <
          ENNReal.ofReal ((2 : ℝ) ^ (δ * (m : ℝ)))}) ?_).trans ?_
        · refine Eventually.of_forall fun ω hmem => ?_
          have h2 : limsup (fun j => normalizedTraversal (E m) g s j ω) atTop <
            ENNReal.ofReal ((c : ℝ) * b) := not_le.1 hmem
          exact eventually_lt_of_limsup_lt
            (h2.trans_le (ENNReal.ofReal_le_ofReal (hN₀ m hm).le))
        · exact liminf_le_of_frequently_le (h m (hN1.trans hm)).frequently)
  have h3 : Real.toNNReal ((c : ℝ) * b / b) = c := by
    rw [mul_div_cancel_right₀ _ hb.ne', Real.toNNReal_coe]
  rwa [h3] at hL

end CriticalFK.P370
