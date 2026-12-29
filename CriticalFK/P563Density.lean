import CriticalFK.P563Topology
import CriticalFK.P306Weighted
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P563

theorem weakLimit_unique {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [HasOuterApproxClosed E] {μ : ℕ → Measure E} {ν ρ : Measure E}
    (hν : S03.WeakLimit μ ν) (hρ : S03.WeakLimit μ ρ) : ν = ρ := by
  let := hν.2.1
  let := hρ.2.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique (hν.2.2 f) (hρ.2.2 f)

/-- A vanishing discarded mass identifies a measure from its truncations. -/
theorem measure_eq_of_cutoffs {E : Type} [MeasurableSpace E]
    (A B : Measure E) (f : ℕ → E → ℝ≥0∞)
    (hf : ∀ m, Measurable (f m)) (hf1 : ∀ m x, f m x ≤ 1)
    (hlocal : ∀ m, A.withDensity (f m) ≤ B)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ m, (∫⁻ x, 1 - f m x ∂A) ≤ ENNReal.ofReal ε) :
    A ≤ B := by
  apply Measure.le_iff.mpr
  intro s hs
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨m, hm⟩ := htail ε (by exact_mod_cast hε)
  have hsplit : A = A.withDensity (f m) + A.withDensity (fun x => 1 - f m x) := by
    have hsum : (f m + fun x => 1 - f m x) = 1 :=
      funext fun x => add_tsub_cancel_of_le (hf1 m x)
    rw [← withDensity_add_left (hf m)]
    rw [hsum, withDensity_one]
  calc
    A s = (A.withDensity (f m)) s + (A.withDensity (fun x => 1 - f m x)) s := by
      conv_lhs => rw [hsplit, Measure.add_apply]
    _ ≤ B s + (∫⁻ x, 1 - f m x ∂A) := add_le_add (hlocal m s)
      ((measure_mono (subset_univ s)).trans_eq (by simp [withDensity_apply]))
    _ ≤ B s + ε := add_le_add le_rfl (by simpa using hm)

theorem iSup_truncation (r : ℝ≥0∞) : (⨆ m : ℕ, min r ((m : ℝ≥0∞) + 1)) = r := by
  apply le_antisymm (iSup_le fun m => min_le_left _ _) 
  apply le_of_forall_lt
  intro a ha
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp (ha.trans_le le_top))
  exact (lt_min ha (hn.trans_le (le_add_of_nonneg_right zero_le_one))).trans_le
    (le_iSup (fun m : ℕ => min r ((m : ℝ≥0∞) + 1)) n)

/-- Exact truncated densities and small actual tails determine the whole density. -/
theorem density_of_truncations {E : Type} [MeasurableSpace E]
    (A R : Measure E) (ρ : E → ℝ≥0∞) (hρ : Measurable ρ)
    (f : ℕ → E → ℝ≥0∞) (hf : ∀ m, Measurable (f m))
    (hf1 : ∀ m x, f m x ≤ 1)
    (hlocal : ∀ m, A.withDensity (f m) =
      R.withDensity (fun x => min (ρ x) ((m : ℝ≥0∞) + 1)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ m, (∫⁻ x, 1 - f m x ∂A) ≤ ENNReal.ofReal ε) :
    A = R.withDensity ρ := by
  apply le_antisymm
  · apply measure_eq_of_cutoffs A (R.withDensity ρ) f hf hf1 _ htail
    intro m
    rw [hlocal]
    exact withDensity_mono (ae_of_all _ fun x => min_le_left _ _)
  · apply Measure.le_iff.mpr
    intro s hs
    rw [withDensity_apply _ hs]
    conv_lhs => enter [2, x]; rw [← iSup_truncation (ρ x)]
    rw [lintegral_iSup (fun _ => hρ.min measurable_const)]
    · apply iSup_le
      intro m
      rw [← withDensity_apply _ hs, ← hlocal]
      have hm : A.withDensity (f m) ≤ A :=
        (withDensity_mono (ae_of_all _ (hf1 m))).trans_eq withDensity_one
      exact hm s
    · intro m n hmn x
      exact min_le_min le_rfl (add_le_add (by exact_mod_cast hmn) le_rfl)

theorem localizedLimit_eq_weighted {E S Z : Type} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace S] [MeasurableSpace Z]
    (D : S13.DensityComparison E S Z) (hD : S13.L7_16 D) (m : ℕ) :
    D.localizedLimit m = D.referenceLimit.withDensity
      (fun e => ENNReal.ofReal (D.limitWeight m (D.scales e, D.discrepancy e))) := by
  obtain ⟨hd, hj, he⟩ := hD
  obtain ⟨hw, C, hC, hb, hb₀, hlim⟩ := hj.2.2.2 m
  have h := P306.U7_4_weighted_of E D.reference D.referenceLimit (D.weight m)
    (fun e => D.limitWeight m (D.scales e, D.discrepancy e)) C
    hd.1 hj.2.2.1 (fun j => (hd.2.2 m j).2.1)
    (hw.comp (hj.1.prodMk hj.2.1)) hC hb hb₀ hlim
  have hseq : (fun j => (D.reference j).withDensity
      (fun e => ENNReal.ofReal (D.weight m j e))) = D.localized m :=
    funext fun j => (hd.2.2 m j).2.2.symm
  rw [hseq] at h
  exact weakLimit_unique (he.2.2.2.2.2.2.2.2 m) h

/-- Lemma 7.16 identifies the full actual limit, including all payloads. -/
theorem completion_density {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (F : I01.LocalReaders) (c : I01.FiniteChartCode)
    (bound : ℕ) (N : I01.CompletionLimits c)
    (hD : S13.L7_16 (I01.chartComparison p F c bound N)) :
    N.actual = N.reference.withDensity (fun e => I01.limitDensity N e.1) := by
  let D := I01.chartComparison p F c bound N
  rcases hD.2.2 with ⟨_, _, hcut, _, _, hmeas, _, htail, _⟩
  apply density_of_truncations N.actual N.reference (fun e => I01.limitDensity N e.1)
    (Measure.measurable_rnDeriv _ _ |>.comp measurable_fst) D.limitCutoff
    hmeas hcut _ htail
  intro m
  have h := localizedLimit_eq_weighted D hD m
  change N.actual.withDensity (D.limitCutoff m) = N.reference.withDensity
    (fun e => ENNReal.ofReal (min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1)).toReal) at h
  have hg : (fun e : I01.ChartRecord c =>
      ENNReal.ofReal (min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1)).toReal) =
      (fun e => min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1)) := by
    funext e
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by finiteness) (min_le_right _ _))
  rwa [hg] at h

end CriticalFK.P563
