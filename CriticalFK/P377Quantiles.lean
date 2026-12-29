import CriticalFK.S18StatementsInterfaces
import CriticalFK.P02LocalMetric

/-! P377: the quantile statements and the constant shift of the local metric. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P377

/-- Below the quantile the distribution function is strictly below its level. -/
lemma lt_of_lt_quantile {ν : Measure ℝ≥0∞} {ε : ℝ} {t : ℝ≥0∞}
    (h : t < S18.windingQuantile ν ε) : ν (Iic t) < ENNReal.ofReal (1 - ε) :=
  not_le.1 fun h' => (not_le.2 h) (sInf_le h')

/-- Above the quantile the level is reached. -/
lemma le_of_quantile_lt {ν : Measure ℝ≥0∞} {ε : ℝ} {t : ℝ≥0∞}
    (h : S18.windingQuantile ν ε < t) : ENNReal.ofReal (1 - ε) ≤ ν (Iic t) := by
  obtain ⟨s, hs, hst⟩ := sInf_lt_iff.1 h
  exact le_trans hs (measure_mono (Iic_subset_Iic.2 hst.le))

lemma ofReal_one_sub {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]

theorem Quantile_nonzero_finite_of : S18.Quantile_nonzero_finite := by
  intro ν ε hν hε hε1 h0 htop
  constructor
  · have hI : ⋂ n : ℕ, Iic ((n : ℝ≥0∞)⁻¹) = {0} := by
      ext x
      simp only [mem_iInter, mem_Iic, mem_singleton_iff]
      refine ⟨fun h => ?_, fun h n => h ▸ bot_le⟩
      by_contra hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact (not_le.2 hn) (h n)
    have ht : Tendsto (fun n : ℕ => ν (Iic ((n : ℝ≥0∞)⁻¹))) atTop (𝓝 (ν {0})) := by
      rw [← hI]
      exact tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
        (fun m n h => Iic_subset_Iic.2 (ENNReal.inv_le_inv.2 (by exact_mod_cast h)))
        ⟨0, measure_ne_top _ _⟩
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const h0).exists
    refine lt_of_lt_of_le (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)) ?_
    by_contra h
    exact (not_le.2 hn) (le_of_quantile_lt (not_le.1 h))
  · have hU : ⋃ n : ℕ, Iic (n : ℝ≥0∞) = {∞}ᶜ := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨n, hn⟩ rfl
        exact ENNReal.natCast_ne_top n (top_le_iff.1 hn)
      · intro h
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
        exact ⟨n, hn.le⟩
    have ht : Tendsto (fun n : ℕ => ν (Iic (n : ℝ≥0∞))) atTop (𝓝 (ν {∞}ᶜ)) := by
      rw [← hU]
      exact tendsto_measure_iUnion_atTop
        (fun m n h => Iic_subset_Iic.2 (by exact_mod_cast h))
    have hlt : ENNReal.ofReal (1 - ε) < ν {∞}ᶜ := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton _), ofReal_one_sub hε]
      have h1 : ENNReal.ofReal ε ≤ 1 := ENNReal.ofReal_le_one.2 hε1.le
      refine lt_tsub_iff_right.2 ?_
      calc 1 - ENNReal.ofReal ε + ν {∞} < 1 - ENNReal.ofReal ε + ENNReal.ofReal ε :=
            ENNReal.add_lt_add_left (ENNReal.sub_ne_top ENNReal.one_ne_top) htop
        _ = 1 := tsub_add_cancel_of_le h1
    obtain ⟨n, hn⟩ := (ht.eventually_const_lt hlt).exists
    exact lt_of_le_of_lt (sInf_le hn.le) (ENNReal.natCast_lt_top n)

theorem Quantile_bands_of : S18.Quantile_bands := by
  intro ν ε hε hε2 h
  filter_upwards [h] with j ⟨hp, h0, htop⟩
  obtain ⟨hq0, hqt⟩ := Quantile_nonzero_finite_of (ν j) ε hp hε (by linarith) h0 htop
  have hA : S18.A ν ε j = (S18.windingQuantile (ν j) ε).toReal := by
    simp only [S18.A]
    rw [ite_eq_left ⟨hq0, hqt⟩]
  have hpos := S18.A_pos ν ε j
  have hq : S18.windingQuantile (ν j) ε = ENNReal.ofReal (S18.A ν ε j) := by
    rw [hA, ENNReal.ofReal_toReal hqt.ne]
  constructor
  · refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_of_quantile_lt (ε := ε) ?_)
    rw [hq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · have hlow : ν j (Iic (ENNReal.ofReal (S18.A ν ε j / 2))) < ENNReal.ofReal (1 - ε) := by
      apply lt_of_lt_quantile
      rw [hq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
    have hsum : 1 ≤ ν j (Iic (ENNReal.ofReal (S18.A ν ε j / 2))) +
        ν j (Ici (ENNReal.ofReal (S18.A ν ε j / 2))) := by
      rw [← measure_univ (μ := ν j), ← Iic_union_Ici (a := ENNReal.ofReal (S18.A ν ε j / 2))]
      exact measure_union_le _ _
    refine (ENNReal.ofReal_le_ofReal (by linarith : ε / 2 ≤ ε)).trans ?_
    by_contra hc
    have := ENNReal.add_lt_add hlow (not_le.1 hc)
    rw [← ENNReal.ofReal_add (by linarith) hε.le, sub_add_cancel, ENNReal.ofReal_one] at this
    exact (not_le.2 this) hsum

theorem E9_4_metric_of : S18.E9_4_metric := by
  intro ξ D hD O h i p q
  rw [(P02.L2_10_of.2 ξ D hD).1.homogeneous O h (i * Real.log 2) p q]
  congr 2
  rw [S18.weight, ← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring

end CriticalFK.P377
