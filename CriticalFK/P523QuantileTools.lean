import CriticalFK.P377Quantiles
import CriticalFK.P381Scales
import CriticalFK.I01StatementsOrdinaryQuantiles

/-! Sharp quantile inversion, including the total fallback in `S18.A`. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.P523

theorem quantile_sandwich {ν : ℕ → Measure ℝ≥0∞} {e l u η : ℝ} {j : ℕ}
    (hl : 0 < l) (hη0 : 0 ≤ η) (hη : η < 1 - e)
    (hlo : ν j (Iio (ENNReal.ofReal l)) ≤ ENNReal.ofReal η)
    (hhi : ENNReal.ofReal (1 - e) ≤ ν j (Iic (ENNReal.ofReal u))) :
    l ≤ S18.A ν e j ∧ S18.A ν e j ≤ u := by
  have hqlo : ENNReal.ofReal l ≤ S18.windingQuantile (ν j) e := by
    apply le_sInf
    intro t ht
    by_contra h
    have hlt : t < ENNReal.ofReal l := lt_of_not_ge h
    have hm : ν j (Iic t) ≤ ENNReal.ofReal η :=
      (measure_mono (fun x hx => lt_of_le_of_lt hx hlt)).trans hlo
    have he : 0 < 1 - e := hη0.trans_lt hη
    exact (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff he).2 hη)) (ht.trans hm)
  have hqhi : S18.windingQuantile (ν j) e ≤ ENNReal.ofReal u := sInf_le hhi
  have hq0 : 0 < S18.windingQuantile (ν j) e :=
    (ENNReal.ofReal_pos.2 hl).trans_le hqlo
  have hqfin : S18.windingQuantile (ν j) e < ∞ := hqhi.trans_lt ENNReal.ofReal_lt_top
  have hu : 0 ≤ u := le_of_not_gt fun hu => by
    rw [ENNReal.ofReal_eq_zero.2 hu.le] at hqhi
    exact (not_le.2 hq0) hqhi
  rw [S18.A, if_pos ⟨hq0, hqfin⟩]
  constructor
  · simpa [ENNReal.toReal_ofReal hl.le] using
      (ENNReal.toReal_mono hqfin.ne hqlo)
  · simpa [ENNReal.toReal_ofReal hu] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hqhi)

theorem quantile_upper_of_ne_one {ν : ℕ → Measure ℝ≥0∞} {e u : ℝ} {j : ℕ}
    (hA : S18.A ν e j ≠ 1) (hu : 0 ≤ u)
    (hhi : ENNReal.ofReal (1 - e) ≤ ν j (Iic (ENNReal.ofReal u))) :
    S18.A ν e j ≤ u := by
  have hq : 0 < S18.windingQuantile (ν j) e ∧
      S18.windingQuantile (ν j) e < ∞ := by
    by_contra h
    exact hA (by simp [S18.A, h])
  rw [S18.A, if_pos hq]
  have hbound : S18.windingQuantile (ν j) e ≤ ENNReal.ofReal u := sInf_le hhi
  simpa [ENNReal.toReal_ofReal hu] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound)

theorem limits_of_eventual_bounds {f : ℕ → ℝ} {l u : ℝ}
    (h : ∀ᶠ k in atTop, l ≤ f k ∧ f k ≤ u) :
    l ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧
      limsup f atTop ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        l - ε ≤ f k ∧ f k ≤ u + ε := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop f := ⟨l, h.mono fun _ hk => hk.1⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop f := ⟨u, h.mono fun _ hk => hk.2⟩
  refine ⟨le_liminf_of_le hhi.isCoboundedUnder_ge (h.mono fun _ hk => hk.1),
    liminf_le_limsup hhi hlo,
    limsup_le_of_le hlo.isCoboundedUnder_le (h.mono fun _ hk => hk.2), ?_⟩
  intro ε hε
  filter_upwards [h] with k hk
  constructor <;> linarith [hk.1, hk.2]

theorem L9_8_of (h₁ : I01.E9_12) (h₂ : I01.U9_6a) : I01.L9_8 := ⟨h₁, h₂⟩

end CriticalFK.P523
