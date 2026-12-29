import CriticalFK.P888Outline
import CriticalFK.P610Free
import CriticalFK.P626CellLength

/-! P888: positive finite perimeters and avoidance of null sets. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P888
open S49 ST3 P719

theorem measurable_total : Measurable total :=
  P467.measurable_sl.fst.add P467.measurable_sl.snd

theorem fit_lengths {h : HField} (hh : P467.Fit h) :
    wholeLen (h, h) = ENNReal.ofReal (total h) ∧ 0 < total h := by
  have hl := ENNReal.toReal_pos (hh.2 .left).1.ne' (hh.2 .left).2.ne
  have hr := ENNReal.toReal_pos (hh.2 .right).1.ne' (hh.2 .right).2.ne
  refine ⟨?_, add_pos hl hr⟩
  change _ = ENNReal.ofReal ((S41.len 2 .left h).toReal + (S41.len 2 .right h).toReal)
  rw [ENNReal.ofReal_add hl.le hr.le,
    ENNReal.ofReal_toReal (hh.2 .left).2.ne,
    ENNReal.ofReal_toReal (hh.2 .right).2.ne]
  rfl

theorem lengths (c1 : S41.C1) (c2 : S41.C2) :
    ∀ᵐ x ∂S44.duoLaw,
      wholeLen x = ENNReal.ofReal (total x.1) ∧ 0 < total x.1 ∧
      ∀ s σ v, S44.cell s x σ = some v →
        wholeLen v.duo = ENNReal.ofReal (total v.duo.1) ∧ 0 < total v.duo.1 := by
  have hroot : ∀ᵐ x ∂S44.duoLaw, x.1 ∈ P467.G0 :=
    Measure.quasiMeasurePreserving_fst.ae P467.ae_G2
  filter_upwards [hroot, P626.cells_G0 c1 c2] with x hx hc
  exact ⟨(fit_lengths (P467.fit hx)).1, (fit_lengths (P467.fit hx)).2,
    fun s σ v hv => fit_lengths (P467.fit (hc s σ v hv))⟩

theorem rho_total {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ q, f (q.1 + q.2) ∂P467.rho 2 =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * f l := by
  have mg : Measurable (fun q : ℝ × ℝ => f (q.1 + q.2)) :=
    mf.comp (measurable_fst.add measurable_snd)
  rw [P467.int_two mg, P281.quad_int mg]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  have he : ∀ u : ℝ, l * (1 - u) + l * u = l := fun u => by ring
  simp only [he]
  simp

theorem total_integral {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, f (total x.1) ∂S44.duoLaw =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * f l := by
  change ∫⁻ x, f (total x.1) ∂S41.D2.prod _ = _
  have mg : AEMeasurable (fun x : HField × HField => f (total x.1))
      (S41.D2.prod (gffLaw hWin (fun _ => 0))) :=
    ((mf.comp measurable_total).comp measurable_fst).aemeasurable
  rw [lintegral_prod _ mg]
  simp only [lintegral_const, measure_univ, mul_one]
  have he := lintegral_map (mf.comp (measurable_fst.add measurable_snd)) P467.measurable_sl
    (μ := S41.D2)
  rw [show S41.D2.map (S41.sideLens 2) = P467.rho 2 from
    P467.map_sl (Or.inl rfl)] at he
  exact he.symm.trans (rho_total mf)

theorem whole {f : ℝ → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, f (total x.1) * wholeLen x ^ 2 ∂S44.duoLaw =
      ∫⁻ l in Ioi (0 : ℝ), f l * ENNReal.ofReal l := by
  have hroot : ∀ᵐ x ∂S44.duoLaw, x.1 ∈ P467.G0 :=
    Measure.quasiMeasurePreserving_fst.ae P467.ae_G2
  have he : (fun x => f (total x.1) * wholeLen x ^ 2) =ᵐ[S44.duoLaw]
      fun x => f (total x.1) * ENNReal.ofReal (total x.1) ^ 2 :=
    hroot.mono fun x hx => by
      change f (total x.1) * wholeLen x ^ 2 = _
      rw [show wholeLen x = ENNReal.ofReal (total x.1) from
        (fit_lengths (P467.fit hx)).1]
  have mg : Measurable (fun l : ℝ => f l * ENNReal.ofReal l ^ 2) :=
    mf.mul (measurable_id.ennreal_ofReal.pow_const (2 : ℕ))
  rw [lintegral_congr_ae he, total_integral mg]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  have hz : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  change ENNReal.ofReal l⁻¹ * (f l * ENNReal.ofReal l ^ 2) = f l * ENNReal.ofReal l
  rw [ENNReal.ofReal_inv_of_pos hl, pow_two]
  calc
    (ENNReal.ofReal l)⁻¹ * (f l * (ENNReal.ofReal l * ENNReal.ofReal l)) =
        f l * ((ENNReal.ofReal l)⁻¹ * ENNReal.ofReal l) * ENNReal.ofReal l := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top, mul_one]

theorem rho_avoids {N : Set ℝ} (mN : MeasurableSet N) (hN : volume N = 0) :
    ∀ᵐ q ∂P467.rho 2, q.1 + q.2 ∉ N := by
  have mf : Measurable (N.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mN
  have he := rho_total mf
  have hn : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), l ∉ N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN)
  have h0 : ∫⁻ q, N.indicator (1 : ℝ → ℝ≥0∞) (q.1 + q.2) ∂P467.rho 2 = 0 := by
    rw [he]
    exact (lintegral_congr_ae (hn.mono fun l hl => by
      rw [indicator_of_notMem hl, mul_zero])).trans lintegral_zero
  filter_upwards [(lintegral_eq_zero_iff (mf.comp (measurable_fst.add measurable_snd))).1 h0]
    with q hq hmem
  change N.indicator (1 : ℝ → ℝ≥0∞) (q.1 + q.2) = 0 at hq
  rw [indicator_of_mem hmem] at hq
  exact one_ne_zero hq

theorem null_lengths (c1 : S41.C1) (c2 : S41.C2)
    (N : Set ℝ) (mN : MeasurableSet N) (hN : volume N = 0) :
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → total v.duo.1 ∉ N := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_
  by_cases hσ : σ = []
  · subst σ
    exact ae_of_all _ fun x v hv => by simp [S44.cell] at hv
  · filter_upwards [P610.cell_lengths_transfer c1 c2 s hσ (rho_avoids mN hN),
      P467.tree_ok c1 c2] with x hx ht v hv
    apply hx (P467.nd v)
    rw [← P467.cell_mc ht s hσ, hv]
    rfl

theorem perimeters : Perimeters := by
  intro c1 c2
  exact ⟨fun _ mf => whole mf, lengths c1 c2, null_lengths c1 c2⟩

end CriticalFK.P888
#print axioms CriticalFK.P888.perimeters
