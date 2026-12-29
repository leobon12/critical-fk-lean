import CriticalFK.P1206Trace
import CriticalFK.P1065Field

/-! P1206, 7: every lift is read by a lift of the moved field, and the moved field
determines the old one. Both use removal of one point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace CriticalFK.P1206
open S10 P801 P1018 P1183 LQGMetric P1065

theorem smallCarpet_pt (q : ℂ) : SmallCarpet ⊤ ({q} : Set ℂ) := by
  intro K _ _
  refine ⟨Real.pi, 2, Real.pi_pos, two_pos, 0, fun n _ => ?_⟩
  have hsub : {z : ℂ | ∃ w ∈ ({q} : Set ℂ) ∩ K, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ⊆
      Metric.ball q ((2 : ℝ) ^ (-(n : ℤ))) := by
    rintro z ⟨w, ⟨hw, _⟩, hz⟩
    rw [mem_singleton_iff.1 hw] at hz
    exact hz
  refine (measure_mono hsub).trans ?_
  rw [Complex.volume_ball]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have he : Real.rpow 2 (-(n : ℝ) * 2) = ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 := by
    change (2 : ℝ) ^ (-(n : ℝ) * 2) = _
    rw [Real.rpow_mul (by norm_num), show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast]
    exact_mod_cast Real.rpow_natCast _ 2
  rw [he, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h2.le]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

theorem reads_psh {g : Generator} {h k : PlaneField} {d : ℝ} (hr : P1198.Reads g h k d)
    (χ : Test PP) : k (up χ) = h (psh g χ) + d * mass (up χ) := by
  obtain ⟨P, hs, hval, happ⟩ := hr
  let φ : Test deletedPlane := ⟨χ, χ.contDiff, χ.hasCompactSupport, fun z hz => by
    show z ∈ points deletedPlane
    rw [Lib.N35_1.points_deletedPlane]
    exact mem_PP.1 (χ.tsupport_subset hz)⟩
  have e1 : asTest ⊤ φ = up χ := by
    ext z
    rw [up_apply]
    exact Lib.N4_7.asTest_apply (le_top : deletedPlane ≤ ⊤) φ z
  have e2 : P φ = psh g χ := by
    refine psh_unique g χ _ (image_eq_zero_of_notMem_tsupport fun h1 => ?_) fun z hz => ?_
    · obtain ⟨z, hz, he⟩ := hs φ h1
      rw [Lib.N35_1.points_deletedPlane] at hz
      exact hz (P1198.back_injective g he)
    · exact hval φ z (by rw [Lib.N35_1.points_deletedPlane]; exact hz)
  have e3 : mass φ = mass (up χ) := by
    unfold mass
    rw [coe_up]
    rfl
  rw [← e1, happ, e2, e3, e1]

/-- **A lift is read by a lift.** -/
theorem lift_read {g : Generator} {J J' : AuxiliaryField} {h : PlaneField} (hh : IsRealLift J h)
    (hreg : P1065.Regular J') (hJ : chartPart J' = chartTransport g J) :
    ∃ k, Ext g h k ∧ IsRealLift J' k := by
  have h1 : IsRealLift J' J'.rep := Lib.N21_2.reduce_rep commonPeriod_pos J'
  have h2 : ChartLift (chartTransport g J) J'.rep := hJ
  obtain ⟨m, hr⟩ := P1198.exists_reads g hh h2
  have h3 : IsRealLift J' (shift J'.rep (((-m : ℤ) : ℝ) * commonPeriod)) :=
    (Lib.N21_2.reduce_eq_iff.2 ⟨-m, rfl⟩ : reduceField commonPeriod J'.rep = _).symm.trans h1
  refine ⟨_, Ext.of_reg (hreg _ h3) fun χ => ?_, h3⟩
  rw [Lib.N21_2.shift_apply, reads_psh hr]
  push_cast; ring

theorem fwd_conf (g : Generator) : IsConformalBijection (P1198.fwd g) (offq g) PP := by
  refine ⟨fun w hw => ?_, fun w hw => mem_PP.2 (fwd_ne hw),
    (Function.LeftInverse.injective (P1198.back_fwd g)).injOn,
    fun z hz => ⟨g.backCoord z, (conf g).2.mapsTo hz, P1198.fwd_back g z⟩⟩
  cases g with
  | affine a b ha =>
    exact ((differentiableAt_id.const_mul a).add_const b).differentiableWithinAt
  | inversion =>
    refine (P1198.fwd_diff .inversion fun h => hw ?_).differentiableWithinAt
    rw [h]
    exact (inv_zero (G₀ := ℂ)).symm

/-- Every test away from the old point is a push. -/
theorem psh_surj (g : Generator) (φ : PlaneTest) (h : q0 g ∉ tsupport φ) :
    ∃ χ : Test PP, psh g χ = φ := by
  let φ' : Test (offq g) := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz h1 => h (h1 ▸ hz)⟩
  refine ⟨confPushTest (fwd_conf g) φ', (psh_unique g _ φ
    (image_eq_zero_of_notMem_tsupport h) fun z hz => ?_).symm⟩
  have hw : g.backCoord z ∈ points (offq g) := (conf g).2.mapsTo (mem_PP.2 hz)
  have h1 := (Lib.N21_2Fin.isPush_confPushTest (fwd_conf g) φ').2 _ hw
  rw [P1198.fwd_back] at h1
  have h2 : deriv (P1198.fwd g) (g.backCoord z) * deriv g.backCoord z = 1 := by
    have h3 : DifferentiableAt ℂ (P1198.fwd g) (g.backCoord z) :=
      (fwd_conf g).1.differentiableAt ((offq g).isOpen.mem_nhds hw)
    rw [← deriv_comp z h3 (P1198.back_diff g hz),
      show P1198.fwd g ∘ g.backCoord = id from funext (P1198.fwd_back g), deriv_id]
  have h4 : ‖deriv (P1198.fwd g) (g.backCoord z)‖ * ‖deriv g.backCoord z‖ = 1 := by
    rw [← norm_mul, h2, norm_one]
  show φ' (g.backCoord z) * _ = _
  rw [← h1, mul_assoc, ← mul_pow, h4, one_pow, mul_one]

/-- **The moved field determines the field.** -/
theorem chart_inj {g : Generator} {J₁ J₂ J' : AuxiliaryField} (h₁ : P1065.Regular J₁)
    (h₂ : P1065.Regular J₂) (e₁ : chartPart J' = chartTransport g J₁)
    (e₂ : chartPart J' = chartTransport g J₂) : J₁ = J₂ := by
  have l₁ : IsRealLift J₁ J₁.rep := Lib.N21_2.reduce_rep commonPeriod_pos J₁
  have l₂ : IsRealLift J₂ J₂.rep := Lib.N21_2.reduce_rep commonPeriod_pos J₂
  obtain ⟨m, hm⟩ := P1198.exists_reads (k := J'.rep) g l₁ e₁
  obtain ⟨n, hn⟩ := P1198.exists_reads (k := J'.rep) g l₂ e₂
  have h3 : IsRealLift J₁ (shift J₁.rep (((m - n : ℤ) : ℝ) * commonPeriod)) :=
    (Lib.N21_2.reduce_eq_iff.2 ⟨m - n, rfl⟩ : reduceField commonPeriod J₁.rep = _).symm.trans l₁
  have h4 : shift J₁.rep (((m - n : ℤ) : ℝ) * commonPeriod) = J₂.rep := by
    apply P200.U6_1c_removal_of ⊤ {q0 g} isClosed_singleton (smallCarpet_pt _) _ _
      (h₁ _ h3) (h₂ _ l₂)
    intro φ hφ
    obtain ⟨χ, hχ⟩ := psh_surj g φ fun h => disjoint_left.1 hφ h rfl
    have h5 := (reads_psh hm χ).symm.trans (reads_psh hn χ)
    rw [Lib.N21_2.shift_apply, ← hχ, mass_psh]
    push_cast
    linarith
  rw [← h3, h4, l₂]

local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩

theorem measurable_mv (g : Generator) :
    Measurable fun J : AuxiliaryField => full (chartTransport g J) :=
  measurable_full.comp (P1063.measurable_chartTransport g)

theorem map_mv (g : Generator) :
    auxiliaryLaw.map (fun J => full (chartTransport g J)) = auxiliaryLaw := by
  have h := (Measure.map_map (μ := auxiliaryLaw) measurable_full
    (P1063.measurable_chartTransport g)).symm
  rw [P1063.map_chartTransport, map_full] at h
  exact h

theorem ae_part (g : Generator) :
    ∀ᵐ J ∂auxiliaryLaw, chartPart (full (chartTransport g J)) = chartTransport g J := by
  have := chartPart_full
  rw [← P1063.map_chartTransport g] at this
  exact ae_of_ae_map (P1063.measurable_chartTransport g).aemeasurable this

theorem ae_reg (g : Generator) :
    ∀ᵐ J ∂auxiliaryLaw, P1065.Regular (full (chartTransport g J)) := by
  have h : ∀ᵐ J ∂auxiliaryLaw.map (fun J => full (chartTransport g J)), P1065.Regular J := by
    rw [map_mv]
    exact P202.ae_lift_regular
  exact ae_of_ae_map (measurable_mv g).aemeasurable h

/-- A measurable recovery of the old field. -/
theorem exists_back (g : Generator) : ∃ E : AuxiliaryField → AuxiliaryField, Measurable E ∧
    ∀ᵐ J ∂auxiliaryLaw, E (full (chartTransport g J)) = J := by
  have h0 : ∀ᵐ J ∂auxiliaryLaw, P1065.Regular J ∧
      chartPart (full (chartTransport g J)) = chartTransport g J :=
    P202.ae_lift_regular.and (ae_part g)
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h0)
  obtain ⟨E, hE, h⟩ := measurableEmbedding_of_injOn (measurable_mv g) hTm.compl
    (fun x hx y hy hxy => by
      have h1 := not_not.1 fun hp => hx (hT hp)
      have h2 := not_not.1 fun hp => hy (hT hp)
      exact chart_inj h1.1 h2.1 h1.2 ((congrArg chartPart hxy).trans h2.2))
  exact ⟨E, hE, (measure_eq_zero_iff_ae_notMem.1 hT0).mono h⟩

end CriticalFK.P1206
