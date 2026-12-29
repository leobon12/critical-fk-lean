import CriticalFK.P75PVDomain
import CriticalFK.P75DiskDensityModulus
import CriticalFK.P76PVShift
import CriticalFK.F03PVRegularization

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma criticalUnitDensity_hilbert {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (F03.truncatedHilbert 0 1 criticalUnitDensity t) (𝓝[>] 0)
      (𝓝 (π-π^2*sqrt t/2)) := by
  have h := F03.hilbert_const_mul (π^2) (critical_inversionDensity_hilbert t ht)
  have he : π^2*((2/π-sqrt t)/2) = π-π^2*sqrt t/2 := by field_simp
  rw [he] at h
  exact F03.hilbert_congr ht (fun x hx => by
    rw [← zeroExtendedDensity_eq hx]
    exact zeroExtendedDensity_eq_inversion hx) h

lemma diskDensity_square_piece {a b u : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : 0 < u) (hne : ∀ v ∈ Icc a b, v ≠ u) :
    (∫ v in a..b, (1/(v-u)+1/(v+u))*zeroDiskDensity v) =
      2*∫ s in a^2..b^2, criticalUnitDensity s/(s-u^2) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := b) (f := fun v : ℝ => v^2) (f' := fun v => 2*v)
    (g := fun s => criticalUnitDensity s/(s-u^2)) (by fun_prop)
    (by intro v _; convert! (hasDerivAt_id v).pow 2 using 1 <;> simp)
    (by intro v hv; rw [min_eq_left hab, max_eq_right hab] at hv; nlinarith [hv.1])
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hab] at hv
  have hv0 : 0 ≤ v := ha.trans hv.1
  have hm : v-u ≠ 0 := sub_ne_zero.mpr (hne v hv)
  have hp : v+u ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hv0 hu)
  have hs : v^2-u^2 ≠ 0 := by
    rw [show v^2-u^2 = (v-u)*(v+u) by ring]
    exact mul_ne_zero hm hp
  dsimp only [Function.comp_def]
  rw [zeroDiskDensity_eq ⟨hv0,hv.2.trans hb⟩, diskDensity_eq_unit hv0]
  field_simp
  <;> ring

def reflectedDisk (u : ℝ) : ℝ := ∫ v in (0:ℝ)..1, zeroDiskDensity v/(v+u)

lemma zeroDiskDensity_hilbert {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fullTruncatedHilbert zeroDiskDensity u) (𝓝[>] 0)
      (𝓝 (2*π-π^2*u-reflectedDisk u)) := by
  have hu2 : u^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1,hu.2]⟩
  have hlim := P76.asymmetric_of_hilbert criticalUnitDensity_continuous.continuousOn
    hu2 hu.1 (criticalUnitDensity_hilbert hu2)
  rw [sqrt_sq hu.1.le] at hlim
  have hri : IntervalIntegrable (fun v => zeroDiskDensity v/(v+u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact zeroDiskDensity_continuous.continuousOn.div (by fun_prop)
      (fun v hv => ne_of_gt (by linarith [hv.1,hu.1]))
  have hrlim := (F03.tendsto_split_integral hu hri).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have he : (fun ε => fullTruncatedHilbert zeroDiskDensity u ε) =ᶠ[𝓝[>] 0]
      (fun ε => 2*P76.asymmetricHilbert 0 1 criticalUnitDensity (u^2) u ε -
        ((∫ v in 0..u-ε, zeroDiskDensity v/(v+u))+
          ∫ v in u+ε..1, zeroDiskDensity v/(v+u))) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hu.1).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr hu.2)).filter_mono nhdsWithin_le_nhds]
        with ε hε hεu hε1
    change 0 < ε at hε
    have hl : (0:ℝ) ≤ u-ε := by linarith
    have hr : u+ε ≤ 1 := by linarith
    have hL := diskDensity_square_piece hl (by norm_num) (by linarith [hu.2]) hu.1
      (fun v hv => by linarith [hv.2])
    have hR := diskDensity_square_piece hr (by linarith [hu.1]) le_rfl hu.1
      (fun v hv => by linarith [hv.1])
    have hiL : IntervalIntegrable (fun v => zeroDiskDensity v/(v-u)) volume 0 (u-ε) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hl]
      exact zeroDiskDensity_continuous.continuousOn.div (by fun_prop)
        (fun v hv => ne_of_lt (by linarith [hv.2]))
    have hiR : IntervalIntegrable (fun v => zeroDiskDensity v/(v-u)) volume (u+ε) 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr]
      exact zeroDiskDensity_continuous.continuousOn.div (by fun_prop)
        (fun v hv => ne_of_gt (by linarith [hv.1]))
    have hrL := hri.mono_set' (show uIoc 0 (u-ε) ⊆ uIoc 0 1 by
      rw [uIoc_of_le hl,uIoc_of_le zero_le_one]; exact Ioc_subset_Ioc le_rfl (by linarith [hu.2]))
    have hrR := hri.mono_set' (show uIoc (u+ε) 1 ⊆ uIoc 0 1 by
      rw [uIoc_of_le hr,uIoc_of_le zero_le_one]; exact Ioc_subset_Ioc (by linarith [hu.1]) le_rfl)
    have hk : (fun v => (1/(v-u)+1/(v+u))*zeroDiskDensity v) =
        (fun v => zeroDiskDensity v/(v-u)+zeroDiskDensity v/(v+u)) := by funext v; ring
    rw [hk,intervalIntegral.integral_add hiL hrL] at hL
    rw [hk,intervalIntegral.integral_add hiR hrR] at hR
    rw [fullTruncatedHilbert_interval zeroDiskDensity_integrable zeroDiskDensity_support
      hu hε hεu hε1]
    unfold F03.truncatedHilbert P76.asymmetricHilbert
    norm_num only [zero_pow, one_pow] at hL hR
    rw [show (u-ε)^2 = u^2-2*u*ε+ε^2 by ring] at hL
    rw [show (u+ε)^2 = u^2+2*u*ε+ε^2 by ring] at hR
    linarith
  have h := ((hlim.const_mul 2).sub hrlim).congr' he.symm
  convert h using 1 <;> dsimp [reflectedDisk] <;> ring

end CriticalFK.P75
