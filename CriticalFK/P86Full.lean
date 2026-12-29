import CriticalFK.P86Tests
import MoT.S03A2G

/-!
# P86, part 6: the limit of the averages along ALL scales, not only the dyadic ones

`Full γ J h`: the averages over `n < s < 2n` converge vaguely along all `n`, and the end bands around `N`, `2N` vanish as the real number
`N` tends to infinity. The library has this along `2^j` only (`EdgeEvent`). Here: it is stable under continuous additions and gluing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03A2 MoT.S03A1B
open scoped ENNReal Real

namespace CriticalFK.P86

variable {U : Window} {J : Set ℝ} {γ : ℝ} {h : Fld U}

/-- The end bands, at the real scale `N`. -/
def bandN (γ : ℝ) (h : Fld U) (M : ℝ) (K : Set ℝ) (N : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal N)⁻¹ * ∫⁻ s in ends M N, ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x)

structure Full (γ : ℝ) (J : Set ℝ) (h : Fld U) : Prop where
  lim : ∃ ν, Vg J (fun n => edgeApp γ h n) ν
  bands : ∀ (M : ℝ) (K : Set ℝ), IsCompact K → K ⊆ J → Tendsto (bandN γ h M K) atTop (𝓝 0)

theorem app_restrict (h : Fld U) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) : (edgeApp γ h n).restrict K =
    (volume.restrict K).withDensity fun t => ENNReal.ofReal ((edgeS γ).den h n t) := by
  unfold edgeApp Sch.den
  rw [restrict_withDensity hK.measurableSet]
  simp only [edgeS_D]

theorem app_locFin (hJ : FlatEdge U J) (h : Fld U) : LocFin J fun n => edgeApp γ h n := fun K hK hKJ => by
  filter_upwards [(edgeS γ).den_bdd h (edgeS_fits γ hJ) hK hKJ] with n ⟨C, hC⟩
  rw [← Measure.restrict_apply_univ, app_restrict h hK n, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal (hC t ht)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem ends_largeN (M s₀ : ℝ) : ∀ᶠ N : ℝ in atTop, ∀ s ∈ ends M N, s₀ ≤ s := by
  filter_upwards [eventually_ge_atTop (s₀ + M), eventually_ge_atTop 0] with N hN h0 s hs
  rcases hs with hs | hs <;> linarith [hs.1]

/-- The limit is the length. -/
theorem Full.vg (H : Full γ J h) (hJ : FlatEdge U J) : Vg J (fun n => edgeApp γ h n) (edgeLen γ J h) := by
  obtain ⟨ν, hν⟩ := H.lim
  have h1 : Vg J (edgeSeq γ h) ν := ⟨hν.1, hν.2.1, fun f hf hfc hfJ => (hν.2.2 f hf hfc hfJ).comp two_pow_atTop⟩
  rw [(edgeLen_spec h1).unique hJ.1 h1]
  exact hν

theorem Full.add (hJ : FlatEdge U J) (H : Full γ J h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)) :
    Full γ J (h + regular U u) := by
  have hF := edgeS_fits γ hJ
  have hw : ContinuousOn (fun t : ℝ => Real.exp ((edgeS γ).lam * u ((edgeS γ).e t))) J := Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (hu.comp (edgeS γ).cont_e.continuousOn fun t ht => Or.inr (mem_image_of_mem _ ht)))
  constructor
  · obtain ⟨ν, hν⟩ := H.lim
    refine ⟨_, hν.weyl hJ.1 hw (fun t => (Real.exp_pos _).le) (ρ := volume) (app_locFin hJ h) fun K hK hKJ ε hε => ?_⟩
    filter_upwards [(edgeS γ).den_add h hF hu hK hKJ hε] with n hn
    exact ⟨_, _, (edgeS γ).meas_den h _, (edgeS γ).meas_den _ _, (edgeS γ).den_nonneg h _, (edgeS γ).den_nonneg _ _,
      app_restrict h hK n, app_restrict _ hK n, ae_of_all _ hn⟩
  · intro M K hK hKJ
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((edgeS γ).dens_add h hF hu hK hKJ one_pos)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKJ)
    have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C + 1)) (H.bands M K hK hKJ) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ends_largeN M s₀] with N hN
    unfold bandN
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurable_ends _ _) fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hK.measurableSet fun t ht => ?_
    have hD := dens_nonneg γ h s t
    have h1 := (abs_le.1 (hs₀ s (hN s hs) t ht).2).2
    rw [edgeS_D, edgeS_D] at h1
    have h2 := (le_abs_self _).trans (hC t ht)
    have hC0 : 0 ≤ C + 1 := by have := (norm_nonneg _).trans (hC t ht); linarith
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := mul_le_mul_of_nonneg_right h2 hD
    linarith

theorem Full.glue (hJ : FlatEdge U J) {W : ℕ → Window} {B : ℕ → Set ℝ} (hW : ∀ i, W i ≤ U) (hB : ∀ i, FlatEdge (W i) (B i))
    (hJB : J ⊆ ⋃ i, B i) (H : ∀ i, Full γ (B i) (restrictField (W i) h)) : Full γ J h := by
  have hF := fun i => edgeS_fits γ (hB i)
  constructor
  · choose ν hν using fun i => (H i).lim
    have ho : ∀ i, IsOpen (B i ∩ J) := fun i => (hB i).1.inter hJ.1
    refine ⟨_, Vg.glue (V := fun i => B i ∩ J) (μ := fun i => (ν i).restrict (B i ∩ J)) ho (fun i => inter_subset_right)
      (fun x hx => ?_) (app_locFin hJ h) fun i => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hJB hx); exact mem_iUnion.2 ⟨i, hi, hx⟩
    · refine ((hν i).restrict (ho i) inter_subset_left).congr fun K hK hKB => ?_
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hF i).2 K hK (hKB.trans inter_subset_left))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop s₀] with n hn
      rw [app_restrict _ hK n, app_restrict h hK n]
      refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
      exact congrArg ENNReal.ofReal ((edgeS γ).den_window (hW i) h fun s hs => hs₀ s (hn.trans hs) t ht)
  · intro M K hK hKJ
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover B (fun i => (hB i).1) (hKJ.trans hJB)
    obtain ⟨L, hL, hLB, rfl⟩ := hK.finite_compact_cover t B (fun i _ => (hB i).1) ht
    have h0 := tendsto_finsetSum t fun i _ => (H i).bands M (L i) (hL i) (hLB i)
    rw [Finset.sum_const_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
    have h1 : ∀ i ∈ t, ∀ᶠ N : ℝ in atTop, ∀ s ∈ ends M N, ∀ x ∈ L i, (s, x) ∈ (edgeS γ).ok (W i) := fun i _ => by
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hF i).2 (L i) (hL i) (hLB i))
      filter_upwards [ends_largeN M s₀] with N hN s hs x hx using hs₀ s (hN s hs) x hx
    filter_upwards [(eventually_all_finset t).2 h1] with N hN
    unfold bandN
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    have hm : ∀ i, Measurable fun s => ∫⁻ x in L i, ENNReal.ofReal (edgeDens γ (restrictField (W i) h) s x) := fun i => by
      have := meas_band (edgeS γ) volume (restrictField (W i) h) (L i)
      simpa only [edgeS_D] using this
    rw [← lintegral_finsetSum _ fun i _ => hm i]
    refine setLIntegral_mono' (measurable_ends _ _) fun s hs => ?_
    refine (lint_biUnion_le t L _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine setLIntegral_mono' (hL i).measurableSet fun x hx => ?_
    rw [← edgeS_D, ← edgeS_D, (edgeS γ).D_window (hW i) h (hN i hi s hs x hx)]

end CriticalFK.P86
