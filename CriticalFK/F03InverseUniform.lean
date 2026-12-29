import CriticalFK.F03InverseGeometry

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

def fiberFilter (l : Filter ℂ) (S : ℂ → ℂ → Prop) : Filter (ℂ × ℂ) :=
  comap Prod.fst l ⊓ 𝓟 {p | S p.1 p.2}

lemma fiber_fst_tendsto (l : Filter ℂ) (S : ℂ → ℂ → Prop) :
    Tendsto Prod.fst (fiberFilter l S) l := tendsto_comap.mono_left inf_le_left

lemma fiber_eventually_mem (l : Filter ℂ) (S : ℂ → ℂ → Prop) :
    ∀ᶠ p in fiberFilter l S, S p.1 p.2 :=
  (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right

lemma fiber_eventually_iff {l : Filter ℂ} {S P : ℂ → ℂ → Prop} :
    (∀ᶠ p in fiberFilter l S, P p.1 p.2) ↔ ∀ᶠ z in l, ∀ w, S z w → P z w := by
  simp only [fiberFilter, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with z hz w hw
    exact hz (z, w) rfl hw
  · intro h
    filter_upwards [h] with z hz p hp hs
    simpa only [hp] using hz p.2 (by simpa only [hp] using hs)

lemma sector_punctured_le (ε : ℝ) : sectorFilter ε ≤ 𝓝[≠] (0 : ℂ) := by
  exact nhdsWithin_mono _ fun z hz => hz.1

lemma annulus_uniform_derivative (ε : ℝ) :
    ∀ᶠ z in sectorFilter ε, ∀ w, inverseAnnulus z w → w ∈ Complex.slitPlane →
      complexJplus w ≠ 0 ∧ DifferentiableAt ℂ deltaOfSigma w ∧
      ‖1 - deriv deltaOfSigma w / ((radialLog z : ℂ)^2 / 4)‖ ≤ 1 / 4 := by
  let S := fun z w => inverseAnnulus z w ∧ w ∈ Complex.slitPlane
  let l := fiberFilter (sectorFilter ε) S
  have hd : Tendsto (fun p : ℂ × ℂ => p.1) l (𝓝[≠] 0) :=
    (fiber_fst_tendsto _ _).mono_right (sector_punctured_le ε)
  have ha : ∀ᶠ p in l, inverseAnnulus p.1 p.2 :=
    (fiber_eventually_mem _ _).mono fun p hp => hp.1
  have hs : ∀ᶠ p in l, p.2 ∈ Complex.slitPlane :=
    (fiber_eventually_mem _ _).mono fun p hp => hp.2
  have hw := annulus_punctured_tendsto hd ha
  have hp : ∀ᶠ p in l, complexJplus p.2 ≠ 0 :=
    (complexJplus_tendsto_zero.comp (hw.mono_right nhdsWithin_le_nhds)).eventually
      (eventually_ne_nhds (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub ((annulus_deriv_ratio hd ha hs).const_mul 4)
  have he : ∀ᶠ p in l,
      ‖1 - deriv deltaOfSigma p.2 / ((radialLog p.1 : ℂ)^2 / 4)‖ ≤ 1 / 4 := by
    have hh : Tendsto (fun p : ℂ × ℂ => 1 - 4 *
        (deriv deltaOfSigma p.2 / (radialLog p.1 : ℂ)^2)) l (𝓝 0) := by
      convert! h using 1 <;> norm_num
    filter_upwards [hh.eventually (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1/4))]
      with p hpi
    have heq : 1 - deriv deltaOfSigma p.2 / ((radialLog p.1 : ℂ)^2 / 4) =
        1 - 4 * (deriv deltaOfSigma p.2 / (radialLog p.1 : ℂ)^2) := by ring
    rw [heq]
    exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hpi)
  have hall : ∀ᶠ p in l, complexJplus p.2 ≠ 0 ∧ DifferentiableAt ℂ deltaOfSigma p.2 ∧
      ‖1 - deriv deltaOfSigma p.2 / ((radialLog p.1 : ℂ)^2 / 4)‖ ≤ 1 / 4 := by
    filter_upwards [hs, hp, he] with p hps hpp hpe
    exact ⟨hpp, (deltaOfSigma_hasDerivAt hps hpp).differentiableAt, hpe⟩
  have hall' := (fiber_eventually_iff (l := sectorFilter ε) (S := S)
    (P := fun z w => complexJplus w ≠ 0 ∧ DifferentiableAt ℂ deltaOfSigma w ∧
      ‖1 - deriv deltaOfSigma w / ((radialLog z : ℂ)^2 / 4)‖ ≤ 1 / 4)).mp hall
  filter_upwards [hall'] with z hz w haw hsw
  exact hz w ⟨haw, hsw⟩

lemma annulus_roots_ratio {ι : Type*} {l : Filter ι} {d w : ι → ℂ}
    (hd : Tendsto d l (𝓝[≠] 0)) (ha : ∀ᶠ i in l, inverseAnnulus (d i) (w i))
    (hr : ∀ᶠ i in l, deltaOfSigma (w i) = d i) :
    Tendsto (fun i => w i / inverseCenter (d i)) l (𝓝 1) := by
  have h := ((annulus_delta_ratio hd ha).const_mul 4).inv₀ (by norm_num : (4 : ℂ)*(1/4) ≠ 0)
  have hw := annulus_punctured_tendsto hd ha
  have he : (fun i => (4 * (deltaOfSigma (w i) / (w i * (radialLog (d i) : ℂ)^2)))⁻¹)
      =ᶠ[l] (fun i => w i / inverseCenter (d i)) := by
    filter_upwards [hr, hd.eventually self_mem_nhdsWithin, hw.eventually self_mem_nhdsWithin,
      (punctured_radialLog_tendsto.comp hd).eventually_gt_atTop 0]
      with i hi hdi hwi hLi
    dsimp only [Function.comp_def] at hLi
    have hd0 : d i ≠ 0 := hdi
    have hw0 : w i ≠ 0 := hwi
    rw [hi]
    dsimp [inverseCenter]
    field_simp [hd0, hw0, Complex.ofReal_ne_zero.mpr hLi.ne']
  convert! h.congr' he using 1 <;> norm_num

lemma annulus_uniform_root_localization (ε : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ z in sectorFilter ε, ∀ w, inverseAnnulus z w → deltaOfSigma w = z →
      ‖w - inverseCenter z‖ < κ * ‖inverseCenter z‖ := by
  let S := fun z w => inverseAnnulus z w ∧ deltaOfSigma w = z
  let l := fiberFilter (sectorFilter ε) S
  have hd : Tendsto (fun p : ℂ × ℂ => p.1) l (𝓝[≠] 0) :=
    (fiber_fst_tendsto _ _).mono_right (sector_punctured_le ε)
  have ha : ∀ᶠ p in l, inverseAnnulus p.1 p.2 :=
    (fiber_eventually_mem _ _).mono fun p hp => hp.1
  have hr : ∀ᶠ p in l, deltaOfSigma p.2 = p.1 :=
    (fiber_eventually_mem _ _).mono fun p hp => hp.2
  have hratio := annulus_roots_ratio hd ha hr
  have hall : ∀ᶠ p in l, ‖p.2 - inverseCenter p.1‖ < κ * ‖inverseCenter p.1‖ := by
    filter_upwards [hratio.eventually (ball_mem_nhds 1 hκ),
      hd.eventually self_mem_nhdsWithin,
      (punctured_radialLog_tendsto.comp hd).eventually_gt_atTop 0] with p hp hz hL
    have hb := inverseCenter_ne_zero hz hL.ne'
    have he : p.2 / inverseCenter p.1 - 1 = (p.2 - inverseCenter p.1) / inverseCenter p.1 := by
      field_simp
    simp only [mem_ball, dist_eq_norm] at hp
    rw [he, norm_div] at hp
    exact (div_lt_iff₀ (norm_pos_iff.mpr hb)).mp hp
  have hall' := (fiber_eventually_iff (l := sectorFilter ε) (S := S)
    (P := fun z w => ‖w - inverseCenter z‖ < κ * ‖inverseCenter z‖)).mp hall
  filter_upwards [hall'] with z hz w haw hrw
  exact hz w ⟨haw, hrw⟩

end CriticalFK.F03
