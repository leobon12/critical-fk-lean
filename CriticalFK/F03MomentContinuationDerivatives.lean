import CriticalFK.F03InverseCompositions

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def inverseQ (z : ℂ) : ℂ := ellipticQ (singularInverse z)
def inverseV (z : ℂ) : ℂ := 1 / (complexJplus (singularInverse z) * complexJminus (singularInverse z))

def momentContinuation : ℂ → ℂ := secondMomentCandidate singularInverse

def momentFirst (z : ℂ) : ℂ :=
  8 / (1 - z)^2 - (16 / 3) * inverseQ z / (1 - z)^3 + 8 * inverseV z / (1 - z)^2

def momentSecond (z : ℂ) : ℂ :=
  16 / (1 - z)^3 - 16 * inverseQ z / (1 - z)^4 + 32 * inverseV z / (1 - z)^3 +
    8 * deriv inverseV z / (1 - z)^2

lemma inverseQ_hasDerivAt {z : ℂ} (hr : InverseRoot z (singularInverse z))
    (hd : HasDerivAt singularInverse (deriv deltaOfSigma (singularInverse z))⁻¹ z)
    (h1 : singularInverse z ≠ 1) (hm : complexJminus (singularInverse z) ≠ 0) :
    HasDerivAt inverseQ (-3 * inverseV z) z := by
  have h := (ellipticQ_hasDerivAt hr.mem_slit h1 hr.plus_ne hm).comp z hd
  convert! h using 1
  dsimp [inverseV]
  field_simp [hr.deriv_ne]

lemma inverseV_hasDerivAt {z : ℂ} (hr : InverseRoot z (singularInverse z))
    (hd : DifferentiableAt ℂ singularInverse z) (hm : complexJminus (singularInverse z) ≠ 0) :
    HasDerivAt inverseV
      (-(deriv complexJplus (singularInverse z) * complexJminus (singularInverse z) +
        complexJplus (singularInverse z) * deriv complexJminus (singularInverse z)) *
        deriv singularInverse z /
        (complexJplus (singularInverse z) * complexJminus (singularInverse z))^2) z := by
  have hp := (complexJplus_hasDerivAt hr.mem_slit).differentiableAt.hasDerivAt.comp z hd.hasDerivAt
  have hm' := (complexJminus_hasDerivAt hr.mem_slit).differentiableAt.hasDerivAt.comp z hd.hasDerivAt
  convert! (hp.mul hm').inv (mul_ne_zero hr.plus_ne hm) using 1
  · funext w
    simp only [inverseV, one_div, Pi.inv_apply, Pi.mul_apply, Function.comp_def]
  · dsimp only [Pi.mul_apply, Function.comp_def]
    ring

lemma momentContinuation_hasDerivAt {z : ℂ} (hz : z ≠ 1)
    (hQ : HasDerivAt inverseQ (-3 * inverseV z) z) :
    HasDerivAt momentContinuation (momentFirst z) z := by
  have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h := ((hasDerivAt_const z (8 : ℂ)).div hd h1).sub
    ((hQ.const_mul (8/3)).div (hd.fun_pow 2) (pow_ne_zero 2 h1))
  convert! h using 1
  · funext w
    exact secondMomentCandidate_eq singularInverse w
  · dsimp [momentFirst, inverseQ]
    field_simp [h1]
    ring

lemma momentFirst_hasDerivAt {z : ℂ} (hz : z ≠ 1)
    (hQ : HasDerivAt inverseQ (-3 * inverseV z) z) (hV : DifferentiableAt ℂ inverseV z) :
    HasDerivAt momentFirst (momentSecond z) z := by
  have hd : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h := (((hasDerivAt_const z (8 : ℂ)).div (hd.fun_pow 2) (pow_ne_zero 2 h1)).sub
    ((hQ.const_mul (16/3)).div (hd.fun_pow 3) (pow_ne_zero 3 h1))).add
    ((hV.hasDerivAt.const_mul 8).div (hd.fun_pow 2) (pow_ne_zero 2 h1))
  convert! h using 1
  dsimp [momentSecond]
  field_simp [h1]
  ring

lemma inverse_Jminus_eventually_ne {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, complexJminus (singularInverse z) ≠ 0 := by
  have h := (inverse_Jminus_log_limit hε hεπ).eventually
    (eventually_ne_nhds (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
  filter_upwards [h] with z hz
  exact fun he => hz (by rw [he, zero_div])

lemma inverseQV_eventually_derivatives {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε,
      HasDerivAt inverseQ (-3 * inverseV z) z ∧ DifferentiableAt ℂ inverseV z := by
  have hs := (singularInverse_punctured_tendsto hε hεπ).mono_right nhdsWithin_le_nhds
  filter_upwards [singularInverse_eventually_spec hε hεπ,
    singularInverse_eventually_hasDerivAt hε hεπ, inverse_Jminus_eventually_ne hε hεπ,
    hs.eventually (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1))] with z hr hd hm h1
  exact ⟨inverseQ_hasDerivAt hr hd h1 hm,
    (inverseV_hasDerivAt hr hd.differentiableAt hm).differentiableAt⟩

lemma momentContinuation_eventually_derivatives {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, HasDerivAt momentContinuation (momentFirst z) z ∧
      HasDerivAt momentFirst (momentSecond z) z := by
  filter_upwards [inverseQV_eventually_derivatives hε hεπ,
    (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ 1)).filter_mono nhdsWithin_le_nhds] with z h hz
  exact ⟨momentContinuation_hasDerivAt hz h.1, momentFirst_hasDerivAt hz h.1 h.2⟩

lemma momentContinuation_eventually_secondDeriv {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, deriv (deriv momentContinuation) z = momentSecond z := by
  obtain ⟨R, hR, hder⟩ := sector_eventually_radius (momentContinuation_eventually_derivatives hε hεπ)
  filter_upwards [smallSector_eventually ε hR] with z hz
  have he : deriv momentContinuation =ᶠ[𝓝 z] momentFirst := by
    filter_upwards [smallSector_mem_nhds hε hz] with w hw
    exact (hder w hw).1.deriv
  exact ((hder z hz).2.congr_of_eventuallyEq he).deriv

end CriticalFK.F03
