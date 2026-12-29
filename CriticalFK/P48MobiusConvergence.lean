import CriticalFK.P48ParameterCalculus

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def mobiusChartCoeff (i j : Bool) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  if i then
    if j then ![v 3, v 2, v 1, v 0] else ![v 1, v 0, v 3, v 2]
  else
    if j then ![v 2, v 3, v 0, v 1] else v

theorem continuous_mobiusChartCoeff (i j : Bool) : Continuous (mobiusChartCoeff i j) := by
  cases i <;> cases j <;> unfold mobiusChartCoeff <;> simp only [Bool.false_eq_true,
    ite_false, ite_true] <;> fun_prop

theorem mobius_chart_coeff (v : Fin 4 → ℂ) (hv : v 0 * v 3 - v 1 * v 2 ≠ 0)
    (i j : Bool) :
    chartRead (fractional (v 0) (v 1) (v 2) (v 3)) i j =
      mobiusLocal (mobiusChartCoeff i j v 0) (mobiusChartCoeff i j v 1)
        (mobiusChartCoeff i j v 2) (mobiusChartCoeff i j v 3) ∧
    chartDomain (fractional (v 0) (v 1) (v 2) (v 3)) i j =
      {z | mobiusChartCoeff i j v 2 * z + mobiusChartCoeff i j v 3 ≠ 0} := by
  have hp (z : ℂ) : (if i then 1 else z) ≠ 0 ∨ (if i then z else 1) ≠ 0 := by
    cases i <;> simp
  constructor
  · funext z
    unfold chartRead
    rw [chartPoint_homogeneous, fractional_homogeneous _ _ _ _ _ _ (hp z),
      chartCoordinate_homogeneous _ _ _ (matrix_pair_ne _ _ _ _ _ _ hv (hp z))]
    cases i <;> cases j <;> simp [mobiusChartCoeff, mobiusLocal, add_comm]
  · ext z
    change fractional _ _ _ _ (chartPoint i z) ≠ chartPole j ↔ _
    rw [chartPoint_homogeneous, fractional_homogeneous _ _ _ _ _ _ (hp z),
      chartPole_homogeneous _ _ _ (matrix_pair_ne _ _ _ _ _ _ hv (hp z))]
    cases i <;> cases j <;> simp [mobiusChartCoeff, add_comm]

theorem mobiusLocal_parameter_convergence
    {v : ℕ → Fin 4 → ℂ} {w : Fin 4 → ℂ} (hv : Tendsto v atTop (𝓝 w))
    {K : Set ℂ} (hK : IsCompact K) (hw : ∀ z ∈ K, w 2 * z + w 3 ≠ 0) :
    (∀ᶠ n in atTop, ∀ z ∈ K, v n 2 * z + v n 3 ≠ 0) ∧
    ∀ m : ℕ, TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ m (mobiusLocal (v n 0) (v n 1) (v n 2) (v n 3)))
      (iteratedFDeriv ℝ m (mobiusLocal (w 0) (w 1) (w 2) (w 3))) atTop K := by
  let D : Set ((Fin 4 → ℂ) × ℂ) := {p | p.1 2 * p.2 + p.1 3 ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun (by fun_prop) continuous_const
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 4 → ℂ) × ℂ => (p.1 0 * p.2 + p.1 1) / (p.1 2 * p.2 + p.1 3)) D := by
    simp only [div_eq_mul_inv]
    apply ContDiffOn.mul
    · fun_prop
    · apply ContDiffOn.inv
      · fun_prop
      · exact fun _ hz => hz
  obtain ⟨U, hU, hwU, hUK⟩ := compact_parameter_neighborhood hD hK hw
  constructor
  · filter_upwards [hv (hU.mem_nhds hwU)] with n hn z hz
    exact hUK (show (v n, z) ∈ U ×ˢ K from ⟨hn, hz⟩)
  · intro m u hu
    exact hv (smooth_partial_uniform hD hF hK hw m u hu)

theorem fractional_smoothMapConvergence
    {v : ℕ → Fin 4 → ℂ} {w : Fin 4 → ℂ}
    (hn : ∀ᶠ n in atTop, v n 0 * v n 3 - v n 1 * v n 2 ≠ 0)
    (hw : w 0 * w 3 - w 1 * w 2 ≠ 0) (hv : Tendsto v atTop (𝓝 w)) :
    SmoothMapConvergence
      (fun n => fractional (v n 0) (v n 1) (v n 2) (v n 3))
      (fractional (w 0) (w 1) (w 2) (w 3)) := by
  intro i j K hK hKD
  have he := mobius_chart_coeff w hw i j
  rw [he.2] at hKD
  have hc := mobiusLocal_parameter_convergence
    ((continuous_mobiusChartCoeff i j).tendsto w |>.comp hv) hK hKD
  constructor
  · filter_upwards [hc.1, hn] with n hn' hdet
    rw [(mobius_chart_coeff (v n) hdet i j).2]
    exact hn'
  · intro m u hu
    filter_upwards [hc.2 m u hu, hn] with n h hdet z hz
    simpa only [he.1, (mobius_chart_coeff (v n) hdet i j).1, Function.comp_def] using h z hz

theorem smoothMapConvergence_congr {f f' : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (h : ∀ᶠ n in atTop, f n = f' n) (hf : SmoothMapConvergence f g) :
    SmoothMapConvergence f' g := by
  intro i j K hK hKg
  obtain ⟨hD, hC⟩ := hf i j K hK hKg
  constructor
  · filter_upwards [h, hD] with n hn hDn
    rwa [← hn]
  · intro m u hu
    filter_upwards [h, hC m u hu] with n hn hCn
    rwa [← hn]

theorem mobius_diffeomorphism_convergence
    {f : ℕ → Sphere ≃ₜ Sphere} {g : Sphere ≃ₜ Sphere}
    {v : ℕ → Fin 4 → ℂ} {w : Fin 4 → ℂ}
    (hn : ∀ᶠ n in atTop, v n 0 * v n 3 - v n 1 * v n 2 ≠ 0 ∧
      ∀ x, f n x = fractional (v n 0) (v n 1) (v n 2) (v n 3) x)
    (hw : w 0 * w 3 - w 1 * w 2 ≠ 0)
    (hg : ∀ x, g x = fractional (w 0) (w 1) (w 2) (w 3) x)
    (hv : Tendsto v atTop (𝓝 w)) : SmoothDiffeomorphismConvergence f g := by
  constructor
  · have h := fractional_smoothMapConvergence (hn.mono (fun _ h => h.1)) hw hv
    rw [← funext hg] at h
    exact smoothMapConvergence_congr (hn.mono (fun _ h => (funext h.2).symm)) h
  · let invc : (Fin 4 → ℂ) → Fin 4 → ℂ := fun a => ![a 3, -a 1, -a 2, a 0]
    have hdet (a : Fin 4 → ℂ) :
        invc a 0 * invc a 3 - invc a 1 * invc a 2 = a 0 * a 3 - a 1 * a 2 := by
      dsimp [invc]; ring
    have hi {a : Fin 4 → ℂ} (hd : a 0 * a 3 - a 1 * a 2 ≠ 0)
        (e : Sphere ≃ₜ Sphere) (he : ∀ x, e x = fractional (a 0) (a 1) (a 2) (a 3) x) :
        (e.symm : Sphere → Sphere) =
          fractional (invc a 0) (invc a 1) (invc a 2) (invc a 3) := by
      funext x
      have h := fractional_inverse (a 0) (a 1) (a 2) (a 3) hd (e.symm x)
      rw [← he, e.apply_symm_apply] at h
      exact h.symm
    have hic : Continuous invc := by dsimp [invc]; fun_prop
    have h := fractional_smoothMapConvergence
      (hn.mono (fun n h => by simpa only [Function.comp_def, hdet] using h.1))
      (show invc w 0 * invc w 3 - invc w 1 * invc w 2 ≠ 0 by rwa [hdet])
      (hic.tendsto w |>.comp hv)
    rw [← hi hw g hg] at h
    exact smoothMapConvergence_congr
      (hn.mono (fun n hn' => (hi hn'.1 (f n) hn'.2).symm)) h

end CriticalFK.P48
