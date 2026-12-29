import CriticalFK.P209Read

/-! P1110: a side on which the field has a constant angular trace has tests of small variance. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical
namespace CriticalFK.P1110
open S10 P202
open P209 (Tame)

/-- `P209.tame_of` for any probability law with the traces and the law on the side. -/
theorem tame_of {W : S10.Wall} (hW : W.Valid) {Q : Measure PlaneField} [IsProbabilityMeasure Q] (s : Side)
    (ht : ∀ᵐ k ∂Q, AngularTrace k (sideChart W s) (W.datum s))
    (hQs : Q.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s) :
    Tame (sideWindow W s) := by
  set D := sideWindow W s with hDdef
  have hD : ZBAdmissible D := P209.sideWindow_adm hW s
  obtain ⟨ψ, h1, h2⟩ := P205.exists_angular
  have hf := (P205.sideChart_spec hW s).1
  let I := ∫ t, ψ t
  let φ : ℕ → PlaneTest := fun n => I⁻¹ • transportedSleeve ⊤ (sideChart W s) 0 n ψ
  have hm : ∀ᶠ n in atTop, mass (φ n) = 1 := by
    filter_upwards [P205.mass_sleeve hf 0 h1] with n hn
    have e : mass (φ n) = I⁻¹ * mass (transportedSleeve ⊤ (sideChart W s) 0 n ψ) := by
      unfold mass; rw [← integral_const_mul]; rfl
    rw [e, hn, inv_mul_cancel₀ h2]
  have hs : ∀ᶠ n in atTop, tsupport (φ n : ℂ → ℝ) ⊆ points D := by
    filter_upwards [P205.transported hf 0 h1] with n hn
    refine subset_trans (closure_mono ?_) (hn.1.trans (P209.points_sideWindow hW s).symm.subset)
    intro z hz hz'
    exact hz (by show I⁻¹ * _ = 0; rw [hz', mul_zero])
  have hchar : ∀ᶠ n in atTop, ∫ k, cis (k (φ n)) ∂Q = charGaussian (W.datum s) (greenCov (points D) (φ n) (φ n)) := by
    filter_upwards [hm, hs] with n hn hn'
    let φD : Test D := ⟨φ n, (φ n).contDiff, (φ n).hasCompactSupport, hn'⟩
    have hc : Measurable fun h : Fld D => cis (h φD) := Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φD)
    have h3 : ∫ h : Fld D, cis (h φD) ∂gffLaw D (fun _ => W.datum s) = _ :=
      Lib.N26_1Fin.gff_char hD (Lib.N25_2.gff_gffLaw hD (locInt_const (W.datum s) (points D))) φD
    rw [← hQs, integral_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable
      hc.aestronglyMeasurable] at h3
    have e1 : ∀ k : PlaneField, restrictField D k φD = k (φ n) := fun k => by
      rw [Lib.N25_2.restrictField_eq le_top]
      show k (testIncl D ⊤ φD) = _
      exact congrArg k (TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl)
    simp only [e1] at h3
    rw [h3, integral_const_mul]
    show charGaussian (W.datum s * mass (φ n)) _ = _
    rw [hn, mul_one]; rfl
  have hlim : Tendsto (fun n => ∫ k, cis (k (φ n)) ∂Q) atTop (𝓝 (∫ _, cis (W.datum s) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) ?_
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · filter_upwards [ht] with k hk
      refine (Lib.N27_1Fin.cis_cont.tendsto _).comp ?_
      have h3 := (hk 0 ψ h1).const_mul I⁻¹
      have e : I⁻¹ * (W.datum s * ∫ t, ψ t) = W.datum s := by
        rw [mul_comm (W.datum s), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      rw [e] at h3
      exact h3.congr fun n => (map_smul k I⁻¹ _).symm
  have h4 : Tendsto (fun n => Real.exp (-(greenCov (points D) (φ n) (φ n)) / 2)) atTop (𝓝 1) := by
    have h5 := hlim.norm
    rw [integral_const, probReal_univ, one_smul, Lib.N27_1Fin.norm_cis_one] at h5
    refine h5.congr' ?_
    filter_upwards [hchar] with n hn
    rw [hn, Lib.N21_2.norm_charGaussian]
  have h6 : Tendsto (fun n => greenCov (points D) (φ n) (φ n)) atTop (𝓝 0) := by
    have h7 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h4).const_mul (-2)
    simp only [Function.comp_def, Real.log_exp, Real.log_one, mul_zero] at h7
    exact h7.congr fun n => by ring
  intro m
  obtain ⟨n, a, b, c⟩ := (hm.and (hs.and (h6.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ m by positivity)))).exists
  obtain ⟨F, j, a1, -, a3, a4⟩ := P209.exists_approx hW s (φ n) b
  obtain ⟨i, i1, i2⟩ := ((a3.eventually_const_lt (show (1 / 2 : ℝ) < mass (φ n) by rw [a]; norm_num)).and
    (a4.eventually_lt_const c)).exists
  obtain ⟨l, hl⟩ := P209.exists_tt F (j i)
  exact ⟨l, by rw [hl]; exact a1 i, by rw [hl]; exact i1.le, by rw [hl]; exact i2.le⟩

#print axioms tame_of
end CriticalFK.P1110
