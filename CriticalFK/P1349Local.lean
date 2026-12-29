import CriticalFK.P1349Density
import CriticalFK.P1349Weight

/-! P1349: **locality**. A bounded weight of the field modulo the period which does not see the
Cameron-Martin directions in a stable window `D` is read from the field off the closure of `D`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (DirInv)
open IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal
namespace CriticalFK.P1349
open S10 P206 P1180 P1208
open P201 (gv adm)
open P801 (StableWindow)

/-- Tests in one compact set whose variance tends to zero: the field and the mass vanish. -/
theorem rep_small {M O : Window} (hM : Bornology.IsBounded (points M))
    (hOM : closure (points O) ⊆ points M) {ψ : ℕ → PlaneTest}
    (hψ : ∀ k, tsupport (ψ k) ⊆ closure (points O))
    (h0 : Tendsto (fun k => greenCov (points M) (ψ k) (ψ k)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ᵐ J ∂auxiliaryLaw, Tendsto (fun k => J.rep (ψ (s k))) atTop (𝓝 0)) ∧
      Tendsto (fun k => mass (ψ k)) atTop (𝓝 0) := by
  have hK : IsCompact (closure (points O)) :=
    hM.isCompact_closure.of_isClosed_subset isClosed_closure (hOM.trans subset_closure)
  obtain ⟨PM⟩ := exists_auxiliaryProjection M (adm hM)
  obtain ⟨s, hs, h1⟩ := noise_tends PM.noise
    (PM.measurable.comp (N21_2Fin.measurable_rep commonPeriod_pos)) _ h0
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [h1, PM.harmonic] with J a1 a2
    obtain ⟨g, hg, hr⟩ := a2
    have k1 := P1305.harmonic_small (adm hM) hg hK hOM (fun k => hψ (s k)) (h0.comp hs.tendsto_atTop)
    have h := a1.add k1
    rw [add_zero] at h
    refine h.congr fun k => ?_
    have e1 : J.rep (ψ (s k)) - PM.map J.rep (ψ (s k)) = ∫ z, g z * ψ (s k) z :=
      hr _ ((hψ _).trans hOM)
    rw [← e1]; ring
  · refine (P1305.harmonic_small (adm hM) (g := fun _ => 1) (fun z _ =>
      InnerProductSpace.harmonicAt_const _) hK hOM hψ h0).congr fun k => ?_
    simp only [one_mul]; rfl

theorem norm_fac_le {D : Window} (hD : Bornology.IsBounded (points D)) {θ : Dir}
    (hθ : tsupport θ.1 ⊆ points D) (χ : PlaneTest) :
    ‖fac θ 1 χ‖ ≤ Real.exp (greenCov (points D) χ χ / 2) := by
  have h1 := P1150.cov_nonneg hD (χ + (1 : ℝ) • lap θ : PlaneTest)
  rw [green_add_lap (adm hD) hθ] at h1
  unfold fac
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  linarith

theorem mass_add' (φ ψ : PlaneTest) : mass (φ + ψ) = mass φ + mass ψ :=
  integral_add (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

theorem mass_smul' (t : ℝ) (ψ : PlaneTest) : mass (t • ψ) = t * mass ψ := integral_const_mul _ _

theorem mass_sub' (φ ψ : PlaneTest) : mass (φ - ψ) = mass φ - mass ψ :=
  integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)

/-- All coefficients of a rest vanish. -/
theorem coeff_zero {D : Window} (hs : StableWindow D) {c : AuxiliaryField → ℂ} (hc : Measurable c)
    (hC : ∀ x, ‖c x‖ ≤ 2)
    (hdir : ∀ θ : Dir, tsupport θ.1 ⊆ points D → DirInv (wpField commonPeriod) c (U := ⊤) θ)
    (h0 : ∀ φ : PlaneTest, resonant commonPeriod φ → tsupport φ ⊆ points (ext D) →
      ∫ J : AuxiliaryField, J.character φ * c J ∂auxiliaryLaw = 0)
    {χ : PlaneTest} (hχ : resonant commonPeriod χ) :
    ∫ J : AuxiliaryField, J.character χ * c J ∂auxiliaryLaw = 0 := by
  have hDb := hs.bounded
  -- the windows
  obtain ⟨R, hR⟩ := (hDb.isCompact_closure.union χ.hasCompactSupport).isBounded.subset_ball 0
  let O : Window := ⟨ball 0 R, isOpen_ball⟩
  let M : Window := ⟨ball 0 (R + 1), isOpen_ball⟩
  have hM : Bornology.IsBounded (points M) := isBounded_ball
  have hOM : closure (points O) ⊆ points M :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hDO : closure (points D) ⊆ points O := subset_union_left.trans hR
  have hχO : tsupport χ ⊆ points O := subset_union_right.trans hR
  have hDM : D ≤ M := (subset_closure.trans hDO).trans (subset_closure.trans hOM)
  -- a test of mass one off the closure
  have hne : (points (ext D)).Nonempty := by
    by_contra h
    have h1 : closure (points D) = univ := by
      rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.1 h
    exact noncompact_univ ℂ (h1 ▸ hDb.isCompact_closure)
  obtain ⟨φ₀, hm, hφ₀⟩ := P209.exists_unit_test hne
  -- the density
  have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  choose u a ha hψ using fun k : ℕ =>
    exists_split hM hs O.isOpen hDO (subset_closure.trans hOM) χ hχO (hpos k)
  let θ : ℕ → Dir := fun k => ⟨(u k).1, (u k).2.1, (u k).2.2.1, subset_univ _⟩
  have hθ : ∀ k, tsupport (θ k).1 ⊆ points D := fun k => (u k).2.2.2
  let ψ : ℕ → PlaneTest := fun k => χ - lap (u k) - a k
  have hsup : ∀ k, tsupport (ψ k) ⊆ closure (points O) := fun k => by
    refine (tsupport_sub _ _).trans (union_subset ((tsupport_sub _ _).trans (union_subset ?_ ?_)) ?_)
    · exact hχO.trans subset_closure
    · exact (((tsupport_lap _).trans (u k).2.2.2).trans (subset_closure.trans hDO)).trans subset_closure
    · exact ((ha k).trans inter_subset_left).trans subset_closure
  have hψ0 : Tendsto (fun k => greenCov (points M) (ψ k) (ψ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => P1150.cov_nonneg hM _) hψ tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, hsm, hrep, hmass⟩ := rep_small hM hOM hsup hψ0
  -- the corrected outer tests
  let η : ℕ → PlaneTest := fun k => ψ k - mass (ψ k) • φ₀
  let a' : ℕ → PlaneTest := fun k => a k + mass (ψ k) • φ₀
  have hη : ∀ k, χ - lap (θ k) = a' k + η k := fun k => by
    show χ - lap (u k) = a k + mass (ψ k) • φ₀ + (χ - lap (u k) - a k - mass (ψ k) • φ₀)
    abel
  have hma : ∀ k, mass (a' k) = mass χ := fun k => by
    have h1 : mass (lap (u k)) = 0 := mass_lap _
    show mass (a k + mass (χ - lap (u k) - a k) • φ₀) = _
    rw [mass_add', mass_smul', mass_sub', mass_sub', hm, h1]; ring
  have hra : ∀ k, resonant commonPeriod (a' k) := fun k => by
    obtain ⟨n, hn⟩ := hχ
    exact ⟨n, by rw [hma, hn]⟩
  have hsa : ∀ k, tsupport (a' k) ⊆ points (ext D) := fun k => by
    refine (tsupport_add _ _).trans (union_subset ((ha k).trans inter_subset_right) ?_)
    exact (tsupport_smul_subset_right (fun _ : ℂ => mass (ψ k)) (φ₀ : ℂ → ℝ)).trans hφ₀
  have hrχ : ∀ k, resonant commonPeriod (χ - lap (θ k) : PlaneTest) := fun k => by
    obtain ⟨n, hn⟩ := hχ
    have h1 : mass (lap (θ k)) = 0 := mass_lap _
    exact ⟨n, by rw [mass_sub', h1, sub_zero, hn]⟩
  set I := ∫ J : AuxiliaryField, J.character χ * c J ∂auxiliaryLaw with hI
  let Q : ℕ → ℂ := fun k => ∫ J : AuxiliaryField, J.character (χ - lap (θ k) : PlaneTest) * c J ∂auxiliaryLaw
  -- the direction
  have k1 : ∀ k, ‖I‖ ≤ Real.exp 1 * ‖Q k‖ := by
    intro k
    have e : (χ - lap (θ k) : PlaneTest) + (1 : ℝ) • lap (θ k) = χ := by
      rw [one_smul, sub_add_cancel]
    have h1 : ∫ J : AuxiliaryField, J.character
        ((χ - lap (θ k) : PlaneTest) + (1 : ℝ) • lap (θ k) : PlaneTest) * c J ∂auxiliaryLaw =
          fac (θ k) 1 (χ - lap (θ k)) * Q k := hdir (θ k) (hθ k) 1 _ (hrχ k)
    rw [e] at h1
    rw [hI, h1, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_fac_le hDb (hθ k) _).trans (Real.exp_le_exp.2 ?_))
      (norm_nonneg _)
    have h2 : greenCov (points D) (χ - lap (θ k) : PlaneTest) (χ - lap (θ k) : PlaneTest) =
        greenCov (points D) (ψ k) (ψ k) := P201.gv_congr (U := ⊤) D fun z hz => by
      have h3 : a k z = 0 := image_eq_zero_of_notMem_tsupport fun h => (ha k h).2 (subset_closure hz)
      show χ z - lap (u k) z = χ z - lap (u k) z - a k z
      rw [h3, sub_zero]
    rw [h2]
    have h4 : greenCov (points D) (ψ k) (ψ k) ≤ 1 / ((k : ℝ) + 1) :=
      (P1150.cov_mono hM hDM _).trans (hψ k)
    have h5 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    linarith
  -- the coefficients of the inner remainders vanish in the limit
  have hrm : ∀ φ : PlaneTest, Measurable fun J : AuxiliaryField => J.rep φ := fun φ =>
    (measurable_distOn_apply φ).comp (N21_2Fin.measurable_rep commonPeriod_pos)
  let q : ℕ → AuxiliaryField → ℂ := fun k J => cis (J.rep (a' k)) * (cis (J.rep (η k)) - 1) * c J
  have hqm : ∀ k, Measurable (q k) := fun k =>
    ((P1155.cis_meas.comp (hrm _)).mul ((P1155.cis_meas.comp (hrm _)).sub_const 1)).mul hc
  have k2 : ∀ k, Q k = ∫ J, q k J ∂auxiliaryLaw := by
    intro k
    have h1 := h0 _ (hra k) (hsa k)
    have hb : ∀ φ : PlaneTest, Integrable (fun J : AuxiliaryField => cis (J.rep φ) * c J) auxiliaryLaw :=
      fun φ => Integrable.of_bound ((P1155.cis_meas.comp (hrm _)).mul hc).aestronglyMeasurable 2
        (ae_of_all _ fun x => by rw [norm_mul, P1155.cis_norm, one_mul]; exact hC x)
    have h2 : Q k = ∫ J : AuxiliaryField, cis (J.rep (a' k + η k)) * c J ∂auxiliaryLaw := by
      show ∫ J : AuxiliaryField, cis (J.rep (χ - lap (θ k) : PlaneTest)) * c J ∂auxiliaryLaw = _
      rw [hη k]
    have h3 : ∫ J : AuxiliaryField, cis (J.rep (a' k)) * c J ∂auxiliaryLaw = 0 := h1
    rw [h2, ← sub_zero (∫ J : AuxiliaryField, cis (J.rep (a' k + η k)) * c J ∂auxiliaryLaw), ← h3,
      ← integral_sub (hb _) (hb _)]
    refine integral_congr_ae (ae_of_all _ fun J => ?_)
    show cis (J.rep (a' k + η k)) * c J - cis (J.rep (a' k)) * c J = _
    rw [map_add, P1155.cis_add]
    show _ = cis (J.rep (a' k)) * (cis (J.rep (η k)) - 1) * c J
    ring
  have k3 : Tendsto (fun k => ∫ J, q (s k) J ∂auxiliaryLaw) atTop
      (𝓝 (∫ _, (0 : ℂ) ∂auxiliaryLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 4)
      (fun k => (hqm _).aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ fun J => ?_) ?_
    · show ‖cis (J.rep (a' (s k))) * (cis (J.rep (η (s k))) - 1) * c J‖ ≤ 4
      rw [norm_mul, norm_mul, P1155.cis_norm, one_mul]
      have h1 : ‖cis (J.rep (η (s k))) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
        rw [P1155.cis_norm, norm_one]; norm_num)
      calc _ ≤ 2 * 2 := mul_le_mul h1 (hC J) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    · filter_upwards [hrep] with J hJ
      have h1 : Tendsto (fun k => J.rep (η (s k))) atTop (𝓝 0) := by
        have h2 := hJ.sub ((hmass.comp hsm.tendsto_atTop).mul_const (J.rep φ₀))
        rw [zero_mul, sub_zero] at h2
        refine h2.congr fun k => ?_
        show J.rep (ψ (s k)) - mass (ψ (s k)) * J.rep φ₀ = J.rep (ψ (s k) - mass (ψ (s k)) • φ₀)
        rw [map_sub J.rep (ψ (s k)), map_smul, smul_eq_mul]
      have hcis : Continuous cis := by unfold cis; fun_prop
      have h3 : Tendsto (fun k => cis (J.rep (η (s k))) - 1) atTop (𝓝 0) := by
        have := ((hcis.tendsto 0).comp h1).sub_const 1
        have h4 : cis 0 = 1 := by unfold cis; simp
        rw [h4, sub_self] at this
        exact this
      refine squeeze_zero_norm (a := fun k => ‖cis (J.rep (η (s k))) - 1‖ * 2) (fun k => ?_) ?_
      · show ‖cis (J.rep (a' (s k))) * (cis (J.rep (η (s k))) - 1) * c J‖ ≤ _
        rw [norm_mul, norm_mul, P1155.cis_norm, one_mul]
        exact mul_le_mul_of_nonneg_left (hC J) (norm_nonneg _)
      · have := h3.norm.mul_const 2
        rwa [norm_zero, zero_mul] at this
  rw [integral_zero] at k3
  have k4 : Tendsto (fun k => Real.exp 1 * ‖Q (s k)‖) atTop (𝓝 0) := by
    have := (k3.norm).const_mul (Real.exp 1)
    rw [norm_zero, mul_zero] at this
    exact this.congr fun k => by rw [k2]
  exact norm_le_zero_iff.1 (ge_of_tendsto' k4 fun k => k1 _)

/-- **Locality.** -/
theorem exists_local {D : Window} (hs : StableWindow D) {b : AuxiliaryField → ℂ}
    (hb : Measurable b) (hB : ∀ x, ‖b x‖ ≤ 1)
    (hdir : ∀ θ : Dir, tsupport θ.1 ⊆ points D → DirInv (wpField commonPeriod) b (U := ⊤) θ) :
    ∃ β : ModField (ext D) commonPeriod → ℂ, Measurable β ∧
      ∀ᵐ J ∂auxiliaryLaw, b J = β (J.part (ext D)) := by
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_rest hb hB hdir
  have hc : Measurable fun J : AuxiliaryField => b J - β (J.part (ext D)) :=
    hb.sub (h1.comp (measurable_partExt D))
  have hC : ∀ J : AuxiliaryField, ‖b J - β (J.part (ext D))‖ ≤ 2 := fun J =>
    (norm_sub_le _ _).trans (by linarith [hB J, h2 (J.part (ext D))])
  have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  have h5 := N22_1Fin.ae_zero_of_characters (V := ⊤) commonPeriod_pos auxiliaryLaw hc hC
    fun φ hφ => coeff_zero hs hc hC h3 h4 hφ
  exact ⟨β, h1, h5.mono fun J hJ => sub_eq_zero.1 hJ⟩

end CriticalFK.P1349
