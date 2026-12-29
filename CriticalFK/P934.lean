import CriticalFK.P934Inputs
import CriticalFK.P616Plan
import CriticalFK.P787Disk

/-! P934: `P616.Gap1`, almost all the area of the disk is at a bounded distance from the circle of the maximum. Constants in this order: `J` (perimeter of the
lateral field), `S` (harmonic part), `A₀` (area of the collar), `D` (deficit in the collar), `N` (area of the sphere outside `e^N`), then for given `K ≥ N`:
`T₀` (after `T₀` the deficit is above `D`), `M₀` (the deficit at `T₀ + 2` is below `M₀`), `l₀`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P934
open MoT MoT.S03F1 MoT.S03S2 CriticalFK.S49 P616

theorem mass_meas {W : Window} : Measurable (mass 2 : Fld W → ℝ≥0∞) := by
  have : (mass 2 : Fld W → ℝ≥0∞) = fun h => S01.criticalChaos h univ := by funext h; unfold S49.mass; rw [area_eq]
  rw [this]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos W)

theorem centred_meas (K : ℝ) {l : ℝ} (hl : 0 < l) : AEMeasurable (centredDisk K l) polarLaw :=
  ((P787.measurable_disk P785.offset_factor.1 K l).comp (P787.measurable_up P785.offset_factor.1 l)).aemeasurable.congr
    (P787.ae_centredDisk P785.offset_factor K hl).symm

/-- The bad event of `Tail`. -/
def bad (K l m δ : ℝ) : Set PolarSample := {p | |(centredDisk K l p).1| ≤ m ∧
    (lastTime p.1 p.2.2 ≤ K ∨ mass 2 (centredDisk K l p).2 + ENNReal.ofReal δ < mass 2 (polarDisk l p))}

theorem bad_meas (hp : E1_polar) (K m δ : ℝ) {l : ℝ} (hl : 0 < l) : NullMeasurableSet (bad K l m δ) polarLaw := by
  have h := centred_meas K hl
  have h1 : NullMeasurableSet {p : PolarSample | |(centredDisk K l p).1| ≤ m} polarLaw :=
    nullMeasurableSet_le (measurable_fst.comp_aemeasurable h).abs aemeasurable_const
  have h2 : NullMeasurableSet {p : PolarSample | lastTime p.1 p.2.2 ≤ K} polarLaw :=
    (measurableSet_le (P605.measurable_lastTime.comp (measurable_fst.prodMk measurable_snd.snd)) measurable_const).nullMeasurableSet
  have h3 : NullMeasurableSet {p : PolarSample | mass 2 (centredDisk K l p).2 + ENNReal.ofReal δ < mass 2 (polarDisk l p)} polarLaw :=
    nullMeasurableSet_lt ((mass_meas.comp_aemeasurable (measurable_snd.comp_aemeasurable h)).add_const _) (mass_meas.comp_aemeasurable (hp l hl).1)
  exact h1.inter (h2.union h3)

theorem bad_eq (hp : E1_polar) (K m δ : ℝ) {l : ℝ} (hl : 0 < l) : polarLaw (bad K l m δ) = smp (toPolar ⁻¹' bad K l m δ) := by
  have h := bad_meas hp K m δ hl
  rw [← toPolar_mp.2] at h ⊢
  exact Measure.map_apply₀ toPolar_mp.1 h

theorem snd_le (B : Set LatSample) : (pathLaw.prod latLaw) {p | p.2 ∈ B} = latLaw B := by
  have : {p : Paths × LatSample | p.2 ∈ B} = univ ×ˢ B := by ext p; simp
  rw [this, Measure.prod_prod, measure_univ, one_mul]
theorem fst_le (B : Set Paths) : (pathLaw.prod latLaw) {p | p.1 ∈ B} = pathLaw B := by
  have : {p : Paths × LatSample | p.1 ∈ B} = B ×ˢ univ := by ext p; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]

/-- `e^{-2A/δ} A ≤ δ/2`. -/
theorem exp_small {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) : Real.exp (-(2 * (A / δ))) * A ≤ δ / 2 := by
  have h0 : 0 ≤ A / δ := div_nonneg hA hδ.le
  have h1 := Real.add_one_le_exp (2 * (A / δ))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h2 : A = A / δ * δ := (div_mul_cancel₀ A hδ.ne').symm
  nlinarith

theorem Gap1_of : CriticalFK.P616.Gap1 := by
  intro hp m δ ε hm hδ hε
  obtain ⟨f, mf, hf⟩ := harm_bound
  set η : ℝ≥0∞ := ENNReal.ofReal (ε / (20 * m)) with hη
  have η0 : 0 < η := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨J, hJ0, hJ⟩ := tight (Real.measurable_log.comp_aemeasurable perim_meas).abs η0 0
  obtain ⟨S, -, hS⟩ := tight (μ := latLaw) (mf.comp measurable_snd).aemeasurable η0 0
  obtain ⟨A₀, hA0, hA⟩ := tight col_measurable η0 0
  set D : ℝ := m + 2 + A₀ / δ with hD
  have D0 : 0 ≤ D := by have := div_nonneg hA0 hδ.le; linarith
  set θ : ℝ := Real.exp (-(2 * S + 2 * m)) * (δ / 2) with hθ
  have θ0 : 0 < θ := by positivity
  obtain ⟨N, hN⟩ := far_small (ENNReal.ofReal_pos.2 θ0) (η := ENNReal.ofReal (ε / (4 * (m + J)))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨max N 1, lt_max_of_lt_right one_pos, fun K hK => ?_⟩
  have hKN : (N : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK
  obtain ⟨T₀, hT0, hT⟩ := tight (μ := pathLaw)
    (P605.measurable_lastTime.comp (measurable_id.prodMk (measurable_const (a := D)))).aemeasurable η0 K
  obtain ⟨M₀, -, hM⟩ := tight (μ := pathLaw) (deficit_meas (T₀ + 2)).aemeasurable η0 0
  refine ⟨Real.exp (-(M₀ + m + J)), Real.exp_pos _, fun l hl => ?_⟩
  have hl0 : 0 < l := hl.1
  have hlog : Real.log l < -(M₀ + m + J) := (Real.log_lt_iff_lt_exp hl0).2 hl.2
  show polarLaw (bad K l m δ) ≤ _
  rw [bad_eq hp K m δ hl0]
  let A : Set (Paths × LatSample) := {p | p.2 ∈ {q : LatSample | J ≤ |Real.log (perim 2 (latSum q)).toReal|}} ∪
    ({p | p.2 ∈ {q : LatSample | S ≤ f q.2}} ∪ ({p | p.2 ∈ {q : LatSample | A₀ ≤ (S01.criticalChaos (latSum q) col).toReal}} ∪
      ({p | p.1 ∈ {w : Paths | T₀ ≤ lastTime w D}} ∪ {p | p.1 ∈ {w : Paths | M₀ ≤ deficit w (T₀ + 2)}})))
  have hAle : (pathLaw.prod latLaw) A ≤ η + (η + (η + (η + η))) := by
    refine (measure_union_le _ _).trans (add_le_add ((snd_le _).le.trans hJ) ?_)
    refine (measure_union_le _ _).trans (add_le_add ((snd_le _).le.trans hS) ?_)
    refine (measure_union_le _ _).trans (add_le_add ((snd_le _).le.trans hA) ?_)
    exact (measure_union_le _ _).trans (add_le_add ((fst_le _).le.trans hT) ((fst_le _).le.trans hM))
  let F : Set (Paths × PlaneField) := {p | ENNReal.ofReal θ ≤ S01.criticalChaos (base p) (far N)}
  let e : LatSample → ℝ := fun q => edgeValue l (latSum q)
  have he : AEMeasurable e latLaw := Real.measurable_log.comp_aemeasurable (perim_meas.const_div l)
  let E1 : Set Smp := {x | (x.1, x.2.1) ∈ A ∧ |e x.2.1 + x.2.2| ≤ m}
  let E2 : Set Smp := {x | (cen x).1 ∈ F ∧ x.2.2 ∈ Icc (-m - Real.log l - J) (m - Real.log l + J)}
  have b1 : smp E1 ≤ ENNReal.ofReal (ε / 2) := by
    refine (slab_le A he m).trans ((mul_le_mul_left hAle _).trans (le_of_eq ?_))
    have e0 : 0 ≤ ε / (20 * m) := by positivity
    rw [hη, ← ENNReal.ofReal_add e0 e0, ← ENNReal.ofReal_add e0 (by positivity), ← ENNReal.ofReal_add e0 (by positivity),
      ← ENNReal.ofReal_add e0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have b2 : smp E2 ≤ ENNReal.ofReal (ε / 2) := by
    refine (cen_le F _ _).trans ((mul_le_mul_left hN _).trans (le_of_eq ?_))
    have : 0 < m + J := by linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have good : ∀ᵐ x ∂smp, x ∈ toPolar ⁻¹' bad K l m δ → x ∈ E1 ∪ E2 := by
    filter_upwards [path_ae ae_up, lat_ae fine_ae, lat_ae good_ae, lat_ae perim_ae, lat_ae (col_ae hp),
      cen_mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae base_good)] with x g1 g2 g3 g4 g5 g6 hx
    obtain ⟨w, ⟨Y, a⟩, M⟩ := x
    by_contra hn
    rw [mem_union, not_or] at hn
    have hH : |e (Y, a) + M| ≤ m := hx.1
    have nA : (w, ((Y, a) : LatSample)) ∉ A := fun h => hn.1 ⟨h, hH⟩
    simp only [A, mem_union, mem_setOf_eq, not_or, not_le] at nA
    obtain ⟨n1, n2, n3, n4, n5⟩ := nA
    have ee : e (Y, a) = Real.log l - Real.log (perim 2 (latSum (Y, a))).toReal := Real.log_div hl0.ne' g4.ne'
    obtain ⟨p1, p2⟩ := abs_lt.1 n1
    obtain ⟨q1, q2⟩ := abs_le.1 hH
    have n6 : S01.criticalChaos (base (w, dilY (lastTime w M) Y)) (far N) < ENNReal.ofReal θ :=
      not_le.1 fun h => hn.2 ⟨h, by show _ ≤ M; linarith, by show M ≤ _; linarith⟩
    obtain ⟨r1, r2⟩ := one_sample (K := K) (T₀ := T₀) (M₀ := M₀) (D := D) (m := m) (S := S) (l := l) g1 g2 hT0
      (by linarith) D0 n5 n4 (by linarith) (fun u hu => (hf a g2 u hu).trans n2.le) g3 g6 q2
    have s1 : ENNReal.ofReal (Real.exp (2 * S)) * (ENNReal.ofReal (Real.exp (2 * m)) *
        S01.criticalChaos (base (w, dilY (lastTime w M) Y)) (far K)) ≤ ENNReal.ofReal (δ / 2) := by
      have h1 : S01.criticalChaos (base (w, dilY (lastTime w M) Y)) (far K) ≤ ENNReal.ofReal θ :=
        (measure_mono fun z (hz : Real.exp K ≤ ‖z‖) => (Real.exp_le_exp.2 hKN).trans hz).trans n6.le
      refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hθ, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
        ← Real.exp_add]
      congr 1
      rw [show 2 * S + 2 * m + -(2 * S + 2 * m) = 0 by ring, Real.exp_zero, one_mul]
    have s2 : ENNReal.ofReal (Real.exp (2 * (m - D + 2))) * S01.criticalChaos (latSum (Y, a)) col ≤ ENNReal.ofReal (δ / 2) := by
      have h1 : S01.criticalChaos (latSum (Y, a)) col ≤ ENNReal.ofReal A₀ := (ENNReal.le_ofReal_iff_toReal_le g5.ne hA0).2 n3.le
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 2 * (m - D + 2) = -(2 * (A₀ / δ)) by rw [hD]; ring]
      exact exp_small hA0 hδ
    have s3 : mass 2 (polarDisk l (w, latSum (Y, a), M)) ≤ mass 2 (centredDisk K l (w, latSum (Y, a), M)).2 + ENNReal.ofReal δ := by
      refine r2.trans (add_le_add le_rfl ((add_le_add s1 s2).trans (le_of_eq ?_)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rcases hx.2 with h | h
    · exact absurd h (not_le.2 r1)
    · exact absurd h (not_lt.2 s3)
  calc smp (toPolar ⁻¹' bad K l m δ) ≤ smp (E1 ∪ E2) := measure_mono_ae good
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := (measure_union_le _ _).trans (add_le_add b1 b2)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P934

#print axioms CriticalFK.P934.Gap1_of
