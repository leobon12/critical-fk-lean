import CriticalFK.P1316Plan
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! P1366: splitting off one direction from a test; freshness against all base events is the
scalar character identity given the base and the transverse coordinates. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1366
open S10 P1180 P1208 P1316

/-- The pairing of the Dirichlet test of `θ` with `θ` is the energy. -/
theorem int_lap (θ : Dir) : ∫ z, lap θ z * θ.1 z = gradEnergy θ.1 := by
  have h1 : inner ℝ (N25_1Fin.gd θ) (N25_1Fin.gd θ) = ∫ z, lap θ z * θ.1 z :=
    N25_1Fin.inner_pr_gd (cmTest0 (zsTest θ.2)) θ
  rw [← h1, real_inner_self_eq_norm_sq, N25_1Fin.norm_gd_sq]

theorem dir_zero {θ : Dir} (h : gradEnergy θ.1 = 0) : θ.1 = 0 := by
  rw [gradEnergy_eq_dirichletEnergyOn (U := (⊤ : Window)) θ.2] at h
  exact InteractingSLE.Sobolev.eq_zero_of_dirichletEnergyOn_eq_zero θ.2 h

/-- Every test is a transverse test plus a multiple of the Dirichlet test of `θ`. -/
theorem split (θ : Dir) (φ : PlaneTest) : ∃ (ψ : PlaneTest) (s : ℝ),
    ∫ z, ψ z * θ.1 z = 0 ∧ φ = ψ + s • lap θ ∧ ∫ z, φ z * θ.1 z = s * gradEnergy θ.1 := by
  by_cases h : gradEnergy θ.1 = 0
  · have h0 : ∫ z, φ z * θ.1 z = 0 := by simp [dir_zero h]
    exact ⟨φ, 0, h0, by simp, by rw [h0, zero_mul]⟩
  · have hi : ∀ φ : PlaneTest, Integrable fun z => φ z * θ.1 z := fun φ =>
      N25_1Fin.integrable_test_mul φ θ.2.1.continuous
    refine ⟨φ - ((∫ z, φ z * θ.1 z) / gradEnergy θ.1) • lap θ, _, ?_,
      (sub_add_cancel _ _).symm, (div_mul_cancel₀ _ h).symm⟩
    set s := (∫ z, φ z * θ.1 z) / gradEnergy θ.1 with hs
    have h1 : ∫ z, (φ - s • lap θ : PlaneTest) z * θ.1 z =
        (∫ z, φ z * θ.1 z) - s * ∫ z, lap θ z * θ.1 z := by
      rw [← integral_const_mul, ← integral_sub (hi φ) ((hi _).const_mul s)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (φ z - s * lap θ z) * θ.1 z = _
      ring
    rw [h1, int_lap, hs, div_mul_cancel₀ _ h, sub_self]

theorem fac_transverse {θ : Dir} {ψ : PlaneTest} (hψ : ∫ z, ψ z * θ.1 z = 0) (t : ℝ) :
    fac θ t ψ = fac θ t 0 := by simpa using fac_add hψ t 0

theorem fac_mul {θ : Dir} {χ : PlaneTest} {s : ℝ}
    (h : ∫ z, χ z * θ.1 z = s * gradEnergy θ.1) (t : ℝ) :
    fac θ (s + t) 0 = fac θ t χ * fac θ s 0 := by
  have h0 : ∫ z, (0 : PlaneTest) z * θ.1 z = 0 := by simp
  unfold fac
  rw [h, h0, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

/-- The transverse coordinates and one more determine the field. -/
theorem meas_field {Ω : Type} {m : MeasurableSpace Ω} {K : Ω → PlaneField} {θ : Dir}
    (h1 : ∀ ψ : PlaneTest, ∫ z, ψ z * θ.1 z = 0 → Measurable fun ω => K ω ψ)
    (h2 : Measurable fun ω => K ω (lap θ)) : Measurable K := by
  refine measurable_distOn_iff.2 fun φ => ?_
  obtain ⟨ψ, s, hψ, rfl, -⟩ := split θ φ
  have e : (fun ω => K ω (ψ + s • lap θ)) = fun ω => K ω ψ + s * K ω (lap θ) :=
    funext fun ω => by rw [map_add, map_smul, smul_eq_mul]
  rw [e]
  exact (h1 ψ hψ).add (h2.const_mul s)

theorem sigma_eq {Ω : Type} {base : MeasurableSpace Ω} (K : Ω → PlaneField) (θ : Dir) :
    (base ⊔ transverse K θ) ⊔ MeasurableSpace.comap (fun ω => K ω (lap θ)) inferInstance =
      MeasurableSpace.comap K inferInstance ⊔ base := by
  have hc : ∀ φ : PlaneTest, MeasurableSpace.comap (fun ω => K ω φ) inferInstance ≤
      MeasurableSpace.comap K inferInstance := fun φ =>
    Measurable.comap_le (m₁ := MeasurableSpace.comap K inferInstance)
      ((measurable_distOn_apply φ).comp (comap_measurable K))
  refine le_antisymm (sup_le (sup_le le_sup_right ((iSup_le fun φ => hc _).trans le_sup_left))
    ((hc _).trans le_sup_left)) (sup_le ?_ (le_sup_left.trans le_sup_left))
  refine Measurable.comap_le (m₁ := (base ⊔ transverse K θ) ⊔
    MeasurableSpace.comap (fun ω => K ω (lap θ)) inferInstance)
    (meas_field (m := (base ⊔ transverse K θ) ⊔
      MeasurableSpace.comap (fun ω => K ω (lap θ)) inferInstance) (θ := θ) (fun ψ hψ => ?_)
      (measurable_iff_comap_le.2 le_sup_right))
  exact measurable_iff_comap_le.2 ((le_iSup (fun φ : {φ : PlaneTest // ∫ z, φ z * θ.1 z = 0} =>
    MeasurableSpace.comap (fun ω => K ω φ.1) inferInstance) ⟨ψ, hψ⟩).trans
      (le_sup_right.trans le_sup_left))

section
variable {Ω : Type} {base : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Ω → PlaneField} {θ : Dir} {E : Set Ω}

/-- The scalar defect on the event `E`. -/
def sd (K : Ω → PlaneField) (θ : Dir) (E : Set Ω) (t : ℝ) (ω : Ω) : ℂ :=
  E.indicator (fun _ => (1 : ℂ)) ω * (cis (t * K ω (lap θ)) - fac θ t 0)

theorem ind_int (hE : MeasurableSet E) : Integrable (E.indicator fun _ => (1 : ℂ)) P :=
  (integrable_const 1).indicator hE

theorem mX (hK : Measurable K) (t : ℝ) : Measurable fun ω => t * K ω (lap θ) :=
  ((measurable_distOn_apply _).comp hK).const_mul t

theorem sd_int (hK : Measurable K) (hE : MeasurableSet E) (t : ℝ) : Integrable (sd K θ E t) P := by
  refine ((P1155.mul_cis_int (ind_int hE) (mX (θ := θ) hK t)).sub
    ((ind_int hE).mul_const (fac θ t 0))).congr (ae_of_all _ fun ω => ?_)
  simp only [sd, Pi.sub_apply]; ring

theorem scalar_iff (hK : Measurable K) (hE : MeasurableSet E) :
    ScalarChars base P (fun ω => K ω (lap θ)) (fun t => fac θ t 0) E ↔
      ∀ t B, MeasurableSet[base] B → ∫ ω in B, sd K θ E t ω ∂P = 0 := by
  have key : ∀ t B, ∫ ω in B, sd K θ E t ω ∂P =
      ∫ ω in B, E.indicator (fun _ => (1 : ℂ)) ω * cis (t * K ω (lap θ)) ∂P -
        fac θ t 0 * ∫ ω in B, E.indicator (fun _ => (1 : ℂ)) ω ∂P := fun t B => by
    have i1 : Integrable (fun ω => E.indicator (fun _ => (1 : ℂ)) ω * cis (t * K ω (lap θ)))
        (P.restrict B) := (P1155.mul_cis_int (ind_int hE) (mX hK t)).integrableOn
    have i2 : Integrable (fun ω => fac θ t 0 * E.indicator (fun _ => (1 : ℂ)) ω)
        (P.restrict B) := ((ind_int hE).const_mul _).integrableOn
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [sd]; ring
  constructor
  · intro h t B hB
    rw [key, h B hB t, sub_self]
  · intro h B hB t
    exact sub_eq_zero.1 ((key t B).symm.trans (h t B hB))

theorem forward (hb : base ≤ mΩ) (hK : Measurable K) (hE : MeasurableSet E)
    (h : ∀ B, MeasurableSet[base] B → Fresh P K θ ((B ∩ E).indicator fun _ => 1)) :
    ScalarChars (base ⊔ transverse K θ) P (fun ω => K ω (lap θ)) (fun t => fac θ t 0) E := by
  rw [scalar_iff hK hE]
  intro t
  refine zero_sup hb (transverse_le hK θ) (sd_int hK hE t) fun B S hB hS => ?_
  have hBm := hb _ hB
  have hSm := transverse_le hK θ _ hS
  rw [inter_comm, ← setIntegral_indicator hBm]
  refine P1155.kill (Y := fun φ : {φ : PlaneTest // ∫ z, φ z * θ.1 z = 0} => fun ω => K ω φ.1)
    (fun φ => (measurable_distOn_apply φ.1).comp hK) (fun s c => ?_)
    ((sd_int hK hE t).indicator hBm) (fun φ => ?_) hS
  · refine ⟨⟨∑ i ∈ s, c i • i.1, ?_⟩, fun ω => ?_⟩
    · induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hi : ∀ φ : PlaneTest, Integrable fun z => φ z * θ.1 z := fun φ =>
          N25_1Fin.integrable_test_mul φ θ.2.1.continuous
        have e : ∫ z, (c a • a.1 + ∑ i ∈ s, c i • i.1 : PlaneTest) z * θ.1 z =
            (∫ z, (c a • a.1 : PlaneTest) z * θ.1 z) +
              ∫ z, (∑ i ∈ s, c i • i.1 : PlaneTest) z * θ.1 z := by
          rw [← integral_add (hi _) (hi _)]
          exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
        rw [e, int_smul a.2, ih, add_zero]
    · show K ω (∑ i ∈ s, c i • i.1) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  · have h1 := (fresh_iff hK (ind_int (P := P) (hBm.inter hE)) θ).1 (h B hB) t φ.1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e : cis (K ω (φ.1 + t • lap θ)) = cis (K ω φ.1) * cis (t * K ω (lap θ)) := by
      rw [map_add, map_smul, smul_eq_mul, P1155.cis_add]
    simp only [defect, fac_transverse φ.2, e]
    by_cases h2 : ω ∈ B <;> by_cases h3 : ω ∈ E <;> simp [sd, h2, h3]
    ring

theorem backward (hb : base ≤ mΩ) (hK : Measurable K) (hE : MeasurableSet E)
    (h : ScalarChars (base ⊔ transverse K θ) P (fun ω => K ω (lap θ)) (fun t => fac θ t 0) E)
    (B : Set Ω) (hB : MeasurableSet[base] B) :
    Fresh P K θ ((B ∩ E).indicator fun _ => 1) := by
  rw [scalar_iff hK hE] at h
  intro t χ
  obtain ⟨ψ, s, hψ, hχ, hp⟩ := split θ χ
  have hle : base ⊔ transverse K θ ≤ mΩ := sup_le hb (transverse_le hK θ)
  have hBm := hb _ hB
  let Y : Ω → ℂ := B.indicator fun ω => cis (K ω ψ)
  have hY : StronglyMeasurable[base ⊔ transverse K θ] Y := by
    have h1 : Measurable[base ⊔ transverse K θ] fun ω => K ω ψ :=
      measurable_iff_comap_le.2 ((le_iSup (fun φ : {φ : PlaneTest // ∫ z, φ z * θ.1 z = 0} =>
        MeasurableSpace.comap (fun ω => K ω φ.1) inferInstance) ⟨ψ, hψ⟩).trans le_sup_right)
    exact ((P1155.cis_meas.comp h1).stronglyMeasurable).indicator
      ((le_sup_left : base ≤ base ⊔ transverse K θ) _ hB)
  have hYn : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ B <;> simp [Y, hω, P1155.cis_norm]
  let I : ℂ := ∫ ω, Y ω * E.indicator (fun _ => (1 : ℂ)) ω ∂P
  have hYi : Integrable (fun ω => Y ω * E.indicator (fun _ => (1 : ℂ)) ω) P :=
    (ind_int hE).bdd_mul (c := 1) (hY.mono hle).aestronglyMeasurable (ae_of_all _ hYn)
  have key : ∀ u : ℝ, ∫ ω, (B ∩ E).indicator (fun _ => (1 : ℂ)) ω * cis (K ω (ψ + u • lap θ)) ∂P =
      fac θ u 0 * I := fun u => by
    have h1 := P1155.pull hle (sd_int hK hE u) (h u) hY hYn
    have i1 : Integrable (fun ω => (B ∩ E).indicator (fun _ => (1 : ℂ)) ω *
        cis (K ω (ψ + u • lap θ))) P :=
      P1155.mul_cis_int (ind_int (hBm.inter hE)) ((measurable_distOn_apply _).comp hK)
    rw [← sub_eq_zero, ← h1, ← integral_const_mul, ← integral_sub i1 (hYi.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e : cis (K ω (ψ + u • lap θ)) = cis (K ω ψ) * cis (u * K ω (lap θ)) := by
      rw [map_add, map_smul, smul_eq_mul, P1155.cis_add]
    simp only [e, sd, Y]
    by_cases h2 : ω ∈ B <;> by_cases h3 : ω ∈ E <;> simp [h2, h3]; ring
  have e1 : χ + t • lap θ = ψ + (s + t) • lap θ := by rw [hχ, add_smul, add_assoc]
  have k2 := key s
  rw [← hχ] at k2
  rw [e1, key, k2, fac_mul hp t, mul_assoc]

end

/-- **The directional Fourier decomposition.** -/
theorem Gap2_of : CriticalFK.P1316.Gap2 := by
  intro Ω base mΩ P hP K θ hb hK
  exact ⟨sigma_eq K θ, fun E hE => ⟨forward hb hK hE, backward hb hK hE⟩⟩

#print axioms Gap2_of

end CriticalFK.P1366
