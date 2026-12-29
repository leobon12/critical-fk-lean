import CriticalFK.P1201Val

/-! P1201: one wall. The character of the field on both sides splits into the two-valued character of
the bounded side and a Gaussian factor of the opposite side. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl zeroGFFTestCov_indicator)
open scoped ENNReal Classical
namespace CriticalFK.P1201
open S10 P202

theorem measurable_m1 (V : Window) (a : ℂ → ℝ) (ha : Measurable a) : Measurable fun A : Layer =>
    charGaussian (∫ z, layerMean V A z * a z) (greenCov (points (P201.off V A)) a a) := by
  have h1 : Measurable fun A : Layer => (V, A) := measurable_const.prodMk measurable_id
  have h2 : StronglyMeasurable fun q : Layer × ℂ => layerMean V q.1 q.2 * a q.2 :=
    ((P201.meas_layerMean.comp ((h1.comp measurable_fst).prodMk measurable_snd)).mul
      (ha.comp measurable_snd)).stronglyMeasurable
  have h4 : Measurable fun O : Window => greenCov (points O) a a :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact P209.cont_char.measurable.comp
    ((h2.integral_prod_right (ν := volume)).measurable.prodMk (h4.comp (P201.meas_off.comp h1)))

/-- **One wall.** -/
theorem fibre (hF : S43.U6_1a) {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (t : Side)
    {μ : Measure PlaneField}
    (h : μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right)))
    {B : Set Layer} (hB : MeasurableSet B) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) ∪ points (sideWindow W t.opp)) :
    ∫ k in {k | G t (W, k) ∈ B}, cis (k φ) ∂μ = ∫ k in {k | G t (W, k) ∈ B}, val t φ (W, G t (W, k)) ∂μ := by
  set V := sideWindow W t with hV
  set V' := sideWindow W t.opp with hV'
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ (a : Test V) (b : Test V'), (a : ℂ → ℝ) = (points V).indicator φ ∧
      (b : ℂ → ℝ) = (points V').indicator φ ∧ φ = testIncl V ⊤ a + testIncl V' ⊤ b :=
    split (disj_side hW t) φ hφ
  have hVa := P209.sideWindow_adm hW t
  have hVb := P209.sideWindow_adm hW t.opp
  have := isProbability_gff hVa (W.datum t)
  have := isProbability_gff hVb (W.datum t.opp)
  have hpair := pair_side hW h t
  have hg0 := heightGap_pos
  obtain ⟨hTm, hTc⟩ := (hF.2.1 V (side_dirichlet hW hp t) (W.datum t) (2 * heightGap) (2 * heightGap)
    (by linarith) (by linarith) (by linarith)).1
  set T : Fld V → Layer := twoValued V (W.datum t) (2 * heightGap) (2 * heightGap) with hT
  have hGe : ∀ k, G t (W, k) = relab V (T (restrictField V k)) := fun k => by
    unfold G; rw [lay_eq hW]; simp only [sw_eq hW]; rfl
  have hRm : Measurable (relab V) := measurable_relab measurable_const measurable_id
  set S : Set (Fld V) := {k | relab V (T k) ∈ B} with hS
  have hSm : MeasurableSet S := hTm (hRm hB)
  have hm : Measurable fun k : PlaneField => (restrictField V k, restrictField V' k) :=
    (Lib.N2_3R.measurable_restrictField le_top).prodMk (Lib.N2_3R.measurable_restrictField le_top)
  have hset : {k | G t (W, k) ∈ B} =
      (fun k : PlaneField => (restrictField V k, restrictField V' k)) ⁻¹' (S ×ˢ univ) := by
    ext k; simp [hGe, hS]
  let m1 : Layer → ℂ := fun A => charGaussian (∫ z, layerMean V A z * a z) (greenCov (points V \ A.trace) a a)
  let c2 : ℂ := charGaussian (W.datum t.opp * ∫ z, b z) (greenCov (points V') b b)
  have hm1 : Measurable m1 := measurable_m1 V a a.continuous.measurable
  have hL : ∀ k : PlaneField, cis (k φ) = cis (restrictField V k a) * cis (restrictField V' k b) := fun k => by
    rw [← P201.cis_add, Lib.N25_2.restrictField_eq le_top, Lib.N25_2.restrictField_eq le_top]
    conv_lhs => rw [hab, map_add]
    rfl
  have hR : ∀ k : PlaneField, val t φ (W, G t (W, k)) = m1 (T (restrictField V k)) * c2 := fun k => by
    rw [hGe]; exact val_eq hW t _ φ ha hb
  have hc1 : Measurable fun p : Fld V × Fld V' => cis (p.1 a) * cis (p.2 b) :=
    ((MoT.S11C3.meas_cis a).comp measurable_fst).mul ((MoT.S11C3.meas_cis b).comp measurable_snd)
  have hc2 : Measurable fun p : Fld V × Fld V' => m1 (T p.1) * c2 :=
    ((hm1.comp hTm).comp measurable_fst).mul measurable_const
  have hSu : MeasurableSet (S ×ˢ (univ : Set (Fld V'))) := hSm.prod MeasurableSet.univ
  simp only [hL, hR]
  rw [hset, ← setIntegral_map (f := fun p : Fld V × Fld V' => cis (p.1 a) * cis (p.2 b)) hSu
      hc1.aestronglyMeasurable hm.aemeasurable,
    ← setIntegral_map (f := fun p : Fld V × Fld V' => m1 (T p.1) * c2) hSu
      hc2.aestronglyMeasurable hm.aemeasurable, hpair,
    setIntegral_prod_mul (fun k : Fld V => cis (k a)) (fun k : Fld V' => cis (k b)) S univ,
    setIntegral_prod_mul (fun k : Fld V => m1 (T k)) (fun _ : Fld V' => c2) S univ]
  have hgm : Measurable fun k : Fld V => (k, T k) := measurable_id.prodMk hTm
  have key := hTc.2.2.2 (relab V ⁻¹' B) (hRm hB) a
  rw [setIntegral_map (f := fun x : Fld V × Layer => cis (x.1 a)) (measurable_snd (hRm hB))
      ((MoT.S11C3.meas_cis a).comp measurable_fst).aestronglyMeasurable hgm.aemeasurable,
    setIntegral_map (f := fun x : Fld V × Layer => m1 x.2) (measurable_snd (hRm hB))
      (hm1.comp measurable_snd).aestronglyMeasurable hgm.aemeasurable] at key
  have hc : ∫ k in (univ : Set (Fld V')), cis (k b) ∂gffLaw V' (fun _ => W.datum t.opp) =
      ∫ _ in (univ : Set (Fld V')), c2 ∂gffLaw V' (fun _ => W.datum t.opp) := by
    rw [Measure.restrict_univ, gff_char_const hVb]
    simp only [integral_const, probReal_univ, one_smul]; rfl
  rw [hc]
  exact congrArg (· * _) key

end CriticalFK.P1201
