import CriticalFK.P1348Layer
import CriticalFK.P1247LabelFlip
import CriticalFK.P210Fix
import CriticalFK.P1210Record

/-! P1348, 4: one fibre over the base record. The recorded cells form the two-valued layer of the
field in the fixed window, so the reversal of one label holds for all tests in the window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 MoT.S05M2 P202 P1210

/-- One fibre: a fixed window `W`, a field `K` which is Dirichlet in `W` with mean `c`, and a record
of the open cells `O` with height function `v` and mean `g`. -/
structure Fib {Ω : Type} (𝒞 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (Q : Measure Ω)
    (W : Window) (c : ℝ) (K g : Ω → PlaneField) (O : Ω → Window) (v : Ω → ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure Q
  le : 𝒞 ≤ mΩ
  mK : Measurable K
  mg : Measurable[𝒞] g
  mO : Measurable[𝒞] O
  dir : IsDirichletDomain W
  base : ∀ φ : PlaneTest, tsupport φ ⊆ points W →
    ∫ x, cis (K x φ) ∂Q = charGaussian (c * mass φ) (greenCov (points W) φ φ)
  cond : ∀ E, MeasurableSet[𝒞] E → ∀ φ : PlaneTest,
    ∫ x in E, cis (K x φ) ∂Q = ∫ x in E, charGaussian (g x φ) (greenCov (points (O x)) φ φ) ∂Q
  geo : ∀ᵐ x ∂Q, O x ≤ W ∧ volume (points W \ points (O x)) = 0 ∧ IsConnected (points (O x))ᶜ ∧
    (∀ φ : PlaneTest, tsupport φ ⊆ points W → g x φ = ∫ z, v x z * φ z) ∧
    ∀ i, Lead rationalPoint (O x) i → ∃ l, (l = c - 2 * heightGap ∨ l = c + 2 * heightGap) ∧
      ∀ z ∈ points (cel (O x) i), v x z = l

theorem m_cis {U : Window} (φ : Test U) : Measurable fun h : Fld U => cis (h φ) :=
  N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)

theorem m_cis_fst {U : Window} (φ : Test U) :
    Measurable fun x : Fld U × Layer => cis (x.1 φ) := (m_cis φ).comp measurable_fst

section
variable {Ω : Type} {𝒞 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {W : Window} {c : ℝ} {K g : Ω → PlaneField} {O : Ω → Window} {v : Ω → ℂ → ℝ}
  (F : Fib 𝒞 Q W c K g O v)
include F

theorem Fib.mR : Measurable fun x => restrictField W (K x) :=
  (N25_2.measurable_restrictField le_top).comp F.mK

theorem Fib.mL : Measurable[𝒞] fun x => lyr W (O x) (g x) := by
  have h1 := F.mO
  have h2 := F.mg
  have h3 : Measurable[𝒞] fun x => (O x, g x) := h1.prodMk h2
  exact (measurable_lyr W).comp h3

theorem Fib.law : Q.map (fun x => restrictField W (K x)) = gffLaw W fun _ => c := by
  have := F.prob
  have hW := admissible_of_dirichlet F.dir
  have h1 : IsProbabilityMeasure (Q.map fun x => restrictField W (K x)) :=
    (Measure.isProbabilityMeasure_map_iff F.mR.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure (gffLaw W fun _ => c) :=
    N25_2.isProbabilityMeasure_gffLaw hW (locInt_const c _)
  refine N37_4Fin.law_ext fun φ => ?_
  have e : ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := N2_3.coe_asTest φ fun _ _ => trivial
  rw [integral_map F.mR.aemeasurable (m_cis φ).aestronglyMeasurable, P202.gff_char_const hW]
  have h3 := F.base (asTest ⊤ φ) (by rw [e]; exact φ.tsupport_subset)
  simp only [N4_7.restrictField_apply le_top]
  rw [h3, e, mass, e]

/-- **The recorded layer is a two-valued coupling.** -/
theorem Fib.couple [StandardBorelSpace Ω] :
    TwoValuedCoupling W c (2 * heightGap) (2 * heightGap)
      (Q.map fun x => (restrictField W (K x), lyr W (O x) (g x))) := by
  have := F.prob
  have hL : Measurable fun x => lyr W (O x) (g x) := F.mL.mono F.le le_rfl
  have hm := F.mR.prodMk hL
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_,
    fun B hB φ => ?_⟩
  · rw [Measure.map_map measurable_fst hm]; exact F.law
  · have h1 := P210.ae_img (μ := Q) hL (P := fun A => ValidLayer W A ∧
      volume (A.trace ∩ points W) = 0 ∧ IsConnected (A.trace ∪ (points W)ᶜ) ∧
      ∀ n, CellIndex W A n → A.label n = c - 2 * heightGap ∨ A.label n = c + 2 * heightGap) (by
        filter_upwards [F.geo] with x ⟨h1, h2, h3, h4, h5⟩
        refine ⟨valid_lyr h1 _, null_lyr _ h2, conn_lyr h1 _ h3, fun n hn => ?_⟩
        have hn' := (index_lyr h1 _ n).1 hn
        obtain ⟨l, hl, hv⟩ := h5 n hn'
        rw [show (lyr W (O x) (g x)).label n = lab (g x) n from rfl, lab_eq h1 h4 hn' hv]
        exact hl)
    have h2 : ((Q.map fun x => (restrictField W (K x), lyr W (O x) (g x))).map Prod.snd) =
        Q.map fun x => lyr W (O x) (g x) := Measure.map_map measurable_snd hm
    rw [← h2] at h1
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  · have hE : MeasurableSet[𝒞] ((fun x => lyr W (O x) (g x)) ⁻¹' B) := F.mL hB
    have e : ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := N2_3.coe_asTest φ fun _ _ => trivial
    rw [setIntegral_map (measurable_snd hB) (m_cis_fst φ).aestronglyMeasurable
      hm.aemeasurable, setIntegral_map (measurable_snd hB)
      (P38.aestronglyMeasurable_layer_char _ φ) hm.aemeasurable]
    have h1 := F.cond _ hE (asTest ⊤ φ)
    simp only [N4_7.restrictField_apply le_top]
    refine h1.trans (integral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [F.geo] with x ⟨h1, h2, h3, h4, h5⟩
    have e2 : points W \ (lyr W (O x) (g x)).trace = points (O x) := by
      rw [← points_offL, offL_lyr h1]
    have e3 : g x (asTest ⊤ φ) = ∫ z, layerMean W (lyr W (O x) (g x)) z * φ z := by
      rw [h4 _ (by rw [e]; exact φ.tsupport_subset), e]
      have h6 : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ points W \ points (O x) :=
        measure_eq_zero_iff_ae_notMem.1 h2
      refine integral_congr_ae ?_
      filter_upwards [h6] with z hz
      by_cases hzO : z ∈ points (O x)
      · rw [mean_lyr h1 _ h4 (fun i hi => (h5 i hi).imp fun _ h => h.2) hzO]
      · have : z ∉ tsupport φ := fun h => hz ⟨φ.tsupport_subset h, hzO⟩
        rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero]
    simp only [e, e2, e3]

/-- **It is the canonical layer of the field**, by uniqueness. -/
theorem Fib.read [StandardBorelSpace Ω] (hF : S43.U6_1a) : ∀ᵐ x ∂Q,
    offL W (P1247.lay W c (restrictField W (K x))) = O x ∧
    ∀ i, Lead rationalPoint (O x) i →
      (P1247.lay W c (restrictField W (K x))).label i = lab (g x) i := by
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hL : Measurable fun x => lyr W (O x) (g x) := F.mL.mono F.le le_rfl
  have h1 := (hF.2.1 W F.dir c _ _ hp hp (by linarith)).2 _ F.couple
  filter_upwards [ae_of_ae_map (F.mR.prodMk hL).aemeasurable h1, F.geo] with x ⟨h2, h3⟩ ⟨h4, _⟩
  refine ⟨?_, fun i hi => (h3 i ((index_lyr h4 _ i).2 hi)).symm⟩
  rw [← offL_lyr h4 (g x)]
  refine TopologicalSpace.Opens.ext ?_
  show points (offL W _) = points (offL W _)
  rw [points_offL, points_offL]
  exact congrArg _ h2.symm

/-- The piece of the sample with label `e` in the cell `i`. -/
def piece {Ω : Type} (g : Ω → PlaneField) (O : Ω → Window) (S : Set Window) (i : ℕ) (e : ℝ) : Set Ω :=
  {x | O x ∈ S ∧ Lead rationalPoint (O x) i ∧ lab (g x) i = e}

theorem Fib.m_piece {S : Set Window} (hS : MeasurableSet S) (i : ℕ) (e : ℝ) :
    MeasurableSet (piece g O S i e) := by
  have hO : Measurable O := F.mO.mono F.le le_rfl
  have hg : Measurable g := F.mg.mono F.le le_rfl
  exact (hO hS).inter ((hO (measurableSet_lead rationalPoint i)).inter
    (((measurable_lab i).comp hg) (measurableSet_singleton e)))

/-- **Reversal of one label for tests in the window.** -/
theorem Fib.flip_in [StandardBorelSpace Ω] (hF : S43.U6_1a) (hf : P1247.LabelFlip W c)
    {S : Set Window} (hS : MeasurableSet S) (i : ℕ) (φ : PlaneTest) (hφ : tsupport φ ⊆ points W) :
    (∫ x in piece g O S i (c + 2 * heightGap),
      cis (K x φ - 4 * heightGap * ∫ z in points (cel (O x) i), φ z) ∂Q) =
    ∫ x in piece g O S i (c - 2 * heightGap), cis (K x φ) ∂Q := by
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  let ψ : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hψ : (asTest ⊤ ψ : PlaneTest) = φ := by
    have h := N2_3.coe_asTest (U := ⊤) ψ fun _ _ => trivial
    ext z; exact congrFun h z
  have hl : Measurable (P1247.lay W c) := (hF.2.1 W F.dir c _ _ hp hp (by linarith)).1.1
  let B : Set Layer := {A | offL W A ∈ S}
  have hB : MeasurableSet B := (measurable_offL.comp (measurable_const.prodMk measurable_id)) hS
  have hBt : ∀ A A' : Layer, A.trace = A'.trace → (A ∈ B ↔ A' ∈ B) := fun A A' h => by
    have : offL W A = offL W A' := by unfold offL; rw [h]
    show offL W A ∈ S ↔ offL W A' ∈ S
    rw [this]
  have hT : ∀ e : ℝ, MeasurableSet {h : Fld W | P1247.lay W c h ∈ B ∧
      CellIndex W (P1247.lay W c h) i ∧ (P1247.lay W c h).label i = e} := fun e =>
    (hl hB).inter (((((measurable_const (a := W)).prodMk measurable_id).comp hl)
      (measurableSet_cellIndex i)).inter
      (((measurable_label_apply i).comp hl) (measurableSet_singleton e)))
  have hev : Measurable fun h : Fld W => h ψ := LQGMetric.measurable_distOn_apply ψ
  have key := hf i B hB hBt ψ
  rw [← F.law, setIntegral_map (hT _) ?_ F.mR.aemeasurable, setIntegral_map (hT _)
    (m_cis ψ).aestronglyMeasurable F.mR.aemeasurable] at key
  swap
  · exact (N27_1Fin.cis_cont.measurable.comp (hev.sub (measurable_const.mul
      ((P1247.measurable_cmass ψ i).comp hl)))).aestronglyMeasurable
  have hset : ∀ e : ℝ, (fun x => restrictField W (K x)) ⁻¹' {h : Fld W | P1247.lay W c h ∈ B ∧
      CellIndex W (P1247.lay W c h) i ∧ (P1247.lay W c h).label i = e} =ᵐ[Q] piece g O S i e := by
    intro e
    filter_upwards [F.read hF] with x ⟨h1, h2⟩
    refine propext ?_
    show (offL W _ ∈ S ∧ CellIndex W _ i ∧ _) ↔ (O x ∈ S ∧ Lead rationalPoint (O x) i ∧ _)
    rw [cellIndex_iff, h1]
    exact and_congr_right fun _ => and_congr_right fun h3 => by rw [h2 i h3]
  rw [setIntegral_congr_set (hset _), setIntegral_congr_set (hset _)] at key
  have hK : ∀ x, restrictField W (K x) ψ = K x φ := fun x => by
    rw [N4_7.restrictField_apply le_top, hψ]
  simp only [hK] at key
  refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) key
  filter_upwards [F.read hF] with x ⟨h1, _⟩
  have : cell W (P1247.lay W c (restrictField W (K x))) i = cel (O x) i := by
    rw [cell_eq, cel, h1]
    exact if_congr (by rw [cellIndex_iff, h1]) rfl rfl
  show _ = cis (K x φ - 4 * heightGap * ∫ z in points (cell W _ i), φ z)
  rw [this]

end
end CriticalFK.P1348
