import CriticalFK.P1206Read
import CriticalFK.P1206Move
import CriticalFK.P1183
import CriticalFK.P1348Child

/-! P1348, 8: the trace of the field at the base wall. The side is read in the chart `1 / (z - q)`
for a rational point `q` off the closed side: there it is a bounded disk, also when the side
contains the pole. The chart is a composition of two generators, so the reading is one measurable
map on fields which does not depend on the wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P1018 P1183 LQGMetric P205 P1206
open P1065 (full)
open SphereTopology (toPole toPole_apply_pt)

/-- Traces pass back through a generator. The proof is that of `P1206.trace_push`. -/
theorem trace_pull (g : Generator) {h k : PlaneField} (he : Ext g h k) {f : SphereMap}
    {V : Region} (hf : Extended f disc (g.homeo '' V)) {c : ℝ}
    (hc : AngularTrace k f c) : AngularTrace h (g.homeo.symm ∘ f) c := by
  have hF := P1198.ext_back g hf
  intro θ ψ hψ
  refine (hc θ ψ hψ).congr' ?_
  filter_upwards [P1085.transportedSleeve_formula hf θ hψ,
    P1085.transportedSleeve_formula hF θ hψ, sleeve_off hf 0 θ hψ,
    sleeve_off hF (q0 g) θ hψ] with n h1 h2 h3 h4
  let σ := transportedSleeve ⊤ f θ n ψ
  let χ : Test PP := ⟨σ, σ.contDiff, σ.hasCompactSupport, fun z hz =>
    mem_PP.2 fun h => h3 (h ▸ hz)⟩
  have e1 : up χ = σ := by ext z; rw [up_apply]; rfl
  have e2 : transportedSleeve ⊤ (g.homeo.symm ∘ f) θ n ψ = psh g χ := by
    refine psh_unique g χ _ (image_eq_zero_of_notMem_tsupport h4) fun z hz0 => ?_
    change _ = (transportedSleeve ⊤ f θ n ψ) z
    rw [h1, h2]
    dsimp only
    rw [image_disc hf, image_disc hF]
    have hiff : pt (g.backCoord z) ∈ V ↔ pt z ∈ g.homeo '' V := by
      rw [← P1198.symm_pt g hz0, g.homeo.image_eq_preimage_symm]; rfl
    by_cases hzV : pt z ∈ g.homeo '' V
    · obtain ⟨e1, e2⟩ := P1198.coord_back g hf hz0 hzV
      rw [ite_eq_left hzV, ite_eq_left (hiff.2 hzV), e1, e2, norm_mul]
      ring
    · rw [ite_eq_right hzV, ite_eq_right fun h => hzV (hiff.1 h), zero_mul]
  rw [e2, ← he.1, e1]

/-- Translation by `-q`. -/
def aff (q : ℂ) : Generator := .affine 1 (-q) one_ne_zero

/-- The field read in the chart `1 / (z - q)`. -/
def rd (q : ℂ) (h : PlaneField) : PlaneField := mvF .inversion (mvF (aff q) h)

theorem measurable_rd (q : ℂ) : Measurable (rd q) :=
  (measurable_mvF _).comp (measurable_mvF _)

/-- The reading is correct. -/
def Rdb (q : ℂ) (h : PlaneField) : Prop :=
  ∃ k, Ext (aff q) h k ∧ Ext .inversion k (rd q h)

theorem ae_rdb (q : ℂ) : ∀ᵐ J ∂auxiliaryLaw, ∀ h, IsRealLift J h → Rdb q h := by
  have h1 : ∀ᵐ J ∂auxiliaryLaw, P1065.Regular (full (chartTransport .inversion J)) ∧
      chartPart (full (chartTransport .inversion J)) = chartTransport .inversion J :=
    (ae_reg _).and (ae_part _)
  rw [← map_mv (aff q)] at h1
  filter_upwards [ae_reg (aff q), ae_part (aff q),
    ae_of_ae_map (measurable_mv (aff q)).aemeasurable h1] with J a1 a2 a3 h hh
  obtain ⟨k, hk, hk'⟩ := lift_read hh a1 a2
  obtain ⟨l, hl, -⟩ := lift_read hk' a3.1 a3.2
  refine ⟨k, hk, ?_⟩
  rw [rd, hk.eq, hl.eq]
  exact hl

theorem toPole_eq (q : ℂ) (x : ST3.Sphere) :
    toPole q x = Generator.inversion.homeo ((aff q).homeo x) := by
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show toPole q (pt z) = _
    rw [toPole_apply_pt]
    show _ = IGBlueprint.Lib.SphereTopology.invertHomeo (pt (1 * z + -q))
    rw [one_mul, ← sub_eq_add_neg]
    rfl

section Window
variable {q : ℂ} {W : S10.Wall} (hW : W.Valid) (s : Side)

/-- The test in the old window. -/
theorem back_test (χ : Test PP) : ∃ χ' : Test PP, (up χ' : PlaneTest) = psh .inversion χ := by
  refine ⟨⟨psh .inversion χ, (psh .inversion χ).contDiff, (psh .inversion χ).hasCompactSupport,
    fun z hz => mem_PP.2 fun h => psh_supp .inversion χ hz ?_⟩, ?_⟩
  · show z = (0 : ℂ)⁻¹
    rw [h, inv_zero]
  · ext z; rw [up_apply]; rfl

include hW in
theorem moved_points : points (mvW .inversion (mvW (aff q) (sideWindow W s))) =
    points (sideWindow (mv q W) s) \ {0} := by
  ext z
  by_cases hz : z = 0
  · subst hz
    exact ⟨fun h => (zero_inversion _ h).elim, fun h => (h.2 rfl).elim⟩
  · rw [mem_mvW_ne hz]
    refine Iff.trans (mem_affine (ha := one_ne_zero)) ?_
    have e : (1 : ℂ)⁻¹ * (Generator.inversion.backCoord z - -q) = bk q z := by
      show (1 : ℂ)⁻¹ * (z⁻¹ - -q) = z⁻¹ + q
      rw [inv_one, one_mul, sub_neg_eq_add]
    rw [e, ← mv_points q hW s hz]
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩

include hW in
/-- Tests off the origin: the reading, the mass and the variance. -/
theorem read_test (χ : Test PP) (hχ : tsupport χ ⊆ points (sideWindow (mv q W) s)) :
    ∃ T : PlaneTest, tsupport T ⊆ points (sideWindow W s) ∧ mass T = mass (up χ) ∧
      greenCov (points (sideWindow W s)) T T = greenCov (points (sideWindow (mv q W) s)) χ χ ∧
      ∀ h, Rdb q h → rd q h (up χ) = h T := by
  obtain ⟨χ', h'⟩ := back_test χ
  have hc : (χ' : ℂ → ℝ) = psh .inversion χ := by rw [← h', coe_up]
  refine ⟨psh (aff q) χ', ?_, ?_, ?_, fun h ⟨k, h1, h2⟩ => ?_⟩
  · refine (psh_tsupp _ _).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hc] at hy
    obtain ⟨z, hz, rfl⟩ := psh_tsupp _ _ hy
    have hz0 : z ≠ 0 := mem_PP.1 (χ.tsupport_subset hz)
    have h3 : z ∈ points (mvW .inversion (mvW (aff q) (sideWindow W s))) := by
      rw [moved_points hW s]; exact ⟨hχ hz, hz0⟩
    exact (mem_affine (ha := one_ne_zero)).1 ((mem_mvW_ne hz0).1 h3)
  · rw [mass_psh, h', mass_psh]
  · have h0 : (0 : ℂ) ∉ tsupport χ := fun h => mem_PP.1 (χ.tsupport_subset h) rfl
    rw [← green_mv, hc, ← green_mv, moved_points hW s]
    exact (N21_2.greenCov_remove_point (V := points (sideWindow (mv q W) s))
      (sideWindow (mv q W) s).isOpen 0 χ χ h0 h0).symm
  · rw [h2.1, ← h', h1.1]

end Window

section Gauss
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {q : ℂ}
  {W : S10.Wall} (hW : W.Valid) {s : Side} (hq : pt q ∉ closure (W.side s)) {c : ℝ}
  {K : Ω → PlaneField} (hK : Measurable K)
  (hb : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s) → ∫ x, cis (K x φ) ∂Q =
    charGaussian (c * mass φ) (greenCov (points (sideWindow W s)) φ φ))
  (hr : ∀ᵐ x ∂Q, Rdb q (K x))
include hW hq hK hb hr

theorem read_char (φ : PlaneTest) (hφ : tsupport φ ⊆ points (sideWindow (mv q W) s)) :
    ∫ x, cis (rd q (K x) φ) ∂Q =
      charGaussian (c * mass φ) (greenCov (points (sideWindow (mv q W) s)) φ φ) := by
  set D := sideWindow (mv q W) s with hD
  have hDb : Bornology.IsBounded (points D) := (mv_bounded hW hq).2
  have hcut : ∀ n z, cut n φ z = (1 - bmp n z) * φ z := fun n z => cut_apply n φ z
  have hsupp : ∀ n, tsupport (cut n φ) ⊆ points D := fun n => by
    refine (closure_mono fun z hz => ?_).trans hφ
    exact fun h => hz (by show cut n φ z = 0; rw [hcut, h, mul_zero])
  have hstep : ∀ n, ∫ x, cis (rd q (K x) (up (cut n φ))) ∂Q =
      charGaussian (c * mass (up (cut n φ))) (greenCov (points D) (cut n φ) (cut n φ)) := by
    intro n
    obtain ⟨T, h1, h2, h3, h4⟩ := read_test hW s (cut n φ) (hsupp n)
    rw [← h2, ← h3, ← hb T h1]
    exact integral_congr_ae (hr.mono fun x hx => congrArg cis (h4 _ hx))
  have hl : Tendsto (fun n => ∫ x, cis (rd q (K x) (up (cut n φ))) ∂Q) atTop
      (𝓝 (∫ x, cis (rd q (K x) φ) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((P1206.meas_cis _).comp ((measurable_rd q).comp hK)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le) ?_
    filter_upwards [hr] with x ⟨k, _, h2⟩
    exact (N27_1Fin.cis_cont.tendsto _).comp (h2.2 φ)
  have hm : Tendsto (fun n => mass (up (cut n φ))) atTop (𝓝 (mass φ)) := by
    have h1 := lim_of_dom φ (g := fun _ => (1 : ℝ))
      ((continuous_const.continuousOn).integrableOn_compact φ.hasCompactSupport)
    simp only [one_mul] at h1
    refine h1.congr fun n => ?_
    show _ = ∫ z, up (cut n φ) z
    simp only [up_apply]
  have hg : Tendsto (fun n => greenCov (points D) (cut n φ) (cut n φ)) atTop
      (𝓝 (greenCov (points D) φ φ)) :=
    cov_cut_sub (U := D) hDb le_rfl (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : Test D)
  have hr' := (cont_char.tendsto _).comp ((hm.const_mul c).prodMk_nhds hg)
  exact tendsto_nhds_unique hl (hr'.congr fun n => (hstep n).symm)

/-- **The good event at the base wall**, in the bounded chart. -/
theorem read_good : ∀ᵐ x ∂Q, Good (sideWindow (mv q W) s) c (rd q (K x)) := by
  have hB := mv_bounded hW hq
  have hA := P202.admissible_of_dirichlet (Or.inl hB)
  set D := sideWindow (mv q W) s with hD
  have hm : Measurable fun x => restrictField D (rd q (K x)) :=
    (N25_2.measurable_restrictField le_top).comp ((measurable_rd q).comp hK)
  have h1 : IsProbabilityMeasure (Q.map fun x => restrictField D (rd q (K x))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure (gffLaw D fun _ => c) :=
    N25_2.isProbabilityMeasure_gffLaw hA (P202.locInt_const c _)
  have h3 : (Q.map fun x => restrictField D (rd q (K x))) = gffLaw D fun _ => c := by
    refine N37_4Fin.law_ext fun φ => ?_
    have e : ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := N2_3.coe_asTest φ fun _ _ => trivial
    rw [integral_map hm.aemeasurable (P1206.meas_cis φ).aestronglyMeasurable,
      P202.gff_char_const hA]
    have h3 := read_char hW hq hK hb hr (asTest ⊤ φ) (by rw [e]; exact φ.tsupport_subset)
    simp only [N4_7.restrictField_apply le_top]
    rw [h3, e, mass, e]
  have h4 := P1194.ae_cellEvent hB c
  rw [← h3] at h4
  exact ae_of_ae_map hm.aemeasurable h4

end Gauss

/-- **The trace at the base wall.** -/
theorem base_trace {q : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side}
    (hq : pt q ∉ closure (W.side s)) {c : ℝ} {h : PlaneField} (hr : Rdb q h)
    (hg : Good (sideWindow (mv q W) s) c (rd q h)) : AngularTrace h (sideChart W s) c := by
  obtain ⟨k, h1, h2⟩ := hr
  set f := sideChart W s
  have hf : Extended f disc (W.side s) := (sideChart_spec hW s).1
  have e1 : ∀ g : Generator, ∀ f : SphereMap, g.homeo.symm ∘ (g.homeo ∘ f) = f := fun g f =>
    funext fun x => g.homeo.symm_apply_apply _
  let f1 : SphereMap := (aff q).homeo ∘ f
  let f2 : SphereMap := Generator.inversion.homeo ∘ f1
  have h3 : Extended f1 disc ((aff q).homeo '' W.side s) :=
    N23_1.extended_postcompose hf (P1198.holo_homeo (aff q))
  have h4 : Extended f2 disc (Generator.inversion.homeo '' ((aff q).homeo '' W.side s)) :=
    N23_1.extended_postcompose h3 (P1198.holo_homeo .inversion)
  have e2 : Generator.inversion.homeo '' ((aff q).homeo '' W.side s) =
      onSphere (sideWindow (mv q W) s) := by
    rw [mv_onSphere hW hq, mv_side q hW, image_image]
    exact image_congr fun x _ => (toPole_eq q x).symm
  have h5 : AngularTrace (rd q h) f2 c := cell_trace (mv_bounded hW hq) hg (e2 ▸ h4)
  have h6 := trace_pull _ h2 h4 h5
  rw [e1] at h6
  have h7 := trace_pull _ h1 h3 h6
  rwa [e1] at h7

end CriticalFK.P1348
