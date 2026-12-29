import CriticalFK.P1206Fibre
import CriticalFK.P1065Defs
import CriticalFK.P206Coding
import CriticalFK.P202SideWindow

/-! P1206, 9: one record of the marked samples. The mean is read almost surely, the
characters are moved, and the field has its trace in every chart. The record is
given by a function, so that it is not an instance on the sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1206
open S10 P1018 P1065 LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)

local instance : StandardBorelSpace PalmSample := P206.palm_standardBorel
local instance : Nonempty PalmSample :=
  ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩

abbrev Rd := PlaneField × Window × ℝ

/-- Mean, window, datum. -/
def rdd (s : Side) (m : PalmSample → PlaneField) (O : PalmSample → Window) (x : PalmSample) : Rd :=
  (m x, O x, x.2.datum s)

theorem measurableSet_bounded : MeasurableSet {q : Rd | Bornology.IsBounded (points q.2.1)} := by
  have e : {q : Rd | Bornology.IsBounded (points q.2.1)} = ⋃ N, {q : Rd | q.2.1 ≤ bl N} := by
    ext q
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun ⟨N, hN⟩ => Metric.isBounded_ball.subset hN⟩
    obtain ⟨N, hN, -⟩ := exists_bl h h
    exact ⟨N, hN⟩
  rw [e]
  exact MeasurableSet.iUnion fun N =>
    measurable_snd.fst (N25_1.measurableSet_le_window (bl N))

section
variable {𝔖 : Unit → MeasurableSpace PalmSample} {M : Measure PalmSample} {R : Set PalmSample}
  {L m : PalmSample → PlaneField} {O : PalmSample → Window} {s : Side}

theorem measurable_rdd (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall)) :
    Measurable[𝔖 ()] (rdd s m O) := by
  have h1 : Measurable[𝔖 ()] fun x : PalmSample => x.2.datum s := (P202.measurable_datum s).comp hW
  have h2 : Measurable[𝔖 ()] fun x : PalmSample => (O x, x.2.datum s) := hR.om.prodMk h1
  exact hR.gm.prodMk h2

theorem cond_data (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall))
    (hb : ∀ᵐ x ∂M, x ∈ R → Bornology.IsBounded (points (O x)))
    {E : Set PalmSample} (hE : MeasurableSet[𝔖 ()] E) (hER : E ⊆ R) (hME : M E < ∞) :
    ∃ K : Kernel Rd PlaneField, IsMarkovKernel K ∧
      (M.restrict E).map (fun x => (rdd s m O x, L x)) = ((M.restrict E).map (rdd s m O)) ⊗ₘ K ∧
      ∀ᵐ q ∂(M.restrict E).map (rdd s m O), Gau q.2.1 (K q) id q.1 := by
  have : IsFiniteMeasure (M.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr' := measurable_rdd (s := s) hR hW
  have hr : Measurable (rdd s m O) := hr'.mono hR.le le_rfl
  refine kern (g := Prod.fst) (A := fun q : Rd => q.2.1) hR.lm hr measurable_fst
    measurable_snd.fst ?_ fun B hB φ => ?_
  · refine (ae_map_iff hr.aemeasurable measurableSet_bounded).2 ?_
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem (hR.le _ hE)] with x hx hxE
    exact hx (hER hxE)
  · rw [Measure.restrict_restrict (hr hB)]
    have h1 : MeasurableSet[𝔖 ()] (rdd s m O ⁻¹' B ∩ E) :=
      @MeasurableSet.inter _ (𝔖 ()) _ _ (hr' hB) hE
    exact hR.cond _ h1 (inter_subset_right.trans hER)
      ((measure_mono inter_subset_right).trans_lt hME) φ

/-- **The recorded mean can be read through the generator.** -/
theorem ae_mean (g : Generator) (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall))
    (hb : ∀ᵐ x ∂M, x ∈ R → Bornology.IsBounded (points (O x)))
    (hx : ∀ᵐ x ∂M, x ∈ R → ∃ k, Ext g (L x) k)
    {E : Set PalmSample} (hE : MeasurableSet[𝔖 ()] E) (hER : E ⊆ R) (hME : M E < ∞) :
    ∀ᵐ x ∂M.restrict E, ∃ k, Ext g (m x) k := by
  have : IsFiniteMeasure (M.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr : Measurable (rdd .left m O) := (measurable_rdd hR hW).mono hR.le le_rfl
  obtain ⟨K, _, hj, hK⟩ := cond_data (s := .left) hR hW hb hE hER hME
  have h1 : ∀ᵐ x ∂M.restrict E, ∃ k, Ext g (L x) k := by
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem (hR.le _ hE)] with x hx hxE
    exact hx (hER hxE)
  have h2 := ae_fibre (Q := fun h => ∃ k, Ext g h k) hR.lm hr hj h1
  have h3 := ae_of_ae_map hr.aemeasurable (hK.and h2)
  filter_upwards [h3] with x hx
  exact fibre_mean g hx.1 hx.2

/-- **The characters of the moved field.** -/
theorem cond_moved (g : Generator) (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall))
    (hb : ∀ᵐ x ∂M, x ∈ R → Bornology.IsBounded (points (O x)))
    (hx : ∀ᵐ x ∂M, x ∈ R → ∃ k, Ext g (L x) k)
    {E : Set PalmSample} (hE : MeasurableSet[𝔖 ()] E) (hER : E ⊆ R) (hME : M E < ∞)
    (φ : PlaneTest) : ∫ x in E, cis (mvF g (L x) φ) ∂M =
      ∫ x in E, charGaussian (mvF g (m x) φ) (greenCov (points (mvW g (O x))) φ φ) ∂M := by
  have : IsFiniteMeasure (M.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr : Measurable (rdd .left m O) := (measurable_rdd hR hW).mono hR.le le_rfl
  obtain ⟨K, _, hj, hK⟩ := cond_data (s := .left) hR hW hb hE hER hME
  have h0 : ∀ᵐ x ∂M.restrict E, Bornology.IsBounded (points (O x)) ∧ ∃ k, Ext g (L x) k := by
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_of_ae hb,
      ae_restrict_mem (hR.le _ hE)] with x hx hb hxE
    exact ⟨hb (hER hxE), hx (hER hxE)⟩
  have h2 := ae_fibre (Q := fun h => ∃ k, Ext g h k) hR.lm hr hj (h0.mono fun _ h => h.2)
  have h3 := ae_of_ae_map hr.aemeasurable (hK.and h2)
  rw [int_joint (f := fun h => cis (mvF g h φ)) hR.lm hr hj
    ((meas_cis φ).comp (measurable_mvF g)) fun _ => (norm_cis_one _).le]
  refine integral_congr_ae ?_
  filter_upwards [h3, h0] with x hx hb
  exact fibre_char g hb.1 hx.1 hx.2 φ

/-- **The good event of the disk field holds for the recorded field.** -/
theorem ae_cell (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall))
    (hO : ∀ᵐ x ∂M, x ∈ R → S43.BoundedDisk (O x))
    (hm : ∀ᵐ x ∂M, x ∈ R → ∀ φ : PlaneTest, tsupport φ ⊆ points (O x) →
      m x φ = x.2.datum s * mass φ)
    {E : Set PalmSample} (hE : MeasurableSet[𝔖 ()] E) (hER : E ⊆ R) (hME : M E < ∞) :
    ∀ᵐ x ∂M.restrict E, P1194.CellEvent (O x) (x.2.datum s) (restrictField (O x) (L x)) := by
  have : IsFiniteMeasure (M.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr : Measurable (rdd s m O) := (measurable_rdd hR hW).mono hR.le le_rfl
  obtain ⟨K, _, hj, hK⟩ := cond_data (s := s) hR hW (hO.mono fun x h hx => (h hx).2) hE hER hME
  let S : Set (Rd × PlaneField) :=
    {z | z.1.2.1 ≤ ⊤ ∧ P1194.CellEvent z.1.2.1 z.1.2.2 (restrictField z.1.2.1 z.2)}
  have hS : MeasurableSet S :=
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
      (P1194.measurableLocal_cellEvent ⊤)
  -- the good data form a null-measurable set only; they are tested on the samples
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hK)
  let U : Set Rd := {q | ∀ᵐ k ∂K q, (q, k) ∈ S}
  have hU : MeasurableSet U := by
    have h1 : Measurable fun q => K q (Prod.mk q ⁻¹' Sᶜ) :=
      Kernel.measurable_kernel_prodMk_left hS.compl
    exact h1 (measurableSet_singleton 0)
  have h1 : ∀ᵐ x ∂M.restrict E, rdd s m O x ∈ U := by
    filter_upwards [ae_of_ae_map hr.aemeasurable hK, ae_restrict_of_ae hO,
      ae_restrict_of_ae hm, ae_restrict_mem (hR.le _ hE)] with x h1 h2 h3 h4
    exact (fibre_cell (h2 (hER h4)) h1 (h3 (hER h4))).mono fun k hk => ⟨le_top, hk⟩
  have h2 := ae_joint hR.lm hr hj hS ((ae_map_iff hr.aemeasurable hU).2 h1)
  exact h2.mono fun x hx => hx.2
end

section
variable {M : Measure PalmSample} {N Mv : PalmSample → PalmSample}

/-- Change of variables for an arbitrary integrand which factors through an almost
sure left inverse. -/
theorem int_move (hMv : Measurable Mv) (hN : Measurable N) (hi : ∀ᵐ x ∂M, N (Mv x) = x)
    {E : Set PalmSample} (hE : MeasurableSet E) (G : PalmSample → ℂ) :
    ∫ y in N ⁻¹' E, G (N y) ∂M.map Mv = ∫ x in E, G x ∂M := by
  have h2 : (M.map Mv).restrict (N ⁻¹' E) = (M.restrict E).map Mv := by
    rw [Measure.restrict_map hMv (hN hE)]
    congr 1
    refine Measure.restrict_congr_set ?_
    filter_upwards [hi] with x hx
    exact propext (by show N (Mv x) ∈ E ↔ x ∈ E; rw [hx])
  have h1 : ((M.map Mv).restrict (N ⁻¹' E)).map N = M.restrict E := by
    rw [h2, Measure.map_map hN hMv, Measure.map_congr (f := N ∘ Mv) (g := id)
      (ae_restrict_of_ae hi), Measure.map_id]
  by_cases hG : AEStronglyMeasurable G (M.restrict E)
  · conv_rhs => rw [← h1]
    exact (integral_map hN.aemeasurable (by rwa [h1])).symm
  · rw [integral_non_aestronglyMeasurable hG, integral_non_aestronglyMeasurable]
    intro hc
    rw [h2] at hc
    refine hG ((hc.comp_measurable hMv).congr ?_)
    filter_upwards [ae_restrict_of_ae hi] with x hx
    show G (N (Mv x)) = G x
    rw [hx]

/-- **A record is moved.** -/
theorem record_move {𝔖 : Unit → MeasurableSpace PalmSample} {R : Set PalmSample}
    {L m : PalmSample → PlaneField} {O : PalmSample → Window} (g : Generator)
    (hMv : Measurable Mv) (hN : Measurable N) (hi : ∀ᵐ x ∂M, N (Mv x) = x)
    (hR : PalmRecord (𝔖 ()) M R L m O)
    (hW : Measurable[𝔖 ()] (Prod.snd : PalmSample → S10.Wall))
    (hb : ∀ᵐ x ∂M, x ∈ R → Bornology.IsBounded (points (O x)))
    (hx : ∀ᵐ x ∂M, x ∈ R → ∃ k, Ext g (L x) k) :
    PalmRecord ((𝔖 ()).comap N) (M.map Mv) (N ⁻¹' R) (fun y => mvF g (L (N y)))
      (fun y => mvF g (m (N y))) (fun y => mvW g (O (N y))) where
  le := (MeasurableSpace.comap_mono hR.le).trans hN.comap_le
  generated := @MeasurableSpace.CountablyGenerated.comap _ _ (𝔖 ()) hR.generated N
  lm := (measurable_mvF g).comp (hR.lm.comp hN)
  gm := (measurable_mvF g).comp (hR.gm.comp (comap_measurable N))
  om := (measurable_mvW g).comp (hR.om.comp (comap_measurable N))
  region := ⟨R, hR.region, rfl⟩
  cond := by
    rintro _ ⟨E, hE, rfl⟩ hER hME φ
    have hE' : MeasurableSet[𝔖 ()] (E ∩ R) := @MeasurableSet.inter _ (𝔖 ()) _ _ hE hR.region
    have e : N ⁻¹' E = N ⁻¹' (E ∩ R) :=
      Subset.antisymm (fun y hy => ⟨hy, hER hy⟩) fun y hy => hy.1
    have hm := hR.le _ hE'
    rw [e] at hME ⊢
    have h1 : M (E ∩ R) < ∞ := by
      rw [Measure.map_apply hMv (hN hm)] at hME
      rwa [measure_congr (show (E ∩ R : Set PalmSample) =ᵐ[M] Mv ⁻¹' (N ⁻¹' (E ∩ R)) from ?_)]
      filter_upwards [hi] with x hx
      exact propext (by show x ∈ E ∩ R ↔ N (Mv x) ∈ E ∩ R; rw [hx])
    rw [int_move hMv hN hi hm fun x => cis (mvF g (L x) φ),
      int_move hMv hN hi hm fun x =>
        charGaussian (mvF g (m x) φ) (greenCov (points (mvW g (O x))) φ φ)]
    exact cond_moved g hR hW hb hx hE' inter_subset_right h1 φ
end
end CriticalFK.P1206
