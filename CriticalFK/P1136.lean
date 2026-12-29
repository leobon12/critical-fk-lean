import CriticalFK.P1098Plan
import CriticalFK.P1136Data
import CriticalFK.P1136Phys

/-! P1136: the ordinary side composed with a random step record (`P1098.Gap2`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1136
open P1020 P1098 S10

theorem test_zero {U : Window} (φ : Test U) (h : tsupport φ ⊆ points (⊥ : Window)) : φ = 0 := by
  ext x
  exact image_eq_zero_of_notMem_tsupport fun hx => (h hx : x ∈ (∅ : Set ℂ))

variable {D : DiskSample}

theorem measurable_rec (S : StepRecord D) (C : OrdinarySide) : Measurable (rec S C) :=
  ((measurable_cop S).comp measurable_fst).prodMk (((C.full.om.mono C.full.le le_rfl).prodMk
    (C.full.gm.mono C.full.le le_rfl)).comp measurable_snd)

/-- The record of the completed step data and the ordinary side. -/
@[instance_reducible]
def rcd (S : StepRecord D) (C : OrdinarySide) : MeasurableSpace (D.Ω × C.Ω) :=
  MeasurableSpace.comap (rec S C) inferInstance

theorem rcd_old (S : StepRecord D) (C : OrdinarySide) {A : Set D.Ω}
    (hA : MeasurableSet[compl S.record D.P] A) :
    MeasurableSet[rcd S C] (Prod.fst ⁻¹' A : Set (D.Ω × C.Ω)) :=
  ⟨Prod.fst ⁻¹' A, @measurable_fst (Cop D.Ω (compl S.record D.P)) (Window × HField) _ _ A hA, rfl⟩

theorem Gap2_of : CriticalFK.P1098.Gap2 := by
  intro C D S
  obtain ⟨T⟩ := tot S
  obtain ⟨M, hM, hc, hmean, hC⟩ := attached C S T
  let E : Extension D :=
    { Ω := D.Ω × C.Ω
      P := D.P ⊗ₘ att C S T
      probability := inferInstance
      π := Prod.fst
      measurable_π := measurable_fst
      law_π := Measure.fst_compProd D.P (att C S T) }
  let G : Set (D.Ω × C.Ω) := Prod.fst ⁻¹' T.G0
  have h𝒢 : rcd S C ≤ (inferInstance : MeasurableSpace (D.Ω × C.Ω)) := (measurable_rec S C).comap_le
  have hR' : Measurable[rcd S C] (rec S C) := comap_measurable _
  have hG : MeasurableSet[rcd S C] G := rcd_old S C T.meas
  have hO : Measurable[rcd S C] fun z : D.Ω × C.Ω => img (T.f (cop S z.1)) (C.W z.2) :=
    ((measurable_img T.conf (fun z _ => T.hf z) T.hW).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).comp hR'
  have hOU : ∀ z : D.Ω × C.Ω, img (T.f (cop S z.1)) (C.W z.2) ≤ D.U := fun z =>
    (img_le (T.conf (cop S z.1)) _).trans (T.sub (cop S z.1))
  have hfull := fullRecord_glue (Q := D.P ⊗ₘ att C S T) D.bounded h𝒢 hG
    (k := fun z => D.h z.1) (M := fun z => M (rec S C z)) (D.measurable_h.comp measurable_fst)
    (hM.comp hR') hO hOU (by rintro _ ⟨B, hB, rfl⟩ φ; exact hc B hB φ)
  have hrec : ∀ A : Set D.Ω, MeasurableSet[S.record] A →
      MeasurableSet[glue (rcd S C) G] (Prod.fst ⁻¹' A : Set (D.Ω × C.Ω)) := fun A hA =>
    le_glue h𝒢 _ (rcd_old S C (le_compl S.full.le A hA))
  -- the clauses of the ordinary side at the attached point, on the good event
  have hside := hC _ (C.connected.and (C.simply_connected.and (C.mean.and C.ray)))
  have hgood : ∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ S.G → z.1 ∈ T.G0 := by
    have h1 : ∀ᵐ ω ∂D.P, ω ∈ S.G → ω ∈ T.G0 := by
      have h2 := measure_eq_zero_iff_ae_notMem.1 T.null
      filter_upwards [h2] with ω h h3
      exact not_not.1 fun hn => h ⟨h3, hn⟩
    rw [← Measure.fst_compProd D.P (att C S T)] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  let O : D.Ω × C.Ω → Window := fun z => if z ∈ G then img (T.f (cop S z.1)) (C.W z.2) else ⊥
  have hOp : ∀ z : D.Ω × C.Ω, z.1 ∈ T.G0 → O z = img (T.f (cop S z.1)) (C.W z.2) := fun z h => ite_eq_left h
  have hOn : ∀ z : D.Ω × C.Ω, z.1 ∉ T.G0 → O z = ⊥ := fun z h => ite_eq_right h
  let N : PlanarSide E.disk :=
    { record := glue (rcd S C) G
      G := Prod.fst ⁻¹' S.G
      W := O
      g := fun z => if z ∈ G then M (rec S C z) else D.h z.1
      v := fun z => vnew (T.f (cop S z.1)) (S.v z.1) S.σ
      σ := S.σ
      sign := S.sign
      full := hfull
      success := hrec _ S.full.success
      sub := fun z => by
        change O z ≤ D.U
        by_cases h : z.1 ∈ T.G0
        · rw [hOp z h]; exact hOU z
        · rw [hOn z h]; exact bot_le
      dead := fun z hz => hOn z fun h => hz (T.sub_G h)
      mean := by
        change ∀ᵐ z ∂(D.P ⊗ₘ att C S T), _
        filter_upwards [hmean, hside] with z h1 h2
        change Harmonic (points (O z)) _ ∧ ∀ φ : Test D.U, tsupport φ ⊆ points (O z) →
          (if z ∈ G then M (rec S C z) else D.h z.1) φ = _
        by_cases h : z.1 ∈ T.G0
        · obtain ⟨h3, h4⟩ := T.mean z.1 h
          rw [← T.eqW z.1 h] at h3 h4
          rw [← T.eqg z.1 h] at h4
          rw [hOp z h, ite_eq_left (show z ∈ G from h)]
          exact ⟨harmonic_vnew (T.conf (cop S z.1)) h3 S.σ, mean_vnew (T.sub (cop S z.1)) (T.conf (cop S z.1)) (C.sub z.2)
            h3 h4 (h2 h).2.2.1 (h1 h)⟩
        · rw [hOn z h]
          refine ⟨fun y hy => (hy : y ∈ (∅ : Set ℂ)).elim, fun φ hφ => ?_⟩
          rw [test_zero φ hφ, map_zero]
          exact (integral_eq_zero_of_ae (ae_of_all _ fun y => mul_zero _)).symm
      cells := by
        change ∀ᵐ z ∂(D.P ⊗ₘ att C S T), ∀ y ∈ points (O z), _
        filter_upwards [hside] with z h2
        by_cases h : z.1 ∈ T.G0
        · change ∀ y ∈ points (O z), IsSimplyConnected (connectedComponentIn (points (O z)) y)
          rw [hOp z h]
          exact img_cells (T.conf (cop S z.1)) (C.sub z.2) (h2 h).1 (h2 h).2.1
        · rw [hOn z h]
          exact fun y hy => (hy : y ∈ (∅ : Set ℂ)).elim
      connected := by
        change ∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ S.G → IsConnected (points (O z))
        filter_upwards [hside, hgood] with z h2 h3 h4
        rw [hOp z (h3 h4)]
        exact img_connected (T.conf (cop S z.1)) (C.sub z.2) (h2 (h3 h4)).1
      bound := by
        change ∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ S.G → ∀ y ∈ points (O z),
          2 * heightGap ≤ S.σ * (vnew (T.f (cop S z.1)) (S.v z.1) S.σ y - D.c)
        filter_upwards [hgood] with z h3 h4
        rw [hOp z (h3 h4)]
        refine bound_vnew (T.conf (cop S z.1)) (e := S.excess z.1) sq_one ?_
        rw [T.eqf z.1 (h3 h4)]
        exact T.shift z.1 (h3 h4)
      endpoint := by
        change ∀ᵐ z ∂(D.P ⊗ₘ att C S T), z.1 ∈ S.G →
          (closure (pt '' points (O z)) ∩ frontier (onSphere D.U)).Nonempty
        filter_upwards [hside, hgood] with z h2 h3 h4
        rw [hOp z (h3 h4), points_img' (T.conf (cop S z.1)) (C.sub z.2), T.eqf z.1 (h3 h4)]
        exact T.endpoint z.1 (h3 h4) _ (C.W z.2).isOpen (C.sub z.2) (h2 (h3 h4)).2.2.2 }
  exact ⟨E, N, rfl, fun A hA => hrec A hA⟩

#print axioms Gap2_of
end CriticalFK.P1136
