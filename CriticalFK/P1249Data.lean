import CriticalFK.P1065Plan
import CriticalFK.P1187Records
import CriticalFK.P1187Value
import CriticalFK.P1249Near

/-! P1249: the data of the base side of a meeting. Only `IsMeeting` is used, so nothing
here depends on the clauses of `IsOverlap` about the other side. The texts follow
`P1209Law` and `P1209Data`; they are repeated because those files also treat the other side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1249
open S10 P801 P1018 P1065 P1074
open P1209 (SideData)

/-- Quadratic scaling of the variance, for tests inside a valid side. -/
theorem green_sq {W : S10.Wall} (hW : W.Valid) (s : Side) {A : Window} (hA : A ≤ sideWindow W s)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points (sideWindow W s)) (t : ℝ) :
    greenCov (points A) (t • φ : PlaneTest) (t • φ : PlaneTest) =
      t ^ 2 * greenCov (points A) φ φ := by
  have hc : ⇑(asTest (sideWindow W s) φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφ
  have h := P1131.greenCov_smul (P206.side_admissible hW s) hA t (asTest (sideWindow W s) φ)
  have e : ⇑(t • asTest (sideWindow W s) φ) = ⇑(t • φ) := by
    funext z
    show t * asTest (sideWindow W s) φ z = t * φ z
    rw [hc]
  rwa [e, hc] at h

/-- A smaller record, and a smaller event, keep the scalar law. -/
theorem scalar_mono {Ω : Type} {𝒜 ℬ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A B : Set Ω} {X m v : Ω → ℝ} (h : ScalarLawOn ℬ P B X m v) (hle : 𝒜 ≤ ℬ) (hAB : A ⊆ B) :
    ScalarLawOn 𝒜 P A X m v := fun E hE hEA t => h E (hle _ hE) (hEA.trans hAB) t

/-- One test of a full record on the whole plane, on an event where it lies in a valid side
which contains the open set of the record. -/
theorem scalar_of_record {Ω : Type} {ℬ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G C : Set Ω} {h g : Ω → PlaneField} {O : Ω → Window}
    (hr : FullRecordOn ℬ P ⊤ G h g O) (hCG : C ⊆ G) (φ : PlaneTest) {W : Ω → S10.Wall} {s : Side}
    {m q : Ω → ℝ}
    (hq : ∀ᵐ ω ∂P, ω ∈ C → (W ω).Valid ∧ O ω ≤ sideWindow (W ω) s ∧
      tsupport φ ⊆ points (sideWindow (W ω) s) ∧ g ω φ = m ω ∧
        greenCov (points (O ω)) φ φ = q ω) :
    ScalarLawOn ℬ P C (fun ω => h ω φ) m q := by
  intro E hE hEC t
  have e1 : ∀ T : PlaneField, T (t • φ) = t * T φ := fun T => by rw [map_smul]; rfl
  have h1 := hr.cond E hE (hEC.trans hCG) (t • φ)
  simp only [e1] at h1
  rw [h1]
  refine setIntegral_congr_ae (hr.le _ hE) ?_
  filter_upwards [hq] with ω hq hω
  obtain ⟨a, b, c, e, f⟩ := hq (hEC hω)
  rw [green_sq a s b φ c, e, f]

/-- `ScalarLawOn` on the sample space of an experiment. -/
def SLaw (d : Overlap) (P : Measure d.Ω) (𝒜 : MeasurableSpace d.Ω) (A : Set d.Ω)
    (X m v : d.Ω → ℝ) : Prop := @ScalarLawOn d.Ω 𝒜 d.mΩ P A X m v

variable {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω} {g : d.Ω → PlaneField}
  {v : d.Ω → ℂ → ℝ}

theorem joint_le (hm : IsMeeting d P ℛ g v) : ℛ ≤ d.mΩ :=
  @FullRecordOn.le _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_hm (hm : IsMeeting d P ℛ g v) : Measurable[d.mΩ] d.K :=
  @FullRecordOn.hm _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_gm (hm : IsMeeting d P ℛ g v) : Measurable[ℛ] g :=
  @FullRecordOn.gm _ ℛ d.mΩ _ _ _ _ _ _ hm.full

theorem joint_success (hm : IsMeeting d P ℛ g v) : MeasurableSet[ℛ] d.G :=
  @FullRecordOn.success _ ℛ d.mΩ _ _ _ _ _ _ hm.full

/-- The base wall alone. -/
@[instance_reducible] def recU (d : Overlap) : MeasurableSpace d.Ω := MeasurableSpace.comap d.wall inferInstance

theorem wall_meas (d : Overlap) : Measurable[recU d] d.wall := comap_measurable _

theorem recU_le_joint (hm : IsMeeting d P ℛ g v) : recU d ≤ ℛ :=
  (hm.isBase.measurable_wall.mono hm.base_le le_rfl).comap_le

theorem ae_wall_valid (hb : IsBase d P) : ∀ᵐ ω ∂P, (d.wall ω).Valid :=
  hb.valid.mono fun _ h => (h.1.1 _ h.2).1

/-- The field in the base side, given the base wall alone. -/
theorem law_U (hb : IsBase d P) (φ : PlaneTest) :
    SLaw d P (recU d) {ω | tsupport φ ⊆ points (d.U ω)} (fun ω => d.K ω φ)
      (fun ω => (d.wall ω).datum d.side * mass φ) (fun ω => greenCov (points (d.U ω)) φ φ) := by
  have hf := hb.full_base
  have hr : FullRecordOn d.base P ⊤ univ d.K d.baseMean d.U :=
    ⟨hf.le, hf.hm, hf.gm, hf.om, MeasurableSet.univ, hf.sub.mono fun _ h _ => h,
      fun E hE _ φ => hf.cond E hE φ⟩
  refine scalar_mono (scalar_of_record hr (subset_univ _) φ (W := d.wall) (s := d.side) ?_)
    hb.measurable_wall.comap_le subset_rfl
  filter_upwards [ae_wall_valid hb, hb.mean] with ω h1 h2 hω
  exact ⟨h1, le_rfl, hω, (h2 φ hω).1, rfl⟩

/-- The field in the intersection, given the joint record. -/
theorem law_J (hm : IsMeeting d P ℛ g v) (φ : PlaneTest) :
    SLaw d P ℛ (d.G ∩ {ω | tsupport φ ⊆ points (d.U ω ⊓ d.V ω)}) (fun ω => d.K ω φ)
      (fun ω => g ω φ) (fun ω => greenCov (points (d.U ω ⊓ d.V ω)) φ φ) := by
  refine scalar_of_record hm.full inter_subset_left φ (W := d.other) (s := d.oside) ?_
  filter_upwards [hm.valid] with ω h hω
  exact ⟨h hω.1, inf_le_right, hω.2.trans fun _ k => k.2, rfl, rfl⟩

theorem value_meas (hm : IsMeeting d P ℛ g v) :
    @Measurable (d.Ω × ℂ) ℝ (@Prod.instMeasurableSpace _ _ d.mΩ _) _
      fun p => P1187.value (g p.1) p.2 :=
  @P1187.measurable_value d.Ω d.mΩ ⊤ g ((joint_gm hm).mono (joint_le hm) le_rfl)

theorem value_mean (hm : IsMeeting d P ℛ g v) : ∀ᵐ ω ∂P, ω ∈ d.G →
    ∀ z ∈ points (d.U ω ⊓ d.V ω), P1187.value (g ω) z = v ω z := by
  filter_upwards [hm.mean] with ω h hG z hz
  exact P1187.value_eq le_top (h hG).1 (h hG).2 hz

/-- The data of the base side. -/
theorem data_U (hm : IsMeeting d P ℛ g v) :
    @SideData d.Ω (recU d) ℛ d.mΩ P d.wall d.other d.side d.oside univ d.G (fun φ ω => d.K ω φ)
      (fun φ ω => d.K ω φ) (fun φ ω => g ω φ) (fun ω => (d.wall ω).datum d.side) v
      (fun p => P1187.value (g p.1) p.2) := by
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  refine @SideData.mk d.Ω (recU d) ℛ d.mΩ P _ _ _ _ _ _ _ _ _ _ _ _
    (recU_le_joint hm) (joint_le hm) (wall_meas d) hm.measurable_other MeasurableSet.univ
    (joint_success hm) (subset_univ _) ((ae_wall_valid hm.isBase).mono fun _ h _ => h) hm.valid
    ((P202.measurable_datum d.side).comp (wall_meas d)) (fun φ => (e φ).comp (joint_hm hm))
    (fun φ => (e φ).comp (joint_hm hm)) (fun φ => (e φ).comp (joint_gm hm)) (value_meas hm)
    (fun φ => ?_) (law_J hm) (ae_of_all _ fun _ _ => rfl) ?_
  · rw [univ_inter]; exact law_U hm.isBase φ
  · filter_upwards [hm.mean, value_mean hm] with ω h h' hG
    exact ⟨(h hG).1, (h hG).2, h' hG⟩

/-- **The text of `P1209.Gap1`**, from the meeting alone. -/
theorem meeting_bdd (hm : IsMeeting d P ℛ g v) :
    ∀ᵐ ω ∂P, ω ∈ d.G → pole ∈ (d.wall ω).side d.side → pole ∈ (d.other ω).side d.oside →
      ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v ω y| ≤ B := by
  have hP := hm.isBase.probability
  exact @side_bdd d.Ω _ _ d.mΩ P hP _ _ _ _ _ _ _ _ _ _ _ _ (data_U hm)

end CriticalFK.P1249
