import CriticalFK.S01DefsLocalLaws
import CriticalFK.ST2Metric

/-! The standard regular plane chart and the sphere with three points removed. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P03
open ST2

theorem marks_eq : marks = {pt 0, pt 1, pole} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [standardMarks]
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

theorem pt_mem_punctured_iff (z : ℂ) :
    pt z ∈ ST2.punctured ↔ z ≠ 0 ∧ z ≠ 1 := by
  simp [ST2.punctured, marks_eq, pt, pole]

theorem sampledPlaneWindow_coe :
    (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
  change interior _ = _
  exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq

theorem pt_mem_punctured_iff_regular (z : ℂ) :
    pt z ∈ ST2.punctured ↔ z ∈ (S01.sampledPlaneWindow : Set ℂ) := by
  rw [pt_mem_punctured_iff, sampledPlaneWindow_coe]
  simp

theorem sampledPlaneWindow_dense : Dense (S01.sampledPlaneWindow : Set ℂ) := by
  rw [sampledPlaneWindow_coe]
  have h := (dense_compl_singleton (0 : ℂ)).inter_of_isOpen_right
    (dense_compl_singleton (1 : ℂ)) isOpen_compl_singleton
  convert h using 1
  ext z
  simp

theorem punctured_dense : Dense ST2.punctured := by
  have hd : DenseRange (Subtype.val : S01.sampledPlaneWindow → ℂ) := by
    change Dense (range (Subtype.val :
      {z : ℂ // z ∈ (S01.sampledPlaneWindow : Set ℂ)} → ℂ))
    rw [Subtype.range_coe]
    exact sampledPlaneWindow_dense
  have hc := OnePoint.denseRange_coe.comp hd OnePoint.continuous_coe
  apply hc.mono
  rintro x ⟨z, rfl⟩
  exact (pt_mem_punctured_iff_regular z).mpr z.2

theorem regular_chart_surjective (x : ST2.punctured) :
    ∃ z : S01.sampledPlaneWindow, pt z = x.1 := by
  have hx := x.2
  obtain ⟨x, hx'⟩ := x
  induction x using OnePoint.rec with
  | infty =>
    exact (hx ⟨2, rfl⟩).elim
  | coe z =>
    exact ⟨⟨z, (pt_mem_punctured_iff_regular z).mp hx⟩, rfl⟩

def regularChart : S01.sampledPlaneWindow ≃ ST2.punctured :=
  Equiv.ofBijective
    (fun z => ⟨pt z, (pt_mem_punctured_iff_regular z).mpr z.2⟩)
    ⟨(fun x y h => Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))),
      fun x => (regular_chart_surjective x).imp fun z hz => Subtype.ext hz⟩

@[simp] theorem regularChart_apply (z : S01.sampledPlaneWindow) :
    (regularChart z).1 = pt z := rfl

@[simp] theorem regularChart_symm_apply (x : ST2.punctured) :
    pt (regularChart.symm x) = x.1 :=
  congrArg Subtype.val (regularChart.apply_symm_apply x)

theorem continuous_regularChart : Continuous regularChart := by
  apply Continuous.subtype_mk
  exact OnePoint.continuous_coe.comp continuous_subtype_val

theorem continuous_regularChart_symm : Continuous regularChart.symm := by
  apply Continuous.subtype_mk
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun x : ST2.punctured => pt (regularChart.symm x))
  have he : (fun x : ST2.punctured => pt (regularChart.symm x)) = Subtype.val :=
    funext regularChart_symm_apply
  rw [he]
  exact continuous_subtype_val

def regularHomeomorph : S01.sampledPlaneWindow ≃ₜ ST2.punctured :=
  ⟨regularChart, continuous_regularChart, continuous_regularChart_symm⟩

theorem admissibleDisk_iff (r : ST2.RationalDisk) :
    AdmissibleDisk r ↔ 0 < r.2.2 ∧
      Metric.closedBall (ST2.diskCenter r) (r.2.2 : ℝ) ⊆
        (S01.sampledPlaneWindow : Set ℂ) := by
  unfold AdmissibleDisk
  rw [image_subset_iff]
  simp only [subset_def, mem_preimage, pt_mem_punctured_iff_regular]

theorem admissibleDisk_le {r : ST2.RationalDisk} (hr : AdmissibleDisk r) :
    ST2.diskWindow r ≤ S01.sampledPlaneWindow :=
  Metric.ball_subset_closedBall.trans ((admissibleDisk_iff r).mp hr).2

end CriticalFK.P03
