import CriticalFK.P106Field
import CriticalFK.P106Null
import MoT.S08IC

/-! P106: the quantum clock and the completed time are measurable functions of field and branch. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05

/-- The cut of a good probe. -/
theorem cut_iff {g : Geometry} (hg : Gen g) (γ : ℝ) (h : S04.StripField) (n : ℕ) :
    (Vd n g ∧ ∃ c, rawCut γ (fieldParent h) g n = some c ∧ c.time = ct (rationalPoint n) g ∧
      c.side = birthSide d0 g (rationalPoint n) ∧
      c.positive = decide (isPositiveBirth g (ct (rationalPoint n) g)) ∧
      c.perimeter = FL γ n (h, g) ∧ c.disk.1 = FD γ n (h, g) ∧
      c.root = parentTrace d0 g (ct (rationalPoint n) g) ∧
      c.chart = componentChart (bornRegion d0 g (rationalPoint n))) ∨
    (¬ Vd n g ∧ rawCut γ (fieldParent h) g n = none) := by
  by_cases hv : Vd n g
  · left
    refine ⟨hv, ?_⟩
    have h1 := (Vd_iff hg n).1 hv
    have e1 : (birthTime d0 g (rationalPoint n)).toNNReal = ct (rationalPoint n) g := by
      unfold ct; rw [BT_eq hg h1.1]
    have e2 := FD_eq γ hg hv h
    refine ⟨_, ite_eq_left h1, e1, rfl, ?_, ?_, e2, ?_, rfl⟩
    · exact congrArg (fun s => decide (isPositiveBirth g s)) e1
    · unfold FL; rw [← e2]; rfl
    · exact congrArg (parentTrace d0 g) e1
  · right
    exact ⟨hv, ite_eq_right fun k => hv ((Vd_iff hg n).2 k)⟩

/-- The cut closes a loop. -/
def Ps (n : ℕ) (g : Geometry) : Prop := isPositiveBirth g (ct (rationalPoint n) g)

/-- The number of positive cuts of size about `ε`. -/
def CN (γ : ℝ) (k : ℕ) (p : (S04.StripField × Geometry) × ℝ≥0) : ℝ :=
  ({n | Vd n p.1.2 ∧ Ps n p.1.2 ∧ ct (rationalPoint n) p.1.2 ∈ Ioc (0 : ℝ≥0) p.2 ∧
    FL γ n p.1 ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)}.ncard : ℝ)

/-- The clock. -/
def QC (γ : ℝ) (p : (S04.StripField × Geometry) × ℝ≥0) : ℝ :=
  limUnder atTop fun k : ℕ => CN γ k p / countRate γ ((1 / 2 : ℝ) ^ k)

theorem QC_eq {g : Geometry} (hg : Gen g) (γ : ℝ) (h : S04.StripField) (s : ℝ≥0) :
    quantumClock γ (fieldParent h) g s = QC γ ((h, g), s) := by
  unfold quantumClock recoveredClock QC
  congr 1
  funext k
  congr 1
  unfold positiveCount CN
  congr 2
  ext n
  constructor
  · rintro ⟨c, hc, hp, hw⟩
    rcases cut_iff hg γ h n with ⟨hv, c', hc', e1, -, e3, e4, -⟩ | ⟨-, h0⟩
    · obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
      refine ⟨hv, ?_, ?_, ?_⟩
      · rw [e3] at hp; exact of_decide_eq_true hp
      · rw [← e1]; exact hw.1
      · rw [← e4]; exact hw.2
    · rw [hc] at h0; exact absurd h0 (by simp)
  · rintro ⟨hv, hp, ht, hl⟩
    rcases cut_iff hg γ h n with ⟨-, c', hc', e1, -, e3, e4, -⟩ | ⟨h0, -⟩
    · refine ⟨c', hc', ?_, ?_, ?_⟩
      · rw [e3]; exact decide_eq_true hp
      · rw [e1]; exact ht
      · rw [e4]; exact hl
    · exact absurd hv h0

theorem QC_meas (γ : ℝ) (hP : ∀ n, MeasurableSet {g | Ps n g}) : Measurable (QC γ) := by
  have h (k : ℕ) : Measurable (CN γ k) := by
    refine MoT.S08I.measurable_ncard fun n => ?_
    have hc : Measurable fun p : (S04.StripField × Geometry) × ℝ≥0 => ct (rationalPoint n) p.1.2 :=
      (ct_meas _).comp measurable_fst.snd
    refine MeasurableSet.inter (measurable_fst.snd (Vd_meas n)) (MeasurableSet.inter
      (measurable_fst.snd (hP n)) (MeasurableSet.inter ?_ ?_))
    · have h1 : MeasurableSet {p : (S04.StripField × Geometry) × ℝ≥0 | 0 < ct (rationalPoint n) p.1.2} :=
        measurableSet_lt measurable_const hc
      have h2 : MeasurableSet {p : (S04.StripField × Geometry) × ℝ≥0 | ct (rationalPoint n) p.1.2 ≤ p.2} :=
        measurableSet_le hc measurable_snd
      exact h1.inter h2
    · exact ((FL_meas γ n).comp measurable_fst) measurableSet_Ioc
  exact measurable_limUnder fun k => (h k).div_const _

/-- The completed time. -/
def CA (γ : ℝ) (t : ℝ≥0) (p : S04.StripField × Geometry) : ℝ≥0 := sInf {s | (t : ℝ) < QC γ (p, s)}

theorem CA_eq {g : Geometry} (hg : Gen g) (γ : ℝ) (h : S04.StripField) (t : ℝ≥0) :
    completeAt γ (fieldParent h) g t = CA γ t (h, g) := by
  unfold completeAt CA; simp only [QC_eq hg]

theorem CA_meas (γ : ℝ) (t : ℝ≥0) (hP : ∀ n, MeasurableSet {g | Ps n g})
    (μ : Measure (S04.StripField × Geometry)) [SFinite μ] : AEMeasurable (CA γ t) μ :=
  aemeasurable_sInf μ (E := fun p s => (t : ℝ) < QC γ (p, s))
    (measurableSet_lt measurable_const (QC_meas γ hP))

end CriticalFK.P106
