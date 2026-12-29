import CriticalFK.P1013Plan
import CriticalFK.P206SideFullKernel
import CriticalFK.P202SideWindow
import CriticalFK.P201TrLaw

/-! Record spaces for transporting finite-generation characters. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1079
open S10 P801 P1013

abbrev Joint := S10.Wall × PlaneField

def readout (L : PalmSample → PlaneField) (x : PalmSample) : Joint := (x.2, L x)

def layer (s : Side) (n : ℕ) (y : Joint) : Layer :=
  P203.generationLayer (sideWindow y.1 s) (y.1.datum s) n
    (restrictField (sideWindow y.1 s) y.2)

def exterior (s : Side) (φ : PlaneTest) (y : Joint) : ℝ :=
  if Disjoint (tsupport φ) (points (sideWindow y.1 s)) then y.2 φ else 0

def jointPast (s : Side) (n : ℕ) : MeasurableSpace Joint :=
  MeasurableSpace.comap Prod.fst inferInstance ⊔
    (⨆ m : {m : ℕ // m ≤ n}, MeasurableSpace.comap (layer s m) inferInstance) ⊔
    ⨆ φ : PlaneTest, MeasurableSpace.comap (exterior s φ) inferInstance

def fieldPast (W : S10.Wall) (s : Side) (n : ℕ) : MeasurableSpace PlaneField :=
  MeasurableSpace.comap (restrictField (sideWindow W s))
      (generationPast (sideWindow W s) (W.datum s) n) ⊔
    ⨆ φ : PlaneTest, MeasurableSpace.comap
      (fun h : PlaneField => exterior s φ (W, h)) inferInstance

def character (s : Side) (n : ℕ) (φ : PlaneTest) (y : Joint) : ℂ :=
  charGaussian (∫ z, layerMean (sideWindow y.1 s) (layer s n y) z * φ z)
    (greenCov (points (sideWindow y.1 s) \ (layer s n y).trace) φ φ)

def supports (s : Side) (φ : PlaneTest) : Set Joint :=
  {y | tsupport φ ⊆ points (sideWindow y.1 s)}

theorem palmPast_eq (L : PalmSample → PlaneField) (s : Side) (n : ℕ) :
    palmPast L s n = (jointPast s n).comap (readout L) := by
  simp only [palmPast, jointPast, MeasurableSpace.comap_sup,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem exists_record_event {L : PalmSample → PlaneField} {s : Side} {n : ℕ}
    {E : Set PalmSample} (hE : MeasurableSet[palmPast L s n] E) :
    ∃ D : Set Joint, MeasurableSet[jointPast s n] D ∧ readout L ⁻¹' D = E := by
  rw [palmPast_eq] at hE
  exact hE

theorem measurable_readout {L : PalmSample → PlaneField} (hL : Measurable L) :
    Measurable (readout L) := measurable_snd.prodMk hL

theorem measurable_supports (s : Side) (φ : PlaneTest) : MeasurableSet (supports s φ) :=
  measurable_fst (P206.measurableSet_side φ.hasCompactSupport.isCompact s)

theorem supports_mem_past (s : Side) (n : ℕ) (φ : PlaneTest) :
    MeasurableSet[jointPast s n] (supports s φ) := by
  apply (le_sup_left.trans le_sup_left :
    MeasurableSpace.comap Prod.fst inferInstance ≤ jointPast s n)
  exact ⟨_, P206.measurableSet_side φ.hasCompactSupport.isCompact s, rfl⟩

theorem section_mem_past {s : Side} {n : ℕ} {D : Set Joint}
    (hD : MeasurableSet[jointPast s n] D) (W : S10.Wall) :
    MeasurableSet[fieldPast W s n] {h | (W, h) ∈ D} := by
  apply (show Measurable[fieldPast W s n, jointPast s n]
    (fun h : PlaneField => (W, h)) from ?_) hD
  rw [measurable_iff_comap_le]
  simp only [jointPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, sup_le_iff, iSup_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact measurable_const.comap_le
  · intro m
    apply le_trans ?_ le_sup_left
    unfold generationPast
    rw [MeasurableSpace.comap_iSup]
    apply le_iSup_of_le m
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  · intro φ
    exact le_trans (le_iSup_of_le φ le_rfl) le_sup_right

theorem character_norm_le {W : S10.Wall} (hW : W.Valid)
    (hp : pole ∉ W.loop.trace) (s : Side) (n : ℕ) (φ : PlaneTest)
    (hφ : tsupport φ ⊆ points (sideWindow W s)) (h : PlaneField) :
    ‖character s n φ (W, h)‖ ≤ 1 := by
  apply P202.norm_charGaussian_le
  have hv := P201.Adm.gv_nonneg
    (P202.admissible_of_dirichlet (P202.side_dirichlet hW hp s))
    (P202.offL_le (sideWindow W s) (layer s n (W, h)))
    (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : Test (sideWindow W s))
  change 0 ≤ greenCov (points (P202.offL (sideWindow W s) (layer s n (W, h)))) φ φ at hv
  rwa [P202.points_offL] at hv

end CriticalFK.P1079
