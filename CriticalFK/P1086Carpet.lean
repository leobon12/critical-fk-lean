import CriticalFK.P1024Plan
import CriticalFK.P208Children
import CriticalFK.P223Standard

/-! An explicit candidate made from actual direct children. Its trace is
geometric; its labels use the one retained real lift. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1086
open S10 P801

def ChildAt (x : PalmSample) (s : Side) (n : ℕ) (q : S10.Wall × Side) : Prop :=
  DirectChild x.1.2 x.2 s q.1 ∧ q.1.side q.2 ⊆ x.2.side s ∧
    pt (rationalPoint n) ∈ q.1.side q.2

def carpetChild (x : PalmSample) (s : Side) (n : ℕ) : S10.Wall × Side :=
  if h : ∃ q, ChildAt x s n q then Classical.choose h else (defaultWall, .left)

def carpetLabel (x : PalmSample) (s : Side) (n : ℕ) : ℝ :=
  if ∃ q, ChildAt x s n q then
    realSideMean (liftAtWall x.1.1 x.2) (carpetChild x s n).1 (carpetChild x s n).2
  else 0

def carpetLayer (x : PalmSample) (s : Side) : Layer :=
  if h : IsClosed (pt ⁻¹' sideCarpet x.1.2 x.2 s) then
    ⟨⟨pt ⁻¹' sideCarpet x.1.2 x.2 s, h⟩, carpetLabel x s⟩
  else emptyLayer

theorem carpetLayer_trace {p : Bool} {x : PalmSample}
    (hv : ValidSystem p x.1.2) (ho : Occurs x.1.2 x.2) (s : Side) :
    (carpetLayer x s).trace = pt ⁻¹' sideCarpet x.1.2 x.2 s := by
  have hc := (P208.sideCarpet_closed hv ho (t := s)).preimage OnePoint.continuous_coe
  unfold carpetLayer
  split_ifs with h
  · rfl
  · exact (h hc).elim

theorem image_preimage_pt (A : Set ST3.Sphere) : pt '' (pt ⁻¹' A) = A \ {pole} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, OnePoint.coe_ne_infty w⟩
  · rintro ⟨hz, hp⟩
    cases z using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe w => exact ⟨w, hz, rfl⟩

theorem carpetLayer_image {p : Bool} {x : PalmSample}
    (hv : ValidSystem p x.1.2) (ho : Occurs x.1.2 x.2) (s : Side) :
    pt '' (carpetLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole} := by
  rw [carpetLayer_trace hv ho, image_preimage_pt]

theorem ae_carpetLayer_image {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2) :
    ∀ᵐ x ∂wallCampbell Q, ∀ s,
      pt '' (carpetLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole} := by
  apply (P208.ae_wallCampbell_iff Q _).2
  filter_upwards [hv] with x hx W hW s
  exact carpetLayer_image hx hW s

abbrev CarpetSample := S10.Wall × (PlaneField × Layer)

def carpetReadout (s : Side) (x : PalmSample) : CarpetSample :=
  (x.2, liftAtWall x.1.1 x.2, carpetLayer x s)

def carpetJoint (Q : Measure WallSample) (E : Set S10.Wall) (s : Side) :
    Measure CarpetSample :=
  ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map (carpetReadout s)

theorem carpetJoint_finite {Q : Measure WallSample} {E : Set S10.Wall}
    (hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) (s : Side) :
    IsFiniteMeasure (carpetJoint Q E s) := by
  letI : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  unfold carpetJoint
  infer_instance

def carpetKernel (Q : Measure WallSample) (E : Set S10.Wall) (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)] : Kernel S10.Wall (PlaneField × Layer) :=
  letI := P223.layer_standardBorel
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  letI : Nonempty (PlaneField × Layer) := ⟨(0, emptyLayer)⟩
  (carpetJoint Q E s).condKernel

theorem carpetKernel_joint (Q : Measure WallSample) (E : Set S10.Wall) (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)] :
    (carpetJoint Q E s).fst.compProd (carpetKernel Q E s) = carpetJoint Q E s := by
  unfold carpetKernel
  exact (carpetJoint Q E s).disintegrate _

def carpetFibre (Q : Measure WallSample) (E : Set S10.Wall) (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)] (W : S10.Wall) :
    Measure (Fld (sideWindow W s) × Layer) :=
  (carpetKernel Q E s W).map (fun y => (restrictField (sideWindow W s) y.1, y.2))

/-- The non-characteristic clauses of the full two-valued prescription. -/
def FibreGeometry (U : Window) (c : ℝ) (P : Measure (Fld U × Layer)) : Prop :=
  IsProbabilityMeasure P ∧ P.map Prod.fst = gffLaw U (fun _ => c) ∧
  ∀ᵐ y ∂P, ValidLayer U y.2 ∧ volume (y.2.trace ∩ points U) = 0 ∧
    IsConnected (y.2.trace ∪ (points U)ᶜ) ∧
    ∀ n, CellIndex U y.2 n →
      y.2.label n = c - 2 * heightGap ∨ y.2.label n = c + 2 * heightGap

/-- Tests cross the carpet, and the entire labelled layer is retained. -/
def FibreCharacters (U : Window) (P : Measure (Fld U × Layer)) : Prop :=
  ∀ B : Set Layer, MeasurableSet B → ∀ φ : Test U,
    (∫ y in Prod.snd ⁻¹' B, cis (y.1 φ) ∂P) =
      ∫ y in Prod.snd ⁻¹' B,
        charGaussian (∫ z, layerMean U y.2 z * φ z)
          (greenCov (points U \ y.2.trace) φ φ) ∂P

theorem coupling_of_geometry_characters {U : Window} {c : ℝ}
    {P : Measure (Fld U × Layer)} (hg : FibreGeometry U c P)
    (hc : FibreCharacters U P) : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
  ⟨hg.1, hg.2.1, hg.2.2, hc⟩

end CriticalFK.P1086
