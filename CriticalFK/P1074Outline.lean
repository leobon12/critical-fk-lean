import CriticalFK.P1074Tests

/-! Interfaces for the conditional-law part of the contained-cell argument. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1074
open S10 P801

def stateRecord {Ω : Type} (T : Ω → Hierarchy) (s : Address) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => ((T ω).state s, (T ω).2.2 s)) inferInstance

theorem stateRecord_le_cellRecord {Ω : Type} (U : Window)
    (h : Ω → Fld U) (T : Ω → Hierarchy) (s : Address) :
    stateRecord T s ≤ cellRecord U h T s :=
  le_sup_of_le_left le_sup_left

/-- A scalar conditional Gaussian identity on a retained event. -/
def ScalarLawOn {Ω : Type} (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (X m v : Ω → ℝ) : Prop :=
  ∀ E : Set Ω, MeasurableSet[𝒜] E → E ⊆ A → ∀ t : ℝ,
    (∫ ω in E, cis (t * X ω) ∂P) =
      ∫ ω in E, charGaussian (t * m ω) (t ^ 2 * v ω) ∂P

/-- Only interior-supported scalar tests and the selected cell's state
are needed. The variance has an exactly record-measurable version. -/
def CellScalars : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window), S43.BoundedDisk U → ∀ (c : ℝ)
    (h : Ω → Fld U) (T : Ω → Hierarchy), HasFullGibbsLaw P U c h T →
    ∀ (s : Address) (φ : Test U), ∃ q : Ω → ℝ,
      Measurable[stateRecord T s] q ∧
      (∀ᵐ ω ∂P, (T ω).active s →
        q ω = greenCov (points (nodeWindow (T ω) s)) φ φ ∧ 0 ≤ q ω) ∧
      ScalarLawOn (stateRecord T s) P
        {ω | (T ω).active s ∧ tsupport φ ⊆ points (nodeWindow (T ω) s)}
        (fun ω => h ω φ) (fun ω => nodeHeight (T ω) s * ∫ z, φ z) q

/-- Equal residual variance leaves no room for a new conditional mean,
even on a recorded subevent; the two variables only agree on that event. -/
def RetainedRigidity : Prop :=
  ∀ (Ω : Type) (𝒜 ℬ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P], 𝒜 ≤ ℬ → ℬ ≤ mΩ →
    ∀ (A C : Set Ω) (X Y m n v : Ω → ℝ),
      MeasurableSet[𝒜] A → MeasurableSet[ℬ] C → C ⊆ A →
      Measurable X → Measurable Y → Measurable[𝒜] m →
      Measurable[ℬ] n → Measurable[𝒜] v →
      (∀ᵐ ω ∂P, ω ∈ A → 0 ≤ v ω) →
      ScalarLawOn 𝒜 P A X m v → ScalarLawOn ℬ P C Y n v →
      (∀ᵐ ω ∂P, ω ∈ C → X ω = Y ω) →
      ∀ᵐ ω ∂P, ω ∈ C → m ω = n ω

/-- The candidate full intersection kernel makes the common integer lift
readable from its record on containment. No off-event value is prescribed. -/
def ShiftReadout : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ),
      IntersectionRecord flags P U V O h k T R G s t g v → ∃ N : Ω → ℤ,
      Measurable[jointCellRecord flags U V h k T R s t] N ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        nodeWindow (R ω) t ≤ nodeWindow (T ω) s →
        ∀ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift

/-- Identification for each fixed test, before exchanging its quantifier
with the almost-sure quantifier. Full harmonic representatives are retained. -/
def TestedMean : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ),
      IntersectionRecord flags P U V O h k T R G s t g v →
      ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        nodeWindow (R ω) t ≤ nodeWindow (T ω) s →
        tsupport φ ⊆ points (nodeWindow (R ω) t) →
        g ω φ = a.alignedHeight (nodeHeight (R ω) t) * ∫ z, φ z

theorem containedMean_of_tested (ht : TestedMean) : P1012.ContainedMean := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t g v hv
  have hs := ht Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g v hv
  have hh := ae_pointwise_of_tested (P := P) (U := U)
    (W := fun ω => nodeWindow (R ω) t) (g := g) (v := v)
    (A := fun ω => AlignedRealLift U V O (h ω) (k ω))
    (H := fun ω _ => ω ∈ cellEvent O G T R s t ∧
      nodeWindow (R ω) t ≤ nodeWindow (T ω) s)
    (b := fun ω a => a.alignedHeight (nodeHeight (R ω) t)) ?_ ?_
  · filter_upwards [hh] with ω hω hE a hle
    exact hω a ⟨hE, hle⟩
  · filter_upwards [hv.2] with ω hω a ha
    have hr := hω ha.1
    rw [inf_eq_right.mpr ha.2] at hr
    exact ⟨ha.1.2.2.2.2.trans a.left_le, hr⟩
  · intro φ
    filter_upwards [hs φ] with ω hω a ha hφ
    exact hω ha.1 a ha.2 hφ

theorem Gap4_outline (hk : S43.U6_1a → CellScalars)
    (hr : RetainedRigidity)
    (hn : S43.U6_1a → ShiftReadout)
    (ht : S43.U6_1a → CellScalars → RetainedRigidity → ShiftReadout → TestedMean) :
    P1012.Gap4 :=
  fun hF => containedMean_of_tested (ht hF (hk hF) hr (hn hF))

end CriticalFK.P1074
