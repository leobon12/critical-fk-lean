import CriticalFK.P801TopologyDefs
import CriticalFK.P203PlanData
import CriticalFK.P203PlanAssembly
import CriticalFK.P38AllRadii
import CriticalFK.P38DiskLaw

/-! Quantitative interfaces retain the original field marginals. The two
boundary phases are the existing signed P203 phases, with period 4λ. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- Canonical disk couplings with a recorded Markov success event. The
buffer n is fixed before the outer radii. A common cell contains the
entire test ball and is itself in the buffer. -/
def StableDiskCouplings : Prop :=
  ∀ (p : Bool) (r ε : ℝ), 0 < r → 0 < ε → ∃ n N : ℕ,
    r < (n : ℝ) + 1 ∧ n < N ∧ ∀ R T : ℕ, N ≤ R → N ≤ T →
    ∀ e f : Bool,
    let U := P203.fieldBall R
    let V := P203.fieldBall T
    let O := P203.fieldBall n
    let c := P203.diskBoundary p e
    let d := P203.diskBoundary p f
    ∃ P : Measure (Fld U × Fld V), ∃ flags : MeasurableSpace (Fld U × Fld V),
      ∃ G : Set (Fld U × Fld V),
      @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) flags
        (by exact Prod.instMeasurableSpace) P U V O c d
        Prod.fst Prod.snd (fun x => diskHierarchy U c x.1)
        (fun x => diskHierarchy V d x.2) G ∧
      P Gᶜ ≤ ENNReal.ofReal ε ∧
      P {x | ¬ P203.CommonSignedCell r O U V c d x.1 x.2} ≤ ENNReal.ofReal ε

/-- Strong signed convergence, rather than only a loop marginal. -/
def DiskStabilization : Prop := StableDiskCouplings ∧ P203.JointDiskCauchy

def SphereCandidate (ν : ProbabilityMeasure ST3.LoopCollection) : Prop :=
  S43.IsWholePlaneNestedCLE4 ν ∧
  (∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), Γ.IsSimpleDisjoint) ∧
  ∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), Nonempty (ST3.Occurrence Γ)

/-- A canonical, all-real-radius coupling. Disk-law uniqueness extends
this to every admissible disk law in the final assembly. -/
def CanonicalLocalCoupling (ν : ProbabilityMeasure ST3.LoopCollection) : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
    ∃ P : ProbabilityMeasure (ST3.LoopCollection × ST3.LoopCollection),
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.fst =
        (gffLaw (P38.roundWindow R) (fun _ => 0)).map
          (P38.nestingCollectionReader (P38.roundWindow R) 0) ∧
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.snd =
        (ν : Measure ST3.LoopCollection) ∧
      (P : Measure (ST3.LoopCollection × ST3.LoopCollection)) {x | ∃ a : ST3.NonconstantLoop,
        a.val.trace ⊆ S43.disk r ∧ x.1.multiplicity a ≠ x.2.multiplicity a} ≤
          ENNReal.ofReal ε

def LimitConstruction : Prop :=
  ∃ ν : ProbabilityMeasure ST3.LoopCollection,
    SphereCandidate ν ∧ CanonicalLocalCoupling ν ∧
    ∀ p : Bool, ∃ Q : Measure WallSample,
      P203.SphereGeometry p Q ∧ P203.LocalDiskLimit p Q ∧
      Q.map (fun x => unmarked x.2) = (ν : Measure _)

/-- Loop-shape sigma finiteness, BOTH-side Gaussian characters, actual
lifts, and exact carpets. Sample Campbell sigma finiteness is already
proved from validity in P203Campbell and is not an extra analytic task. -/
def PalmData (Q : Measure WallSample) : Prop :=
  (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) ∧
  SideGaussian (wallCampbell Q) ∧
  (∀ᵐ x ∂wallCampbell Q, ∀ s,
    pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole}) ∧
  SigmaFinite ((wallCampbell Q).map Prod.snd)

theorem preliminary43_of_palm {p : Bool} {Q : Measure WallSample}
    (hg : P203.SphereGeometry p Q) (hp : PalmData Q) : P203.PreliminaryCoupling43 p Q :=
  P203.preliminary43_of_geometry hg hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

theorem wholePlane_of_limit (hF : S43.U6_1a) (h : LimitConstruction) :
    S43.WholePlane := by
  obtain ⟨ν, hν, -⟩ := h
  exact P38.s43_wholePlane_of_candidate hF ν hν.1 hν.2.1 hν.2.2

theorem localCoupling_of_limit (hF : S43.U6_1a) (h : LimitConstruction) :
    S43.WholePlaneLocalCoupling := by
  obtain ⟨ν, hν, hc, -⟩ := h
  intro μ hμ r ε hr hε
  rw [P38.s43_wholePlane_law_unique hμ hν.1]
  obtain ⟨R₀, hR₀, hR⟩ := hc r ε hr hε
  refine ⟨R₀, hR₀, fun R hRR νR hνR => ?_⟩
  have hpos : 0 < R := lt_of_lt_of_le hR₀ hRR
  have hd := P38.roundWindow_boundedDisk hpos
  have he : νR = P38.s43DiskLaw hF (P38.roundWindow R) hd :=
    P38.s43_disk_law_unique hνR (P38.s43DiskLaw_spec hF hd)
  obtain ⟨P, hleft, hright, herr⟩ := hR R hRR
  refine ⟨P, ?_, hright, herr⟩
  rw [he]
  exact hleft

end CriticalFK.P801
