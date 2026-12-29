import CriticalFK.P221Callers
import CriticalFK.P221Comparison
import CriticalFK.P221CanonicalReadout
import CriticalFK.P221ExteriorBalls
import CriticalFK.P221SphereNull
import CriticalFK.P221WallRegularity
import CriticalFK.P221BoundedComposition
import CriticalFK.P220Experiments

/-! Independent proof interfaces for the remaining P221 work. No gap below
mentions another gap. Conditional interfaces let their proofs run in parallel;
the assembly supplies those interfaces explicitly. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

structure PlanGeometry (J : AuxiliaryField) : Prop where
  valid : ∀ p, ValidSystem p (walls p J)
  planar : P220.Planar (comparisonWalls J)
  reach : ∀ d, IsGraphDepth d → ∀ root base,
    (comparisonWalls J root).isSome → (comparisonWalls J base).isSome →
      d (comparisonWalls J) root base < ⊤
  side_nonempty : ∀ base W, comparisonWalls J base = some W →
    WallParity false W → ∀ s, (points (sideWindow W s)).Nonempty

def PlanSideReaders (J : AuxiliaryField) : Prop :=
  ∀ base W, comparisonWalls J base = some W → WallParity false W → ∀ s,
    RawDirichletReads (P211.sideNode J W s) ∧ IsRealLift J (liftAtWall J W)

def SideBallReadout (J : AuxiliaryField) (base : ℕ) (W : S10.Wall)
    (s : Side) : Prop :=
  ∀ n, rawDrawing (sideWindow W s) (baseMean W s) (baseField J W s) n ∩
    points (sideWindow W s) =
      (pt ⁻¹' fullWallBall (comparisonWalls J) base n) ∩ points (sideWindow W s)

def OrdinarySideBalls (J : AuxiliaryField) : Prop :=
  ∀ base W, comparisonWalls J base = some W → WallParity false W →
    ∀ s, SideBallReadout J base W s

def AllSideComposition : Prop :=
  ∀ U : Window, IsDirichletDomain U → ∀ m : ℝ,
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap),
      P211.Comp2 (rootNode U m h) ∧ P211.Sel (rootNode U m h)

def GraphComponentCharts (J : AuxiliaryField) : Prop :=
  ∀ root W, comparisonWalls J root = some W → WallParity false W →
    ∀ n x, x ∈ (pt ⁻¹' fullWallBall (comparisonWalls J) root n)ᶜ →
      ∃ G : Set Sph, JordanDisk G ∧ pt ⁻¹' G = connectedComponentIn
        (pt ⁻¹' fullWallBall (comparisonWalls J) root n)ᶜ x

def GraphComponentNull (J : AuxiliaryField) : Prop :=
  ∀ root W, comparisonWalls J root = some W → WallParity false W →
    ∀ n ε, 0 < ε →
      let D := (pt ⁻¹' fullWallBall (comparisonWalls J) root n)ᶜ
      (connectedComponentIn D ''
        {x ∈ D | ε ≤ sDiam (closure (pt '' connectedComponentIn D x))}).Finite

/-- Use P220.planar_comparison (P220Separator.lean), P220.depth_finite
(P220Reach.lean), and P220.Nice (P220Nice.lean). Transfer the corrected
P201.U6_1a_new and the named wall-law inputs; never use obsolete S10.U6_1a.
Empty slots are excluded; side_nonempty concerns finite coordinates only. -/
def Gap1 : Prop := S10.L6_8 → ∀ᵐ J ∂auxiliaryLaw, PlanGeometry J

/-- Use wall_rawProperty_new and caller_raw_readers_new (P221WallRegularity.lean),
P208.selected_liftAtWall_of (P208Traces.lean), and callerFrom_root
(P221WallReaders.lean). Named U6_1b and U6_1h are the wall-law inputs.
Keep exterior sides and quantify nonempty raw nodes, not only active nodes. -/
def Gap2 : Prop := ∀ᵐ J ∂auxiliaryLaw, PlanSideReaders J

/-- Bounded.ae_comp and Bounded.ae_sel (P221BoundedComposition.lean) finish the
bounded case. Use P201.exists_punct (P201Punct.lean), exists_inv
(P201TrE.lean), and maps_agree (P201New.lean),
with punct_cells_inside and full_rim_ae (P221PunctRim.lean), to transfer
through the punctured disk. This is a Gaussian identity, with no wall input. -/
def Gap3 : Prop := AllSideComposition

/-- Use raw_root_ball_eq (P221RawRoot.lean), rawDrawing_restrict_of_image_eq
(P221RawShift.lean), wall_raw_nice_new (P221WallRegularity.lean), and
P211.Ctx/P209.U6_2b for the wall state. Use the corrected closed Gaussian
input, not S10.U6_1a. All generations here are raw, including terminal restarts. -/
def Gap4 : Prop := ∀ᵐ J ∂auxiliaryLaw,
  ∀ base W, comparisonWalls J base = some W → WallParity false W →
    ∀ s, IsJordanWindow (sideWindow W s) → SideBallReadout J base W s

/-- Use the two inductions in P221ExteriorBalls.lean, the planar cell/contact
lemmas in P221PlaneCells.lean, P221PlaneNear.lean, P221PlaneComp.lean and
P221PlaneContact.lean. Transfer the supplied composition with
wall_rawProperty_new; root_wall_confinement_all_sides is already proved.
The missing work is the wall-state induction, not the graph-ball induction. -/
def Gap5 : Prop := AllSideComposition → ∀ᵐ J ∂auxiliaryLaw,
  ∀ base W, comparisonWalls J base = some W → WallParity false W →
    ∀ s, ¬ IsJordanWindow (sideWindow W s) → SideBallReadout J base W s

/-- Use graphLocalMesh_of_raw (P221GlobalMesh.lean), finite_large_raw_side
(P221WallRawMesh.lean), and wall_raw_nice_new (P221WallRegularity.lean).
L6_8 contributes its active mesh and stage-null-family clauses, with terminal
nodes handled by P221Mesh.lean. Replace the obsolete Gaussian input in the
old graphLocalMesh_ae_of adapter. No exterior composition is needed. -/
def Gap6 : Prop := S10.L6_8 →
  ∀ᵐ J ∂auxiliaryLaw, ∀ d, IsGraphDepth d → GraphLocalMesh d J

/-- Use raw_complement_covered/raw_node_is_component (P221RawComponents.lean),
the two sides of the ordinary root, and P212.jordan_cells (P212Contact.lean).
Transfer the raw Jordan property to wall-selected fields using the sample
law; exterior cells need spherical charts, not bounded planar windows.
The supplied OrdinarySideBalls interface avoids depending on its proof. -/
def Gap7 : Prop := ∀ᵐ J ∂auxiliaryLaw,
  OrdinarySideBalls J → GraphComponentCharts J

/-- Use the supplied side-ball identities and raw component coverage
(P221RawComponents.lean); induct on the finite generation, retaining only
the finitely many parents of diameter at least epsilon. Use L6_8's stage
null family and the wall-side law. Work in spherical diameter for exterior
cells; do not assert planar boundedness or uniformity over all generations. -/
def Gap8 : Prop := S10.L6_8 → ∀ᵐ J ∂auxiliaryLaw,
  OrdinarySideBalls J → GraphComponentNull J

theorem plan_caller_readout {J : AuxiliaryField} (hg : PlanGeometry J)
    (hread : PlanSideReaders J) (hball : OrdinarySideBalls J)
    {d : DepthReader} (hd : IsGraphDepth d) {root : ℕ}
    (hr : (comparisonWalls J root).isSome) {C : UnroutedCaller}
    (hc : CanonicalCaller d J root C) :
    CallerGraphReadout (comparisonWalls J) root C ∧
      ∃ h : PlaneField, IsRealLift J h ∧ C.node.field = restrictField C.node.domain h := by
  obtain ⟨base, s, a, W, hb, hp, hsep, rfl, hpres⟩ := hc
  have hroot := callerFrom_root d J root base s a W hb
  have hne : (points (callerFrom d J root base s a).node.domain).Nonempty := by
    apply present_nonempty (callerFrom d J root base s a).root _ hpres
    rw [hroot]
    exact hg.side_nonempty base W hb hp s
  have hrn : (wallTrace (comparisonWalls J) root).Nonempty := by
    cases he : comparisonWalls J root with
    | none => simp [he] at hr
    | some V => simpa [wallTrace, he] using
        (P202.trace_connected (hg.planar.valid root V he)).nonempty
  have hfront : frontier (points (sideWindow W s)) ⊆
      pt ⁻¹' wallTrace (comparisonWalls J) base := by
    rw [finite_frontier_side (hg.planar.valid base W hb) s]
    simp [wallTrace, hb]
  refine ⟨callerFrom_graphReadout hd J hg.planar root base W hb s a hrn hsep
    (hg.reach d hd root base hr (by rw [hb]; rfl))
    (hread base W hb hp s).1 (hball base W hb hp s) hfront hne, ?_⟩
  refine ⟨liftAtWall J W, (hread base W hb hp s).2, caller_field_restrict _ _ ?_⟩
  rw [hroot]
  rfl

theorem plan_graph_passages {J : AuxiliaryField}
    (hc : GraphComponentCharts J) (hn : GraphComponentNull J)
    {root : ℕ} {W : S10.Wall} (hr : comparisonWalls J root = some W)
    (hp : WallParity false W) : GraphPassages (comparisonWalls J) root := by
  intro n z r R hrR
  exact finite_external_passages_of_spherical_null_family _ z r R hrR
    (hn root W hr hp n) (hc root W hr hp n)

theorem P6_11_crossing_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hs : S11.L6_10) (hm : S10.L6_8) (hl : S10.P6_1_local) :
    S11.P6_11_crossing := by
  have hone : ∀ᵐ J ∂auxiliaryLaw,
      PlanGeometry J ∧ PlanSideReaders J ∧ OrdinarySideBalls J ∧
      (∀ d, IsGraphDepth d → GraphLocalMesh d J) ∧
      GraphComponentCharts J ∧ GraphComponentNull J := by
    filter_upwards [h1 hm, h2, h4, h5 h3, h6 hm, h7, h8 hm]
      with J hg hr hb he hmesh hc hn
    have hball : OrdinarySideBalls J := by
      intro base W hW hp s
      by_cases hD : IsJordanWindow (sideWindow W s)
      · exact hb base W hW hp s hD
      · exact he base W hW hp s hD
    exact ⟨hg, hr, hball, hmesh, hc hball, hn hball⟩
  intro d hd K U p q hbuf κ hκ
  filter_upwards [hs d hd K U p q hbuf κ hκ, ae_all_extensions hone U κ hκ,
    P220.conditional_sameLocalWalls hl U κ hκ,
    P220.conditional_localField U κ hκ] with x hx hg hw hf
  filter_upwards [hx, hg, hw, hf] with J hshield hgood hwall hfield
  intro roots hroots
  have hocc (s : ℕ) : (comparisonWalls (J s) (roots s)).isSome := by
    obtain ⟨W, hW, _⟩ := hroots s
    rw [hW]; rfl
  have hcaller (s : ℕ) (C : UnroutedCaller)
      (hc : CanonicalCaller d (J s) (roots s) C) :=
    plan_caller_readout (hgood s).1 (hgood s).2.1 (hgood s).2.2.1 hd (hocc s) hc
  apply finiteCallerPatterns_of_graph_readouts hd hbuf.1 (hshield roots hroots)
    (fun s t => P220.follows_comparison (P209.isOpen_onSphere U)
      (hgood s).1.valid (hgood t).1.valid (hwall s t))
    (fun s => comparisonWalls_null (J s) (hgood s).1.valid)
    (fun s => (hgood s).2.2.2.1 d hd) hocc
  · intro s
    obtain ⟨W, hW, hp, _⟩ := hroots s
    exact plan_graph_passages (hgood s).2.2.2.2.1 (hgood s).2.2.2.2.2 hW hp
  · exact fun s C hc => (hcaller s C hc).1
  · exact fun s C hc => (hcaller s C hc).2
  · exact fun s t => (hfield s).trans (hfield t).symm

theorem P6_11_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hs : S11.L6_10) (hm : S10.L6_8) (hl : S10.P6_1_local) : S11.P6_11 :=
  (P6_11_iff_crossing_of hs).mpr
    (P6_11_crossing_plan h1 h2 h3 h4 h5 h6 h7 h8 hs hm hl)

#print axioms D6_caller_of
#print axioms P6_11_crossing_plan
#print axioms P6_11_plan

end CriticalFK.P221
