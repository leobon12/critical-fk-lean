import CriticalFK.P1064Glue
import CriticalFK.P206PlaneProjection
import CriticalFK.P1063
import CriticalFK.S44StatementsField

/-! P1064: plan for `P1018.Gap2`. Proved here and in P1064Transfer: the
passage from the disks to the sphere law, one lift for all balls (P1064Glue), the two marginals of the
conditional product, the lift on the transported side, both exhaustions. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1064
open S10 P801 P203 P1018

/-- Inner traces, in ALL charts at once. Given a cell the field in it is a
free field with constant height (P38.ae_all_node_properties, P202.fibre_cell).
All charts of a cell are f∘m for one measurable chart f (P38BoundaryChart)
and disc automorphisms m; their dyadic sleeves lie in slightly larger dyadic
collars, with test functions bounded in every scaled C^r norm. So bound the
supremum over ALL smooth collar tests of scale k by a Fourier series in both
variables; its variance is summable in k by P206.sleeve_cov_le
(P206SleeveVariance). This supremum is a countable one, so the good event is
Borel in (cell, field) and Fubini is allowed. -/
def Gap1 : Prop := S43.U6_1a → InnerTraces

/-- Outer traces WITHOUT Mobius invariance (P1085.Gap2 assumes it and would be
circular here). Explore the parent cell (S44.Q13_chart: the loops met by the
trunk are cells of the layer). Such a loop L touches the trunk in one point x;
off a small arc at x its outer collar lies in one component which is cut
off, where the field is fresh with the constant c of the parent (S44.Q13_fresh).
There the mean is c, and the variance is at most the one of the full outer
side, summable by P206.sleeve_cov_le. The collar at the small arc has mean at
most (|c| + 2 heightGap) times its length: let the arc shrink. Countably many
targets and restarts reach every cell, conformal covariance (P38ConformalReadout)
passes from the unit disc to U, and P38.ae_all_node_properties every
node. -/
def Gap2 : Prop := S43.U6_1a → S44.Q13_chart → S44.Q13_fresh → OuterTraces

/-- The forest inside one disk, read in a smaller ball. For the wall of the
node s the bounded side is its cell and D is the subtree at s: take
P801.ae_diskHierarchy_realized and shift addresses. Heights and levels:
P203.node_height_lattice, midpointResidue_step (P203SignedLabels), InnerTraces and
OuterTraces, uniqueness by P205.level_unique. Both signs: first clause of
BoundaryComparison. Null carpets and the points z: P38.ae_point_child_at_every_node
with Fubini. A field on the larger ball becomes a field of the plane by a
cutoff equal to one on the smaller ball; use P1085.angularTrace_restrict_iff. -/
def Gap3 : Prop := S43.U6_1a → BoundaryComparison → InnerTraces → OuterTraces →
  ∀ p : Bool,
    (∀ n R : ℕ, n < R → ∀ᵐ x ∂mixedDiskSamples p R,
      LocalForest n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) ∧
    ∀ (z : ℂ) (R : ℕ), ∀ᵐ x ∂mixedDiskSamples p R, Avoids (pt z) x.2

/-- Exhaustion at infinity. DiskStabilization.1 (StableDiskCouplings) gives for
each r, ε a buffer n such that, for all large R, outside probability ε a cell
of the disk tree contains the closed ball of radius r and lies in
fieldBall n (marginal of CommonSignedCell). This is an event of the counting
measure of the ball n + 1: the set of walls which surround a ball is Borel
(P209Names, P204ArmMeas). Pass it through LocalDiskLimit by
P203.tendsto_measure_real_of_tv, let ε → 0, then take all integers r. -/
def Gap4 : Prop := S43.U6_1a → DiskStabilization →
  ∀ (p : Bool) (Q : Measure WallSample), SphereGeometry p Q → LocalDiskLimit p Q →
    ∀ᵐ x ∂Q, RootExhaustion pole x.2

/-- Deterministic transport by a generator. A chart f of the side g '' V gives
the chart g⁻¹ ∘ f of V; the sleeve tests correspond eventually
(P1085.transportedSleeve_formula, change of variables as in P38Inversion), and k is
the pulled back field plus one period multiple on the punctured plane. No wall
meets the points which g or its inverse send to 0 or pole, so all late sleeves
stay in the punctured plane. The tree is the image under g: null sets by
smoothness off one point, diameters by uniform continuity of g and its inverse,
Jordan disks by composition. -/
def Gap5 : Prop := ∀ (p : Bool) (g : Generator) (J : AuxiliaryField) (S : WallSystem)
  (h k : PlaneField), ValidSystem p S → Avoids pole S → Avoids (pt 0) S →
  Avoids (g.homeo.symm (pt 0)) S → Avoids (g.homeo.symm pole) S →
  IsRealLift J h → ChartLift (chartTransport g J) k → Forest pole h S →
  Forest (g.homeo pole) k (mapSystem g.homeo S)

theorem occurs_mapSystem {f : ST3.Sphere ≃ₜ ST3.Sphere} {S : WallSystem} {W : S10.Wall}
    (hW : Occurs S W) : Occurs (mapSystem f S) (mapWall f W) := by
  obtain ⟨n, hn⟩ := hW
  exact ⟨n, by rw [mapSystem, hn]; rfl⟩

theorem side_mapWall (f : ST3.Sphere ≃ₜ ST3.Sphere) {W : S10.Wall} (hW : W.Valid)
    (s : Side) : (mapWall f W).side s = f '' W.side s := by
  cases s with
  | left => exact P204.wallImage_left f hW
  | right => exact P204.wallImage_right f hW

theorem exhaustion_map {p : Bool} {a : ST3.Sphere} {S : WallSystem}
    (hS : ValidSystem p S) (g : ST3.Sphere ≃ₜ ST3.Sphere) (h : RootExhaustion a S) : RootExhaustion (g a) (mapSystem g S) := by
  intro K hK ha
  obtain ⟨W, s, hW, haW, hs⟩ := h (g ⁻¹' K) (g.isCompact_preimage.2 hK) ha
  refine ⟨mapWall g W, s, occurs_mapSystem hW, ?_, ?_⟩
  · rw [side_mapWall g (hS.1 W hW).1]
    rintro ⟨x, hx, he⟩
    exact haW (g.injective he ▸ hx)
  · rw [side_mapWall g (hS.1 W hW).1]
    intro x hx
    exact ⟨g.symm x, hs (by simpa using hx), by simp⟩

/-- Off infinity the avoided points are points of the plane. -/
theorem avoids_all {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hz : ∀ z : ℂ, ∀ᵐ x ∂Q, Avoids (pt z) x.2) (a : ST3.Sphere) :
    ∀ᵐ x ∂Q, Avoids a x.2 := by
  induction a using OnePoint.rec with
  | infty => exact hg.avoids_pole
  | coe z => exact hz z

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace ChartField := chartField_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩

/-- An almost sure property of both sides holds on the conditional product. -/
theorem ae_pairLaw {Q : ProbabilityMeasure WallSample}
    (hQ : SphereGeometry false (Q : Measure WallSample)) (g : Generator)
    {A B : ChartField → WallSystem → Prop}
    (hA : ∀ᵐ x ∂(Q : Measure WallSample), A (chartPart x.1) x.2)
    (hB : ∀ᵐ x ∂(Q : Measure WallSample),
      B (chartTransport g x.1) (mapSystem g.homeo x.2)) :
    ∀ᵐ x ∂pairLaw Q g, A x.1 x.2.1 ∧ B x.1 x.2.2 := by
  have hl : Measurable (fun x : WallSample => (chartPart x.1, x.2)) :=
    (P1063.measurable_chartPart.comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (fun x : WallSample =>
      (chartTransport g x.1, mapSystem g.homeo x.2)) :=
    ((P1063.measurable_chartTransport g).comp measurable_fst).prodMk
      ((P1063.measurable_mapSystem g.homeo).comp measurable_snd)
  have : IsProbabilityMeasure chartLaw :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.map _))
  have : IsProbabilityMeasure (leftLaw Q) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have : IsProbabilityMeasure (rightLaw Q g) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have hlf : (leftLaw Q).fst = chartLaw := by
    unfold leftLaw chartLaw Measure.fst
    rw [Measure.map_map measurable_fst hl, ← hQ.field,
      Measure.map_map P1063.measurable_chartPart measurable_fst]
    rfl
  have hrf : (rightLaw Q g).fst = chartLaw := by
    rw [← P1063.map_chartTransport g, ← hQ.field,
      Measure.map_map (P1063.measurable_chartTransport g) measurable_fst]
    unfold rightLaw Measure.fst
    rw [Measure.map_map measurable_fst hr]
    rfl
  obtain ⟨h1, h2⟩ := P1063.condProduct_marginals hlf hrf
  have hA' : ∀ᵐ y ∂leftLaw Q, A y.1 y.2 :=
    P202.ae_map_of (G := fun y : ChartSample => A y.1 y.2) hl hA
  have hB' : ∀ᵐ y ∂rightLaw Q g, B y.1 y.2 :=
    P202.ae_map_of (G := fun y : ChartSample => B y.1 y.2) hr hB
  rw [← h1] at hA'
  rw [← h2] at hB'
  have m1 : Measurable (fun x : PairSample => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have m2 : Measurable (fun x : PairSample => (x.1, x.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  exact (ae_of_ae_map m1.aemeasurable hA').and (ae_of_ae_map m2.aemeasurable hB')

/-- The chart field of the transported side has a lift to the plane, although
one distribution need not extend through the deleted point. -/
theorem ae_transport_lift {Q : ProbabilityMeasure WallSample}
    (hQ : SphereGeometry false (Q : Measure WallSample)) (g : Generator) :
    ∀ᵐ x ∂(Q : Measure WallSample), ∃ k, ChartLift (chartTransport g x.1) k := by
  have h : ∀ᵐ u ∂chartLaw, ∃ k, ChartLift u k :=
    P202.ae_map_of (G := fun u : ChartField => ∃ k, ChartLift u k)
      P1063.measurable_chartPart (ae_of_all _ fun J => ⟨J.rep, rfl⟩)
  rw [← P1063.map_chartTransport g, ← hQ.field] at h
  exact ae_of_ae_map measurable_fst.aemeasurable
    (ae_of_ae_map (P1063.measurable_chartTransport g).aemeasurable h)

theorem chartLift_of_real {J : AuxiliaryField} {h : PlaneField} (hh : IsRealLift J h) :
    ChartLift (chartPart J) h := by
  subst hh
  exact (P206.localField_reduce deletedPlane h).symm

theorem Gap2_plan (hq : S44.Q13_chart) (hf : S44.Q13_fresh)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) :
    P1018.Gap2 := by
  intro hF _ hb hd Q hg hl g
  obtain ⟨hforest, hpoint⟩ := h3 hF hb (h1 hF) (h2 hF hq hf) false
  have hz : ∀ z : ℂ, ∀ᵐ x ∂(Q : Measure WallSample), Avoids (pt z) x.2 :=
    fun z => ae_avoids hF hg hl z (hpoint z)
  have hbase : ∀ᵐ x ∂(Q : Measure WallSample), ValidSystem false x.2 ∧
      RootExhaustion pole x.2 ∧ ∃ h, IsRealLift x.1 h ∧ Forest pole h x.2 := by
    filter_upwards [ae_localForest hF hg hl hforest, hg.valid, hg.avoids_pole,
      h4 hF hd false Q hg hl] with x hx hv hp he
    exact ⟨hv, he, forest_of_local hv hp hx⟩
  have hpair := ae_pairLaw hg g
    (A := fun u S => ∃ h, ChartLift u h ∧ RootExhaustion pole S ∧
      RootedSphereHierarchy pole h S)
    (B := fun u S => ∃ k, ChartLift u k ∧ RootExhaustion (g.homeo pole) S ∧
      RootedSphereHierarchy (g.homeo pole) k S)
    (hbase.mono fun x ⟨hv, he, h, hh, hr⟩ =>
      ⟨h, chartLift_of_real hh, he, rooted_of_forest hv hr⟩)
    (by
      filter_upwards [hbase, ae_transport_lift hg g, hg.avoids_pole, hz 0,
        avoids_all hg hz (g.homeo.symm (pt 0)), avoids_all hg hz (g.homeo.symm pole)]
        with x ⟨hv, he, h, hh, hr⟩ ⟨k, hk⟩ a1 a2 a3 a4
      exact ⟨k, hk, exhaustion_map hv g.homeo he,
        rooted_of_forest (P1063.mapSystem_valid g.homeo hv)
          (h5 false g x.1 x.2 h k hv a1 a2 a3 a4 hh hk hr)⟩)
  filter_upwards [hpair] with x ⟨⟨h, a, b, c⟩, ⟨k, d, e, f⟩⟩
  exact ⟨h, k, a, d, b, e, c, f⟩

#print axioms Gap2_plan
end CriticalFK.P1064
