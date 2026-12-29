import CriticalFK.P1432Kernel

/-! P1432: the one-surface whole-wall argument, with two independent geometric steps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1432
open I01 P701

/-- Couple embedded trees inside a common wall, without mentioning chart limits or profiles.
Use S10.P6_1_local and P545.walled_null (P545Walls.lean) to select a common wall;
S09.P5_16 and S16.U8_7c give positive support for its noncentral positive caller.
Reroot outside its disk, choose the same colour and source, and share all descendants.
Use P598.treeBelow/SameChild (P598Tree.lean) to renumber the two ancestral addresses.
Disintegrate on FieldInput, which is standard Borel; do not lift back to arbitrary Ω.
Only marginal absolute continuity is required. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw x →
      (∀ᵐ p ∂P, S16.localFields U p.1 = S16.localFields U p.2 ∧
        ∃ wall side, S16.WholeWallAround p.1 K U wall side) →
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
        Q.map Prod.fst ≪ fieldInputLaw .marks x ∧
        Q.map Prod.snd ≪ fieldInputLaw .marks x ∧
        ∀ᵐ q ∂Q, SharedChild K U q.1.1 q.2.1

/-- The isolated-disk chart calculation (p.144), independent of the field coupling.
For a positive fresh caller use a terminal at time zero, put all exterior pieces
in nuisance, and use its free size coordinate to give the same local lattice type.
TreeChartRead/ChartsFromInput and the actual chart cut identify its reindexed tree;
the embedded descendants identify all refined places. Use the stable chart bounds
and positive mark cylinders to obtain a nonzero common signature measure.
P598.reading_exists supplies G,f; P1432.reading_kernel already handles kernels.
The full-measure set removes arbitrary versions and junk inputs. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L →
    ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∀ (G : Set P598.Marked) (f : P598.Marked → P598.BlockData),
      P598.IsReading .marks x L K (U : Set ℂ) G f →
      ∃ S : Set SurfaceInput, (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) ∧
        ∀ v ∈ S, ∀ w ∈ S, SharedChild K U v w →
          ∃ η : Measure LocalSignature, η ≠ 0 ∧
            η ≪ signatureKernel G f v ∧ η ≪ signatureKernel G f w

theorem Gap1_plan (h1 : CriticalFK.P1432.Gap1) (h2 : CriticalFK.P1432.Gap2)
    (hb : CriticalFK.I01.SurfaceBlockExtractionExists)
    (hr : CriticalFK.I01.L7_20_readout_actual)
    (hk : CriticalFK.I01.L7_20_kernels_actual)
    (hc : CriticalFK.I01.ChartsFromInput)
    (hi : CriticalFK.I01.FieldInputMeasurable) : CriticalFK.P545.Gap1 := by
  intro Ω _ x T hx hT hl K U hK P hP p1 p2 hp
  obtain ⟨Φ,hΦ⟩ := hr
  obtain ⟨r,Ω',_,y,L,-,-,e,hy⟩ :=
    hb .free Ω x T (stageReaders Φ T) hx hT hl (fun j c b => hΦ.1 _ c b)
  have hy' : IsSurfaceBlocks .free y (T.restrict r) (stageReaders Φ (T.restrict r)) L := hy
  have fx := input_congr hi hx hy'.1 hl hy'.2.2.1 e
  have dx := experiment_congr hi hx hy'.1 hl hy'.2.2.1 e K U
  have fy : fieldsLaw y = fieldsLaw x := by unfold fieldsLaw; rw [fx]
  obtain ⟨Q,qf,q1,q2,hq⟩ := h1 Ω' y hy'.1 K U hK P hP (fy ▸ p1) (fy ▸ p2) hp
  obtain ⟨G,f,hread⟩ := P598.reading_exists hc hy' (by decide : ReadChart.marks ≠ .finite) hK (U : Set ℂ)
  obtain ⟨S,hS,hcommon⟩ := h2 Ω' y _ _ L hy' K U hK G f hread
  have := (P589.surface_core _ y hy'.1).1
  have := P599.companion_markov hi .free y hy'.1 .marks (by decide)
  have hs := (P589.surface_core _ y hy'.1).2.2.1
  have hφ := (P589.SurfaceInputMeasurable_of .free Ω' y hy'.1).2
  have he : (fieldInputLaw .marks y).map Prod.fst = y.primary.law.map (surfaceInput y) := by
    rw [P599.fieldInputLaw_eq .marks y hs hφ]
    exact Measure.fst_compProd _ _
  have hSF : ∀ᵐ v ∂fieldInputLaw .marks y, v.1 ∈ S := by
    rw [← he] at hS
    exact ae_of_ae_map measurable_fst.aemeasurable hS
  refine ⟨Q,qf,fx ▸ q1,fx ▸ q2,?_⟩
  rw [← dx]
  apply fullKernels_of_overlap hi hk hΦ hy' hK U hread Q q1 q2
  filter_upwards [hq,
    ae_of_ae_map measurable_fst.aemeasurable (q1.ae_le hSF),
    ae_of_ae_map measurable_snd.aemeasurable (q2.ae_le hSF)] with q hq s1 s2
  exact hcommon _ s1 _ s2 hq

end CriticalFK.P1432

#print axioms CriticalFK.P1432.Gap1_plan
