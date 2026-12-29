import CriticalFK.P1163Soft
import CriticalFK.P1163Trees
import CriticalFK.P874Names
import CriticalFK.P594Plan
import CriticalFK.P1290Gap2
import CriticalFK.P1289Readers

/-! P1163: the callers which a chart names, and the subtree of the limit tree below such a
caller. The tree is rebuilt from the branches of the two central callers; the branch of one
caller is rebuilt from the cut and the branches of the named callers strictly below it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1163
open I01

/-- Requests whose piece contains triangles of its caller. A bridge exposes one edge only, a
fresh mark nothing; the central ring belongs to no caller. -/
def holds : MosaicRequest → Bool
  | .sweep _ _ _ | .face _ _ | .chunk _ _ _ _ | .terminal _ _ => true
  | _ => false

/-- All callers on the way to such a request, by their chronological names, and the two roots.
(A bridge alone could name a caller inside of a retained terminal.) -/
def names (c : FiniteChartCode) : Finset S12.Address :=
  ([] :: [0] :: ((mosaicRequests c.key.requests).filter holds).flatMap fun r =>
    r.address.inits).toFinset

theorem nil_mem (c : FiniteChartCode) : ([] : S12.Address) ∈ names c := by simp [names]
theorem red_mem (c : FiniteChartCode) : ([0] : S12.Address) ∈ names c := by simp [names]

/-- The finite tree below the caller named e; empty when there is no such caller. -/
def finiteBranch (x : PalmSample) (P : ℝ) (e : S12.Address) : S12.PrimaryInput :=
  ((mosaicCaller x e).map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary

/-- The same with an address of the primary tree is a subtree. -/
theorem subtree_eq (x : PalmSample) (P : ℝ) (a : S12.Address) :
    subtree a (finitePrimary x P (pairAreaUnit P)) =
      ((finiteCaller x a).map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD
        S12.emptyPrimary := by
  cases h : finiteCaller x a with
  | some d => exact subtree_finitePrimary x a d h P _
  | none =>
    funext b
    simp [subtree, finitePrimary, finiteCaller_below, h, S12.emptyPrimary, rekey]

theorem continuous_rekey (n : ℕ) : Continuous (rekey n) :=
  continuous_id.sumMap (continuous_const.prodMk continuous_snd)

theorem continuous_subtree (a : S12.Address) : Continuous (subtree a) :=
  continuous_pi fun b => (continuous_rekey _).comp (continuous_apply _)

instance tree_t2 : T2Space S12.PrimaryInput := inferInstance
instance tree_nonempty : Nonempty S12.PrimaryInput := ⟨S12.emptyPrimary⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- The limit tree below the caller named e. -/
def branch (p : PrimaryData Ω) (ω : Ω) (e : S12.Address) : S12.PrimaryInput :=
  limUnder atTop fun j => finiteBranch (p.finite j ω) (p.scale j) e

/-- The caller named e stands at the address a of the primary tree from some size on. -/
def PlacedAt (p : PrimaryData Ω) (ω : Ω) (e a : S12.Address) : Prop :=
  ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) e = finiteCaller (p.finite j ω) a

theorem placed_nil (p : PrimaryData Ω) (ω : Ω) : PlacedAt p ω [] [] :=
  .of_forall fun _ => P874.root_names.1
theorem placed_red (p : PrimaryData Ω) (ω : Ω) : PlacedAt p ω [0] [0] :=
  .of_forall fun _ => P874.root_names.2

theorem branch_tendsto {p : PrimaryData Ω} {ω : Ω} {e a : S12.Address} (h : PlacedAt p ω e a)
    (hl : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    Tendsto (fun j => finiteBranch (p.finite j ω) (p.scale j) e) atTop
      (𝓝 (subtree a (p.limit ω).tree)) := by
  refine (((continuous_subtree a).tendsto _).comp (tendsto_pi_nhds.2 hl)).congr' ?_
  filter_upwards [h] with j hj
  simp only [Function.comp, subtree_eq, finiteBranch, hj]

theorem branch_eq {p : PrimaryData Ω} {ω : Ω} {e a : S12.Address} (h : PlacedAt p ω e a)
    (hl : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    branch p ω e = subtree a (p.limit ω).tree := (branch_tendsto h hl).limUnder_eq

/-- What may be used for the caller e: the cut, and the branches of the named callers
strictly below e. -/
def known (c : FiniteChartCode) (p : PrimaryData Ω) (L : BlockLimits Ω) (e : S12.Address)
    (z : Ω × MosaicMarks) : ChartCut c × (S12.Address → S12.PrimaryInput) :=
  (L.cut c z, fun f => if f ∈ names c ∧ P594.Above e f then branch p z.1 f else S12.emptyPrimary)

/-- Both sources read the property q of the branch at e by one Borel map. -/
def ReadsBranch {B : Type} [MeasurableSpace B] (q : S12.PrimaryInput → B) : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable → ∀ e ∈ names c,
      Common (allChartMeasure x.primary c) (allChartMeasure y.primary c)
        (known c x.primary L e) (fun z => q (branch x.primary z.1 e))
        (known c y.primary N e) (fun z => q (branch y.primary z.1 e))

theorem labels_of {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    PrimaryLabels x.primary := by
  cases κ with
  | free => exact hx.1.1.1.2.2.2.2.2.2.2.1
  | unit n => exact hx.1.2.2.2.2.2.2.2.2.1

theorem births_of {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    S12.D7_1 (primaryExperiment x.primary) := by
  cases κ with
  | free => exact hx.1.1.1.2.2.1
  | unit n => exact hx.1.2.2.2.1

theorem ae_chart {p : PrimaryData Ω} {c : FiniteChartCode} {q : Ω → Prop}
    (h : ∀ᵐ ω ∂p.law, q ω) : ∀ᵐ z ∂allChartMeasure p c, q z.1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)

/-- The whole tree from the branches of the two central callers. -/
theorem tree_of_roots {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, joinCentral (branch x.primary ω [], branch x.primary ω [0]) =
      (x.primary.limit ω).tree := by
  filter_upwards [labels_of hx, (births_of hx).2.2.1] with ω h1 h2
  rw [branch_eq (placed_nil _ _) fun a => (h1 a).2.2.2,
    branch_eq (placed_red _ _) fun a => (h1 a).2.2.2]
  exact joinCentral_subtrees _ fun a v hv => (h2.2.2 a v hv).1

end CriticalFK.P1163
