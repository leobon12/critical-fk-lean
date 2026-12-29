import CriticalFK.P888Lengths

/-! P888: Borel chart versions and the normalized marked-cell kernel.
These interfaces separate geometric measurability, disk laws, and tree
conditioning. Their propositions contain no references to gap constants. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P888
open S49 ST3 P719

/-- A single Borel chart version, with equality on every valid geometric
input and almost everywhere at the root and at each occupied cell.
The exact good-input equality makes the interface usable for normalized
conditional laws that need not be absolutely continuous with duoLaw. -/
structure ViewVersion (R : Reader) (V : MDuo → Core) : Prop where
  measurable : Measurable V
  good : ∀ p : MDuo, p.2 ∈ H → (R.disk p.1).IsSimpleDisjoint →
    (∀ i : Occurrence (R.disk p.1), (occurrenceLoop i).trace ⊆ half) →
      V p = view R p
  root : V =ᵐ[markedLaw] view R
  cell : ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    (fun p => V (content s σ p)) =ᵐ[markedLaw.restrict (At s σ)]
      (fun p => view R (content s σ p))

/-- The recentered normalized conditional disk, marked by its own area,
has the core law of its total perimeter. All measurable tests hold on
one full set of length pairs, so a parent-dependent test can be used. -/
def KernelLaw (V : MDuo → Core) : Prop :=
  ∀ v : ℝ, ∀ᵐ q ∂P467.rho 2,
    ∀ F : Core → ℝ≥0∞, Measurable F →
      ∫⁻ x, P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x)
          ∂P467.kd 2 (S41.heights v v) q =
        ∫⁻ y, F y ∂coreLaw (q.1 + q.2)

theorem ViewVersion.mview {R : Reader} {V : MDuo → Core}
    (hV : ViewVersion R V) : AEMeasurable (view R) markedLaw :=
  hV.measurable.aemeasurable.congr hV.root

theorem ViewVersion.mcell {R : Reader} {V : MDuo → Core}
    (hV : ViewVersion R V) (c1 : S41.C1) (c2 : S41.C2)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    NullMeasurableSet (At s σ) markedLaw ∧
      AEMeasurable (fun p => view R (content s σ p))
        (markedLaw.restrict (At s σ)) := by
  have hm := P610.free_measurable c1 c2 s hσ
  exact ⟨hm.1, (hV.measurable.comp_aemeasurable hm.2.1).congr (hV.cell s σ hσ)⟩

end CriticalFK.P888
#print axioms CriticalFK.P888.ViewVersion.mcell
