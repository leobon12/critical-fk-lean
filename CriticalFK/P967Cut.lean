import CriticalFK.P967Primary

/-! P967: the trees of the entries of a chart. Up to a small mass every node repeats the path of a
node of `finitePrimary` at one of finitely many addresses; the only exceptions are the roots of the
terminals which stop inside of a route. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- The entry `(o,i)` is a terminal which was stopped after at least one step. -/
def Stopped (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (o : Option (Fin c.blocks)) (i : ℕ) : Prop :=
  ∃ p ∈ finiteMosaicPieces x P c.key.requests m, (∃ a t, p.request = .terminal a t) ∧
    p.last ≠ 0 ∧ cutEntry c x P m o i = terminalEntry x p

/-- The path of a node of the cut. -/
def cutPath (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) : S12.SidePath :=
  nodePath ((finiteChartCut c x P m).2.2 o i a)

/-- Every node except the roots of the stopped terminals is a node of the primary tree. -/
def CutAddresses : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address)
      (η : ℝ≥0∞), 0 < η → ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
        finiteChartMeasure p c bound j {z |
          (a ≠ [] ∨ ¬ Stopped c (p.finite j z.1) (p.scale j) z.2 o i) ∧
          cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ restPath ∧
          ∀ b ∈ F, cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ nodePath
            (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)} ≤ η

/-- The rest of a route after a stop. -/
def TerminalRoots : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ),
      Held (finiteChartMeasure p c bound) fun j z =>
        if Stopped c (p.finite j z.1) (p.scale j) z.2 o i then
          cutPath c (p.finite j z.1) (p.scale j) z.2 o i [] else restPath

theorem CutPaths_of (h1 : CutAddresses) (h2 : TerminalRoots) : CutPaths := by
  intro Ω _ p hp c bound o i a η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  obtain ⟨F, hF⟩ := h1 Ω p hp c bound o i a (η/2/2) hη4
  obtain ⟨R, hR, hR'⟩ := h2 Ω p hp c bound o i (η/2/2) hη4
  have hθ : 0 < η / 2 / (F.card + 1) := ENNReal.div_pos hη2.ne' (by finiteness)
  choose S hS hS' using fun b => PrimaryPaths_of Ω p hp c bound b _ hθ
  refine ⟨(⋃ b ∈ F, S b) ∪ (R ∪ {restPath}), (F.isCompact_biUnion fun b _ => hS b).union
    (hR.union isCompact_singleton), ?_⟩
  filter_upwards [hF, hR', (Finset.eventually_all F).2 fun b _ => hS' b] with j g1 g2 g3
  refine (measure_mono (t := (⋃ b ∈ F, _) ∪ (_ ∪ _)) fun z hz => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add ((measure_biUnion_finset_le F _).trans
      (Finset.sum_le_sum g3)) ((measure_union_le _ _).trans (add_le_add g1 g2))).trans ?_))
  · change cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ∉ _ at hz
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_singleton_iff] at hz
    obtain ⟨hz1, hz2, hz3⟩ := hz
    by_cases hs : a ≠ [] ∨ ¬ Stopped c (p.finite j z.1) (p.scale j) z.2 o i
    · by_cases hb : ∃ b ∈ F, cutPath c (p.finite j z.1) (p.scale j) z.2 o i a = nodePath
            (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)
      · obtain ⟨b, hbF, hb⟩ := hb
        left
        refine mem_iUnion₂.2 ⟨b, hbF, ?_⟩
        change nodePath _ ∉ S b
        rw [← hb]
        exact hz1 b hbF
      · push Not at hb
        exact Or.inr (Or.inl ⟨hs, hz3, hb⟩)
    · push Not at hs
      obtain ⟨rfl, hs⟩ := hs
      right; right
      change (if _ then _ else _) ∉ R
      rw [ite_eq_left hs]
      exact hz2
  · rw [ENNReal.add_halves, Finset.sum_const, nsmul_eq_mul]
    have : (F.card : ℝ≥0∞) * (η / 2 / (F.card + 1)) ≤ η / 2 := by
      calc _ ≤ ((F.card : ℝ≥0∞) + 1) * (η / 2 / (F.card + 1)) := by gcongr; exact le_self_add
        _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
    exact (add_le_add this le_rfl).trans (ENNReal.add_halves η).le

end CriticalFK.P967
