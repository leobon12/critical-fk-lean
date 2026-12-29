import CriticalFK.P1423Upper

/-! P1423. `P524.Gap3` from the repaired cover input: the upper
prototype event is taken with the liminf. The repaired input implies the present one. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1423
open S17

/-- Repaired text of `S17.UpperPrototype`. -/
def UpperPrototype {Ω O W} (E : ℤ → PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) (K : ℝ) (i : ℤ) : Set Ω :=
  {ω | liminf (fun j => normalizedWinding (E i) g s j ω) atTop ≤ ENNReal.ofReal K}

/-- `S17.ExtractionInput` with the repaired upper event; all other clauses are unchanged. -/
def ExtractionInput {Ω O W} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ α q a b : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable D ∧ OrdinaryBand O g s ∧
    (∀ i, (E i).PositiveUnits ∧ MeasurableReader (E i) ∧ Splicing (E i)) ∧
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧
      ∀ i, LocalEdgeMesh (E i) ω ∧ ClosedAttainability (E i) ω) ∧
    JointUnitTransport μ E D ξ ∧
    ∃ g', WiderBand g g' ∧
      ShellTransfer μ (E 0) D g' (UpperPrototype E g s) (LowerPrototype E g s) ξ α q a b

/-- `I01.OrdinaryShortcutInput` with the repaired upper event. -/
def OrdinaryShortcutInput : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ q a b : ℝ, 0 < q ∧ q < 1/8 ∧ 0 < a ∧ 0 < b ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω),
        ExtractionInput x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
          I01.shellGeometry I01.prototypeShell ξ.val (1/10) q a b

theorem upperPrototype_subset {Ω O W} (E : ℤ → PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) (K : ℝ) (i : ℤ) :
    S17.UpperPrototype E g s K i ⊆ UpperPrototype E g s K i := by
  exact fun _ h => h   -- the corrected text is installed: the two events are the same

/-- The repair makes the input stronger, so the present consumers keep their proofs. -/
theorem extractionInput_old {Ω O W} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℤ → PassageData Ω O W} {D : Ω → P02.Distance O}
    {g : S15.ShellGeometry} {s : S15.Shell} {ξ α q a b : ℝ}
    (h : ExtractionInput μ E D g s ξ α q a b) : S17.ExtractionInput μ E D g s ξ α q a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, g', hg', κ, hκ, hcov⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, g', hg', κ, hκ, fun I G hI K hK => ⟨fun K₀ hK₀ hH => ?_,
    (hcov I G hI K hK).2⟩⟩
  exact (hcov I G hI K hK).1 K₀ hK₀ fun N hN => ⟨(hH N hN).1, fun i hi =>
    (measure_mono (compl_subset_compl.2 (upperPrototype_subset E g s K₀ i))).trans
      ((hH N hN).2 i hi)⟩

theorem shortcutInput_old (h : OrdinaryShortcutInput) : I01.OrdinaryShortcutInput := by
  intro ξ D hD
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := h ξ D hD
  exact ⟨q, a, b, hq, hq8, ha, hb, fun Ω _ x => extractionInput_old (hin Ω x)⟩

/-- `P524.Gap3`, exactly as typed, from the repaired cover input. -/
theorem Gap3_of_repaired (h : OrdinaryShortcutInput) (hv : I01.WindingQuantiles)
    (hl : I01.QuantileLevelChange) : P524.Gap3 := by
  intro e he ξ D hD Ω _ z _ hden hb
  obtain ⟨q, a, b, hq, hq8, ha, hb0, hin⟩ := h ξ D hD
  obtain ⟨-, hDm, -, hE, hreg, -, g', hg', hcov⟩ := hin Ω z
  exact finite_of_cover hv hl he hq (by linarith) ha hb0 z hden hb
    (fun _ _ => Subset.rfl) hDm (hE 0).2.2 (hE 0).1 hg'.1
    (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) hcov

end CriticalFK.P1423

#print axioms CriticalFK.P1423.finite_of_cover
#print axioms CriticalFK.P1423.shortcutInput_old
#print axioms CriticalFK.P1423.Gap3_of_repaired
