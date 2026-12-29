import CriticalFK.P366Covers
import CriticalFK.P369
import CriticalFK.P372
import CriticalFK.I01StatementsOrdinaryShortcuts

/-! Small circuits from the shell covers, without the edge mesh. `S17.VanishingEdgeMesh` in the unbounded
prototype chart asks for a Euclidean bound on ALL edges, also near ∞; the covers do not need it.
`CoverInput` keeps the clauses of `I01.OrdinaryShortcutInput` which (9.11) uses. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open S17

/-- `S17.ExtractionInput` without edge mesh and closed attainability. -/
def Core {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} (μ : Measure Ω)
    (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ α q a b : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ OrdinaryBand O g s ∧
    (∀ i, (E i).PositiveUnits ∧ MeasurableReader (E i) ∧ Splicing (E i)) ∧
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) ∧ JointUnitTransport μ E D ξ ∧
    ∃ g', WiderBand g g' ∧
      ShellTransfer μ (E 0) D g' (UpperPrototype E g s) (LowerPrototype E g s) ξ α q a b

/-- `I01.OrdinaryShortcutInput` without edge mesh and closed attainability. -/
def CoverInput : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ q a b : ℝ, 0 < q ∧ q < 1/8 ∧ 0 < a ∧ 0 < b ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω),
        Core x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
          I01.shellGeometry I01.prototypeShell ξ.val (1/10) q a b

theorem coverInput_of (h : CriticalFK.I01.OrdinaryShortcutInput) : CoverInput := by
  intro ξ D hD
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := h ξ D hD
  refine ⟨q, a, b, hq, hq8, ha, hb, fun Ω _ x => ?_⟩
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := hin Ω x
  exact ⟨h1, h3, h4, h5.mono fun ω h => h.1, h6, h7⟩

/-- A finite upper factor and the shell covers give small circuits around every point. -/
theorem circuits {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    {μ : Measure Ω} {E : ℤ → PassageData Ω O W} {D : Ω → P02.Distance O}
    {g : S15.ShellGeometry} {s : S15.Shell} {ξ α q a b : ℝ} (hξ : 0 < ξ) (hα1 : α ≤ 1) (hq : 0 < q)
    (h : Core μ E D g s ξ α q a b) {C : ℝ≥0} (hC : Upper μ (E 0) D C) :
    ∀ᵐ ω ∂μ, SmallCircuitsAt (E 0) ω := by
  obtain ⟨hμ, hband, hE, hreg, hτ, g', hg', κ, hκ, hcov⟩ := h
  obtain ⟨hr0, hrR⟩ := P372.band_pos hband
  obtain ⟨R, hRa, hRb⟩ := P372.exists_radii hr0 hrR
  have hO : ∀ w, Real.exp R.a < dist w s.center → dist w s.center < Real.exp R.b →
      w ∈ (O : Set ℂ) := fun w _ h => hband.2.2.2 (Metric.mem_closedBall.2 (by
    rw [hRb] at h
    exact h.le.trans (mul_le_mul_of_nonneg_right hband.1.2.2.2.1.le hband.2.1.le)))
  obtain ⟨M, hM⟩ := P372.exists_large (μ := μ)
    (A := fun n : ℕ => {ω | P372.RefBound s.center R (D ω) (n : ℝ)})
    (fun m n hmn ω h => P372.RefBound.mono h (Nat.cast_le.2 hmn))
    (hreg.mono fun ω hω => P372.exists_refBound hω hO) hq
  have ht : (0 : ℝ) < C * M + 1 := by positivity
  have hlab : ∀ i : ℤ, μ (UpperPrototype E g s (C * M + 1) i)ᶜ ≤ ENNReal.ofReal q := by
    intro i
    have hm : MeasurableSet (UpperPrototype E g s (C * M + 1) i) := by
      refine measurableSet_le ?_ measurable_const
      exact Measurable.liminf fun j => P372.measurable_normalizedWinding (hE i).2.1 g s j
    rw [prob_compl_eq_one_sub hm]
    refine le_trans (tsub_le_tsub_left (measure_mono_ae ?_) 1) hM
    have hi : Upper μ (E i) D C := ((P369.U9_offset_of Ω O W μ E D ξ hξ (hE 0).1 hτ i).1 C).2 hC
    filter_upwards [hi] with ω hω hA
    exact (liminf_le_limsup).trans <| limsup_le_of_le (by isBoundedDefault)
      (P372.winding_eventually (hE i).1 (hE i).2.2 hRa hRb (Nat.cast_nonneg M) hA hω (by linarith))
  have hH : ∀ N ∈ (univ : Set ℕ),
      HighLabels μ (UpperPrototype E g s (C * M + 1)) α q N (Finset.Icc (N : ℤ) (2 * N)) := by
    intro N _
    refine ⟨⟨fun i hi => Finset.mem_Icc.1 hi, ?_⟩, fun i _ => hlab i⟩
    have hcard : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
    rw [hcard]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hI : ∀ J, ∃ N ∈ (univ : Set ℕ), J ≤ N := fun J => ⟨J, mem_univ _, le_rfl⟩
  obtain ⟨X, hX, hXsup⟩ := P366.exhaustion O
  choose n hn hgood using fun m => P366.good_sequence hI
    ((hcov univ (fun N => Finset.Icc (N : ℤ) (2 * N)) hI (X m) (hX m)).1 _ ht hH)
  filter_upwards [ae_all_iff.2 hgood] with ω hω
  refine P366.U9_small_circuits_of Ω O W (E 0) ω (D ω) g' a (C * M + 1) ξ hg'.1 ht hξ fun K hK => ?_
  obtain ⟨m, hm⟩ := hXsup K hK
  obtain ⟨S, r, hr, hw, hU⟩ := P366.pick
    (G := fun N : ℕ => Finset.Icc (N : ℤ) (2 * N))
    (Q := fun S r => UpperCover (E 0) ω (D ω) g' (X m) S r a (C * M + 1) ξ)
    hκ hξ (fun l => (hn m l).2) (fun l => (hH _ (hn m l).1).1) (hω m)
  exact ⟨S, r, hr, hw, fun N => ⟨P366.covers_mono (hU N).1 hm, (hU N).2⟩⟩

end CriticalFK.P570
