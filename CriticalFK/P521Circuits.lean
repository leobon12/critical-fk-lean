import CriticalFK.P365
import CriticalFK.P369
import CriticalFK.P372
import CriticalFK.P546Mesh

/-! P521: a finite upper factor makes the prototype windings tight at all labels, so that the shell
covers give small circuits around every point. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P521
open S17

theorem circuits_of_upper {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    {μ : Measure Ω} {E : ℤ → PassageData Ω O W} {D : Ω → P02.Distance O}
    {g : S15.ShellGeometry} {s : S15.Shell} {ξ α q a b : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (h : ExtractionInput μ E D g s ξ α q a b) {C : ℝ≥0} (hC : Upper μ (E 0) D C) :
    ∀ᵐ ω ∂μ, SmallCircuitsAt (E 0) ω := by
  obtain ⟨hμ, hDm, hband, hE, hreg, hτ, g', hg', hcov⟩ := h
  obtain ⟨hr0, hrR⟩ := P372.band_pos hband
  obtain ⟨R, hRa, hRb⟩ := P372.exists_radii hr0 hrR
  have hO : ∀ w, Real.exp R.a < dist w s.center → dist w s.center < Real.exp R.b →
      w ∈ (O : Set ℂ) := fun w _ h => hband.2.2.2 (Metric.mem_closedBall.2 (by
    rw [hRb] at h
    exact h.le.trans (mul_le_mul_of_nonneg_right hband.1.2.2.2.1.le hband.2.1.le)))
  obtain ⟨M, hM⟩ := P372.exists_large (μ := μ)
    (A := fun n : ℕ => {ω | P372.RefBound s.center R (D ω) (n : ℝ)})
    (fun m n hmn ω h => P372.RefBound.mono h (Nat.cast_le.2 hmn))
    (hreg.mono fun ω hω => P372.exists_refBound hω.1 hO) hq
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
  refine (P546.upper_local (P366.L9_2_upper_of P365.U9_upper_chain_of) hμ hDm
    (hE 0).2.2 (hE 0).1 hg'.1 hξ hα hα1 hq hq1 ha hb
    (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) hcov univ (fun N => Finset.Icc (N : ℤ) (2 * N))
    (C * M + 1) (fun J => ⟨J, mem_univ _, le_rfl⟩) ht ?_).2
  intro N _
  refine ⟨⟨fun i hi => Finset.mem_Icc.1 hi, ?_⟩, fun i _ => hlab i⟩
  have hcard : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
  rw [hcard]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

end CriticalFK.P521
