import CriticalFK.P1895Sphere
import CriticalFK.P1895Match
import CriticalFK.P1758Moved
import CriticalFK.P1240Final

/-! P1895: the limit law with the selected walls from the named earlier steps; almost every auxiliary field is `Fine`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P801 P1761 P1758
open IGBlueprint.Lib.N2_3 (oSet)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

theorem limitWitness (H : WallInputs) (M : MapInputs) : P1182.LimitWitness := by
  intro p
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  have hx := P1020.Gap5_of hF hj P802.Extremal_of hb
  have hd := P1022.Gap7_of hF hj hb P803.Coalesce_of
  have hM := WholePlaneMobius_of hF H.two M.chart M.fresh M.transport M.map M.trunk M.loops M.dense
  obtain ⟨ν, -, -, hQ⟩ := P1023.Gap8_of hF hd
  obtain ⟨Q, hg, hl, -⟩ := hQ p
  have h9 := P1024.Gap9_of H.two M.chart M.fresh M.transport M.map M.trunk M.loops M.dense
  exact ⟨Q, preliminary43_of_palm hg (h9 hF hM H.disk H.thin hj hb hx P1021.Gap6_of hd p Q hg hl), hl⟩

/-- **Almost every auxiliary field is fine, along fixed scales.** -/
theorem fine_ae (H : WallInputs) (M : MapInputs) : ∃ ε : Finset ℕ → Option CodeIx → ℕ → ℝ, Scales ε ∧ ∀ᵐ J ∂auxiliaryLaw, Fine ε J := by
  have hF := H.signs
  have hj := P1012.Gap1_of hF
  have hb := P1019.Gap3_of H.two hF hj P802.Extremal_of
  have hs := (P1022.Gap7_of hF hj hb P803.Coalesce_of).1
  have hD : P203.DiskSignFactorization := P1240.P203_Gap1_of hF H.two
  obtain ⟨Q, hQ, hl, hw⟩ := P1182.selectedLimit_of H.six.1 H.six.2.1 (gibbs H) (coalescence H) P1021.Gap6_of (limitWitness H M) false
  have : IsProbabilityMeasure Q := hQ.1
  have hpole : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace := (P1182.ae_poleNested hF hQ (gibbs H false Q hQ)).mono fun x hx => hx.1
  have hg : P203.SphereGeometry false Q := ⟨hQ.1, hQ.2.1, hQ.2.2.1.mono fun _ h => h.1, hpole, hQ.2.2.2.2.1⟩
  have hv : ∀ᵐ J ∂auxiliaryLaw, ValidSystem false (walls false J) := (H.six.2.1 false).1.2.2
  have key : ∀ s i, (oSet s).Nonempty → ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ J ∂auxiliaryLaw, Tendsto (fun j => cis (J.rep (up s i) - cut (up s i) (ε j) (walls false J))) atTop (𝓝 1) := fun s i hs' => by
    obtain ⟨k, hk⟩ := up_mass hs' i
    exact field_limit hF hD hs hg hl hw hv (up s i) hk
  choose! ε h1 h2 h3 using key
  refine ⟨ε, fun s i h => ⟨h1 s i h, h2 s i h⟩, ?_⟩
  have h4 : ∀ᵐ J ∂auxiliaryLaw, ∀ s i, (oSet s).Nonempty → Tendsto (fun j => cis (J.rep (up s i) - cut (up s i) (ε s i j) (walls false J))) atTop (𝓝 1) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun i => ?_
    by_cases h : (oSet s).Nonempty
    · exact (h3 s i h).mono fun J hJ _ => hJ
    · exact ae_of_all _ fun J hJ => absurd hJ h
  have hp : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → pole ∉ W.loop.trace := by
    have := P206.auxiliary_standardBorel
    have := P206.wall_standardBorel
    have : Nonempty WallSample := ⟨(Quot.mk _ 0, fun _ => none)⟩
    rw [← hQ.2.1]
    refine Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst ?_
    filter_upwards [hpole, hw] with x a b W hW
    obtain ⟨V, hV, e⟩ := b.2 W hW
    rw [← e.1]; exact a V hV
  filter_upwards [hv, hp, h4] with J a b c using ⟨a, b, c⟩

end CriticalFK.P1895
