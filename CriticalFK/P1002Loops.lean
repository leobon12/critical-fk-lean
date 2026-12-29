import CriticalFK.P1002Fibers
import CriticalFK.P609Nst

/-! The conditional loop law has one exceptional field set for all marks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1002
open S49 ST3

/-- The chart action is Borel, including at fields where the raw pullback
has no geometric meaning. The equality below is only asserted almost surely. -/
def LoopFibers (R : Reader) : Prop :=
  ∀ᵐ h ∂S41.D2, ∀ (w : ℂ) (hw : w ∈ H),
    (S41.heights 0 0).law.map
      (fun ψ => mapCollection (P612.diskChart w hw) (R.disk (h, ψ))) = nest

theorem sigma_D2 : SigmaFinite S41.D2 := by
  apply SigmaFinite.of_map S41.D2 P467.measurable_sl.aemeasurable
  rw [P467.map_sl (Or.inl rfl)]
  exact P467.sigma_rho (Or.inl rfl)

theorem root_geometry {R : Reader} (hR : Reads R) :
    ∀ᵐ x ∂S44.duoLaw, (R.disk x).IsSimpleDisjoint ∧
      ∀ i : Occurrence (R.disk x), (occurrenceLoop i).trace ⊆ half := by
  filter_upwards [hR.split, hR.inside] with x hs hi
  refine ⟨?_, hi⟩
  simpa [Reader.node] using (hs .left [] ⟨0, x, id⟩ rfl).1

theorem fixed_loop_fibers {R : Reader} (hR : Reads R) {w : ℂ} (hw : w ∈ H) :
    ∀ᵐ h ∂S41.D2, (S41.heights 0 0).law.map
      (fun ψ => mapCollection (P612.diskChart w hw) (R.disk (h, ψ))) = nest := by
  let _ := sigma_D2
  let _ : StandardBorelSpace LoopCollection := P39.collection_standardBorel
  have mm : Measurable (fun x : S44.Duo =>
      mapCollection (P612.diskChart w hw) (R.disk x)) :=
    (mapCollection_continuous _).measurable.comp hR.meas.1
  apply probability_fibers S41.D2 (S41.heights 0 0).law nest _ mm
  intro F G mF mG
  have e := hR.law w hw F G mF mG
  have hlaw : S44.duoLaw = S41.D2.prod (S41.heights 0 0).law := by
    rw [P467.const_law]
    rfl
  rw [hlaw] at e
  calc
    _ = ∫⁻ x, F x.1 * G (pull w (R.disk x))
        ∂S41.D2.prod (S41.heights 0 0).law := by
      apply lintegral_congr_ae
      have hg := root_geometry hR
      rw [hlaw] at hg
      filter_upwards [hg] with x hx
      rw [P609.pull_eq hw hx.1 hx.2]
    _ = _ := by
      rw [e]
      congr 1
      rw [lintegral_prod (fun x : S44.Duo => F x.1)
        (mF.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]

theorem undo_chart (f : Sph ≃ₜ Sph) (Γ : LoopCollection) :
    mapCollection f.symm (mapCollection f Γ) = Γ := by
  rw [← P38.mapCollection_trans, Homeomorph.self_trans_symm, P38.mapCollection_refl]

theorem loop_fibers {R : Reader} (hR : Reads R) : LoopFibers R := by
  by_cases h0 : S41.D2 = 0
  · simp [LoopFibers, h0]
  let _ : NeZero S41.D2 := ⟨h0⟩
  let f := P612.diskChart (2 * Complex.I) P609.two_I
  let ν := nest.map (mapCollection f.symm)
  let K := fun h => (S41.heights 0 0).law.map (fun ψ => R.disk (h, ψ))
  have mK (h : HField) : Measurable (fun ψ => R.disk (h, ψ)) :=
    hR.meas.1.comp measurable_prodMk_left
  have hbase : ∀ᵐ h ∂S41.D2, K h = ν := by
    filter_upwards [fixed_loop_fibers hR P609.two_I] with h hh
    have e := congrArg (Measure.map (mapCollection f.symm)) hh
    rw [Measure.map_map
      (f := fun ψ => mapCollection (P612.diskChart (2 * Complex.I) P609.two_I)
        (R.disk (h, ψ))) (mapCollection_continuous f.symm).measurable
      ((mapCollection_continuous f).measurable.comp (mK h))] at e
    simpa only [Function.comp_def, f, undo_chart, K, ν] using e
  have hchart (w : ℂ) (hw : w ∈ H) :
      ν.map (mapCollection (P612.diskChart w hw)) = nest := by
    obtain ⟨h, hh, hw'⟩ := (hbase.and (fixed_loop_fibers hR hw)).exists
    rw [← hh]
    dsimp only [K]
    rw [Measure.map_map (mapCollection_continuous _).measurable (mK h)]
    exact hw'
  filter_upwards [hbase] with h hh w hw
  rw [← hchart w hw, ← hh]
  dsimp only [K]
  rw [Measure.map_map (mapCollection_continuous _).measurable (mK h)]
  rfl

end CriticalFK.P1002
#print axioms CriticalFK.P1002.loop_fibers
