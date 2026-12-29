import CriticalFK.P1869Defs
import CriticalFK.P1860Visit
import CriticalFK.P1853Ends
import CriticalFK.P560Runs

/-! P1888, the exploration: the target with the label t lies at the point with the label t of the rim, and `rootSpread` is the image of the uniform
law under this parametrization. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1888
open I01 K13 P1869
open P560 (labelAt)
open S04 (boundaryLabel boundaryCircle CircleLength lengthProbability lengthTurn)

theorem rim_path {v : Input} {D : Data} (h : Realizes v D) (hF : ∀ n, Met D.1 n → P1860.NiceFan D.1 n) :
    ∃ φ : ℝ → Sph, Continuous φ ∧ (∀ n, φ (labelAt v.1 [] n) = targetPoint D n) ∧
      ∀ f : Sph → ℝ, Continuous f → ∫ y, f y ∂rootSpread D = ∫ t in (0 : ℝ)..1, f (φ t) := by
  obtain ⟨V, hV, hs⟩ := h.tour
  obtain ⟨⟨p, hp, sh⟩, -⟩ := hs []
  have hb := hV.blue
  have F := hF _ (hV.roots true).1
  set n₀ := rootCaller D.1 true with hn₀
  obtain ⟨s, hs0, H⟩ := id F.disk
  set ν := rim D.1 n₀ with hν
  set a := (V []).touch with ha
  have ca : a ∈ boundaryCircle := hb.circle
  have hc := P91.label_cont hs0 H ca
  have hq : Continuous (quantum D.1 n₀).embed := (quantum D.1 n₀).continuous_embed
  refine ⟨fun t => (quantum D.1 n₀).embed (boundaryLabel ν a t), hq.comp hc, fun n => ?_, fun f hf => ?_⟩
  · have h1 := P1860.fresh_label (V := V []) (by rw [hb.caller]; exact F) hb.fresh hb.start hb.circle n
    rw [hb.caller] at h1
    have h2 : labelAt v.1 [] n = lengthTurn ν a (target D.1 n₀ n) := by
      unfold nodeAt at hp
      cases h3 : v.1 [] with
      | inl u => rw [h3] at hp; cases hp
      | inr p' =>
        rw [h3] at hp
        cases hp
        unfold labelAt
        rw [h3, Sum.elim_inr, sh.labels n, Sum.elim_inr]
        exact h1
    dsimp only
    rw [h2, P468.label_coord hs0 H ca (F.ends.2.2 n).1]
    rfl
  · have e : S11.seedLaw 0 ν = lengthProbability ν := by
      unfold S11.seedLaw S11.lengthSampling lengthProbability
      rw [ite_eq_left]
      rw [H.2.1]
      exact ⟨ENNReal.ofReal_pos.2 hs0, ENNReal.ofReal_lt_top⟩
    unfold rootSpread
    rw [← hn₀, ← hν, e, ← P91.map_label hs0 H ca, Measure.map_map hq.measurable hc.measurable,
      integral_map (hq.comp hc).measurable.aemeasurable hf.aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rfl

end CriticalFK.P1888
#print axioms CriticalFK.P1888.rim_path
