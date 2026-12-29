import CriticalFK.P162Adapters
import GMCTilings.Skorokhod.Topology

/-! Stopping is continuous in vector J1 at paths continuous at the cut. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma dist_min_cut {E : Type*} [PseudoMetricSpace E] (x : ℝ≥0 → E)
    {h u : ℝ≥0} {δ ε : ℝ} (hδ : 0 < δ)
    (hc : ∀ s, dist s h < δ → dist (x s) (x h) < ε)
    (hu : dist u h < δ) (t : ℝ≥0) :
    dist (x (min t u)) (x (min t h)) ≤ 2 * ε := by
  have he : 0 < ε := by simpa using hc h (by simpa using hδ)
  by_cases ht : t ≤ min u h
  · rw [min_eq_left (ht.trans (min_le_left _ _)),
      min_eq_left (ht.trans (min_le_right _ _)), dist_self]
    positivity
  · have hm : min u h < t := lt_of_not_ge ht
    have ha : dist (min t u) h < δ := by
      rcases le_total u h with huh | hhu
      · rw [min_eq_left huh] at hm
        simpa [min_eq_right hm.le] using hu
      · have hs : h ≤ min t u := le_min (by simpa [min_eq_right hhu] using hm.le) hhu
        calc
          dist (min t u) h ≤ dist u h := by
            rw [NNReal.dist_eq, NNReal.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)),
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hhu))]
            exact sub_le_sub_right (by exact_mod_cast min_le_right t u) _
          _ < δ := hu
    have hb : dist (min t h) h < δ := by
      rcases le_total h u with hhu | huh
      · rw [min_eq_right hhu] at hm
        simpa [min_eq_right hm.le] using hδ
      · have hs : u ≤ min t h := le_min (by simpa [min_eq_left huh] using hm.le) huh
        calc
          dist (min t h) h ≤ dist u h := by
            rw [NNReal.dist_eq, NNReal.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (min_le_right _ _))),
              abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr huh))]
            exact neg_le_neg (sub_le_sub_right (by exact_mod_cast hs) _)
          _ < δ := hu
    calc
      dist (x (min t u)) (x (min t h)) ≤
          dist (x (min t u)) (x h) + dist (x h) (x (min t h)) := dist_triangle _ _ _
      _ ≤ 2 * ε := by rw [dist_comm (x h)]; linarith [hc _ ha, hc _ hb]

lemma tendsto_stopVector {ι : Type*} {F : Filter ι} {X : ι → VectorPath}
    {x : VectorPath} {h : ℝ≥0} (hX : Tendsto X F (𝓝 x))
    (hc : ContinuousAt (fun t => x t) h) :
    Tendsto (fun i => stopVector h (X i)) F (𝓝 (stopVector h x)) := by
  apply GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mpr
  intro ε hε T
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc (ε / 4) (by positivity)
  have he : 0 < min (ε / 4) (δ / 2) := lt_min (by positivity) (by positivity)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX
    _ he T] with i hi
  obtain ⟨l, hl, hx⟩ := hi
  refine ⟨l, fun t => (hl t).trans (by have := min_le_left (ε / 4) (δ / 2); linarith), ?_⟩
  intro t ht
  have hu : dist (l.symm h) h < δ := by
    rw [NNReal.dist_eq, abs_sub_comm]
    have hb := hl (l.symm h)
    rw [l.apply_symm_apply] at hb
    exact hb.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hv := dist_min_cut (fun s => x s) hδ (fun s hs => hcont hs) hu t
  have hm : min (l t) h = l (min t (l.symm h)) := by
    rcases le_total t (l.symm h) with ht | ht
    · have hh : l t ≤ h := by simpa using l.monotone ht
      rw [min_eq_left ht, min_eq_left hh]
    · have hh : h ≤ l t := by simpa using l.monotone ht
      rw [min_eq_right ht, min_eq_right hh, l.apply_symm_apply]
  rw [P162.stopVector_eval, P162.stopVector_eval, hm]
  calc
    dist (X i (l (min t (l.symm h)))) (x (min t h)) ≤
        dist (X i (l (min t (l.symm h)))) (x (min t (l.symm h))) +
        dist (x (min t (l.symm h))) (x (min t h)) := dist_triangle _ _ _
    _ ≤ ε := by
      have hh := hx (min t (l.symm h)) ((min_le_left _ _).trans ht)
      have := min_le_left (ε / 4) (δ / 2)
      linarith

lemma continuousAt_stopVector {x : VectorPath} {h : ℝ≥0}
    (hc : ContinuousAt (fun t => x t) h) : ContinuousAt (stopVector h) x :=
  tendsto_stopVector tendsto_id hc

#print axioms continuousAt_stopVector
end CriticalFK.P163
