import CriticalFK.P1922Near
import CriticalFK.P1922Mass
import CriticalFK.P1298Ratio
import CriticalFK.H22Plan

/-! P1922: nuisance data have mass one, and their rings are balanced with probability near 1 (`H22.Gap4`). Every key
and every scale is allowed (`ok` is always true, U is everything): only the neighbourhood of the scale is used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1922
open I01 P1299 P1402 P1751

/-- The word of a nuisance sweep is read from the key. -/
theorem word_key {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {i : ℕ}
    (hi : ¬ c.sweepRetained i) (h : i < c.key.schema.sweeps) :
    keyWord c (rawChartKey c x P m) i = (actualSweep x P c.key.requests m i).map Prod.fst := by
  rw [P1298.keyWord_free c _ _ hi, dite_eq_left h]
  simp only [rawChartKey, ite_eq_right hi]

/-- **Nuisance data have mass one and balanced rings.** -/
theorem Gap4_of : CriticalFK.H22.Gap4 := by
  intro c _ _ P hP hlim
  refine ⟨fun _ _ => True, univ, by simp [Usual], ⟨isOpen_univ, fun _ _ => by simp⟩, ?_⟩
  intro s _ K _ δ hδ
  obtain ⟨R, M, hR, hM, V, hV, hsV, hb⟩ := scales_near c.key.schema.sweeps s
  obtain ⟨B, hB, hmass⟩ := unfair_mass
  have t1 := ((error_tendsto B M 1 hM).comp hlim).eventually (ge_mem_nhds one_pos)
  have t2 := ((error_tendsto B M (Real.pi ^ 2 / 2 * R) hM).comp hlim).eventually (ge_mem_nhds one_pos)
  have t3 := ((error_tendsto B M (c.key.schema.sweeps * (Real.pi ^ 2 / 2 * R)) hM).comp hlim).eventually (ge_mem_nhds hδ)
  refine ⟨V, hV, hsV, ?_⟩
  filter_upwards [t1, t2, t3, hlim.eventually_ge_atTop (Real.exp 1)] with j g1 g2 g3 g4
  intro k _ hkV _ m x hx hk
  subst hk
  have hp := hP j
  simp only [Function.comp] at g1 g2 g3
  generalize P j = p at *
  have hp0 : 0 < p := by linarith
  have h0 : 0 ≤ moveError B M p := by unfold moveError; positivity
  have h1 : moveError B M p ≤ 1 := by nlinarith
  refine ⟨(np_total hx.1.1).le, ?_⟩
  rw [even_total hx.1.1]
  set η := Real.pi ^ 2 / 2 * R * (p * moveError B M p) with hη
  have hη0 : 0 ≤ η := by positivity
  have hfac : ∀ i : Fin c.key.schema.sweeps, ENNReal.ofReal (1 - η) ≤
      ∑' l, if ∀ d ∈ l, Fair (p ^ (3/4 : ℝ)) d then fa c p m x i l else 0 := by
    intro i
    by_cases hi : c.sweepRetained i.val
    · refine le_trans ?_ (ENNReal.le_tsum [])
      simp only [fa, hi, ite_true, List.not_mem_nil, false_implies, implies_true]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    · have hs := hb _ hkV i.val i.2
      simp only [keyPair, keyScales, i.2, ite_true, word_key hi i.2] at hs
      obtain ⟨n1, n2⟩ := moves_small hp hR hs.1 hs.2
      refine (word_good hB hmass hR hM g4 h1 n1 n2).trans (le_of_eq (tsum_congr fun l => ?_))
      simp only [fa, ite_eq_right hi]
  calc ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (1 - c.key.schema.sweeps * η) :=
        ENNReal.ofReal_le_ofReal (by rw [hη, ← mul_assoc]; linarith)
    _ ≤ ENNReal.ofReal (1 - η) ^ c.key.schema.sweeps := prod_lower g2 _
    _ = ∏ _i : Fin c.key.schema.sweeps, ENNReal.ofReal (1 - η) := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ => hfac i

#print axioms Gap4_of
end CriticalFK.P1922
