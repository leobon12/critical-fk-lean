import CriticalFK.P45ProbMarkov
import CriticalFK.P45LateAlgebra

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

/-- A deterministic midpoint split separates weighted early losses from late low visits. -/
theorem lateVisits_of_weighted (h1 : S31.B2_KilledDensity) (h2 : S31.B2_LateVisits) :
    S31.B4_LateVisits := by
  obtain ⟨C,hC,hCbound⟩ := h2
  refine ⟨2*C+16, by positivity, ?_⟩
  intro a ha v hv T hT R hR
  let u := (T+a)/2
  let m := (T-a)/2
  have ht : 2*a+2 ≤ T := hv.trans hT
  have hau : a < u := by dsimp [u]; linarith
  have huT : u < T := by dsimp [u]; linarith
  have he1 : T-u = m := by dsimp [u,m]; ring
  have he2 : u-a = m := by dsimp [u,m]; ring
  have hm : 0 < m := (midpoint_sqrt ha ht).1
  have hvp0 : 0 < v := by linarith
  have htp : 0 < T := by linarith
  let A := brownBad 0 a v u R ∩ brownAlive 0 a T R
  let B := brownAlive 0 a u R ∩
    {w | incr (u-a).toNNReal w ∈ constantLow u T (barrier T) (brownRho 0 a R w u)}
  have hsub : brownBad 0 a v T R ⊆ A ∪ B := by
    rintro w ⟨hal,s,hs,hl⟩
    rcases le_total s u with hsu | hus
    · exact Or.inl ⟨⟨P41.alive_mono huT.le hal,s,⟨hs.1,hsu⟩,hl⟩,hal⟩
    · apply Or.inr
      refine ⟨P41.alive_mono huT.le hal, (alive_split hau.le huT.le w).mp hal |>.2,
        s, ⟨hus,hs.2⟩, ?_⟩
      rw [rho_restart w hau.le hus]
      exact hl.trans_le (P41.barrier_mono (by linarith [hs.1]) hs.2)
  have hA : Real.sqrt T * (brownLaw A).toReal ≤ 2*C*(1+R)*v^(-1/8 : ℝ) := by
    by_cases hvu : v ≤ u
    · have hb := survival_prefix_bound h1 hau.le huT (P41.measurableSet_bad _ _ _ _ _)
        (bad_stop le_rfl) (show brownBad 0 a v u R ⊆ brownAlive 0 a u R from inter_subset_left)
      have hw := hCbound a ha v hv u hvu 0 (by norm_num) R hR
      have hb' : (brownLaw A).toReal ≤ C*(1+R)*v^(-1/8 : ℝ)/Real.sqrt m :=
        hb.trans (by rw [he1]; exact div_le_div_of_nonneg_right hw (Real.sqrt_nonneg m))
      have hf := midpoint_inverse ha ht
      calc
        _ ≤ Real.sqrt T * (C*(1+R)*v^(-1/8 : ℝ)/Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg T)
        _ = (Real.sqrt T / Real.sqrt m) * (C*(1+R)*v^(-1/8 : ℝ)) := by ring
        _ ≤ 2 * (C*(1+R)*v^(-1/8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := by ring
    · have he : A = ∅ := by
        ext w
        simp only [A, brownBad, mem_inter_iff, mem_setOf_eq, notMem_empty, iff_false]
        rintro ⟨⟨_,s,hs,_⟩,_⟩
        exact hvu (hs.1.trans hs.2)
      rw [he, measure_empty, ENNReal.toReal_zero, mul_zero]
      positivity
  have hB : Real.sqrt T * (brownLaw B).toReal ≤ 16*R*T^(-1/8 : ℝ) := by
    have hb := late_constant_bound h1 hau huT hR (by unfold barrier; positivity : 0 < barrier T)
    change (brownLaw B).toReal ≤ _ at hb
    conv_rhs at hb => rw [he1,he2]
    convert (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg T)).trans
      (midpoint_late_decay ha ht hR) using 1 <;> norm_num <;> rfl
  have hprob : (brownLaw (brownBad 0 a v T R)).toReal ≤
      (brownLaw A).toReal + (brownLaw B).toReal :=
    (prob_mono hsub).trans (measureReal_union_le _ _)
  have hvp : 0 ≤ v^(-1/8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have htp' : 0 ≤ T^(-1/8 : ℝ) := Real.rpow_nonneg htp.le _
  have hh := mul_le_mul_of_nonneg_left hprob (Real.sqrt_nonneg T)
  rw [mul_add] at hh
  nlinarith [mul_nonneg (show 0 ≤ C*(1+R) by positivity) htp',
    mul_nonneg (show 0 ≤ 1+R by positivity) hvp]

end CriticalFK.P45
