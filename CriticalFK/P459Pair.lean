import CriticalFK.P459Side
import CriticalFK.P459Same
import CriticalFK.P459Inverse

/-! # P459, part 7: `Q12_pair` from the regularity of `cornerMix` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

theorem family_pos {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {n1 : ℝ → ℝ → ℝ≥0∞} {Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))}
    {J : Measure Ω} {a : ι → Ω → ℝ} {T : Ω → ℝ} {N : ι → Ω → Nest} (h : Family n1 Q B J a T N) : ∀ᵐ ω ∂J, 0 < T ω := by
  obtain ⟨c, -, -, hr⟩ := h.root
  have hS : MeasurableSet {x : (ι → ℝ) × ℝ | ¬ 0 < x.2} := (measurableSet_lt measurable_const measurable_snd).compl
  have hG : Measurable ({x : (ι → ℝ) × ℝ | ¬ 0 < x.2}.indicator (1 : (ι → ℝ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hS
  have h1 := hr _ (fun _ _ => 1) hG fun _ => measurable_const
  have h2 : ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ), ∫⁻ t in Ioi 0,
      ({x : (ι → ℝ) × ℝ | ¬ 0 < x.2}.indicator (1 : (ι → ℝ) × ℝ → ℝ≥0∞)) (x, t) * ∏ i, (n1 (x i) t * ∫⁻ _, 1 ∂Q (x i, t)) = 0 := by
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans lintegral_zero
    rw [indicator_of_notMem (by simpa using ht), zero_mul]
  rw [h2, mul_zero] at h1
  have hm : AEMeasurable (fun ω => ((fun i => a i ω, T ω) : (ι → ℝ) × ℝ)) J := h.meas.fst
  simp only [Finset.prod_const_one, mul_one] at h1
  have h3 := (lintegral_eq_zero_iff' (hG.comp_aemeasurable hm)).1 h1
  filter_upwards [h3] with ω hω
  by_contra hc
  have : ((fun i => a i ω, T ω) : (ι → ℝ) × ℝ) ∈ {x : (ι → ℝ) × ℝ | ¬ 0 < x.2} := hc
  have h4 : ({x : (ι → ℝ) × ℝ | ¬ 0 < x.2}.indicator (1 : (ι → ℝ) × ℝ → ℝ≥0∞)) (fun i => a i ω, T ω) = 0 := hω
  rw [indicator_of_mem this] at h4
  exact one_ne_zero h4

lemma path_eq {v w : S07.CornerPath} (h1 : v.1 = w.1) (h2 : v.1 ≠ ⊤)
    (hv : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) (hw : ∀ t : ℝ≥0, w.1 ≤ (t : ℝ≥0∞) → w.2.val t = 0)
    (h : ∀ s, EqOn (trunkPath v s) (trunkPath w s) (Ico 0 (Real.pi / 2 * v.1.toReal))) : v = w := by
  refine Prod.ext h1 (Subtype.ext (funext fun t => ?_))
  rcases le_or_gt v.1 (t : ℝ≥0∞) with ht | ht
  · rw [hv t ht, hw t (h1 ▸ ht)]
  · have hlt : (t : ℝ) < v.1.toReal := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top h2).2 ht
    have hm : Real.pi / 2 * (t : ℝ) ∈ Ico 0 (Real.pi / 2 * v.1.toReal) :=
      ⟨by positivity, mul_lt_mul_of_pos_left hlt (by positivity)⟩
    have e : (2 / Real.pi * (Real.pi / 2 * (t : ℝ))).toNNReal = t := by
      rw [show 2 / Real.pi * (Real.pi / 2 * (t : ℝ)) = t by field_simp]; exact Real.toNNReal_coe
    have hs : ∀ s, S07.sidePath v s t = S07.sidePath w s t := fun s => by
      have := h s hm
      simpa only [trunkPath, e] using this
    exact Prod.ext (hs .left) (hs .right)

theorem pair_core (hz : ∀ᵐ q ∂cornerMix, ∀ t : ℝ≥0, q.2.1 ≤ (t : ℝ≥0∞) → q.2.2.val t = 0)
    (h1 : Q11_corner) (h2 : Q12_canonical) (h3 : Q12_unique) (h4 : Q12_read) : Q12_pair := by
  intro Ω _ n1 n3 c Q B J a T N hm hQ hB hF
  obtain ⟨m1, m3, d, Q', B', Nc, hm', hQ', hB', hF', hgood⟩ := h1
  obtain ⟨N', hN', hcan⟩ := h2 S07.Side Ω _ _ n1 n3 c Q B J a T N hm hQ hB hF
  obtain ⟨k, hk0, hkt, hlaw⟩ := h3 S07.Side ((S07.Side → ℝ) × S07.CornerPath) Ω _ _ _ m1 m3 n1 n3 d c Q' B' Q B cornerMix J _ _ Nc a T N'
    ⟨.left⟩ hm' hm hQ' hB' hQ hB hF' hN' (hgood.mono fun q hq s => (hq s).1) (hcan.mono fun ω h i => (h i).2.1)
  let E : Set ((S07.Side → ℝ) × S07.CornerPath) := {q | 0 < Real.pi / 2 * q.2.1.toReal ∧ (∀ t : ℝ≥0, q.2.1 ≤ (t : ℝ≥0∞) → q.2.2.val t = 0) ∧
    (∀ s, Nc s q [] = some (0, (q.1 s, Real.pi / 2 * q.2.1.toReal))) ∧
    ∀ s, Fills (Nc s q) ∧ Shrinks (Nc s q) ∧ Traces (Nc s q) (trunkPath q.2 s)}
  have hE : ∀ᵐ q ∂cornerMix, q ∈ E := by
    filter_upwards [family_pos hF', hz, hF'.top, hgood] with q q1 q2 q3 q4
    exact ⟨q1, q2, q3, fun s => (q4 s).2⟩
  have life : ∀ q ∈ E, q.2.1 ≠ ⊤ := fun q hq h => by
    have := hq.1; rw [h] at this; simp at this
  have hi : InjOn (fun q : (S07.Side → ℝ) × S07.CornerPath =>
      (((fun s => q.1 s, Real.pi / 2 * q.2.1.toReal), fun s => Nc s q) : ((S07.Side → ℝ) × ℝ) × (S07.Side → Nest))) E := by
    intro q hq r hr hqr
    have e1 : q.1 = r.1 := congrArg (fun x => x.1.1) hqr
    have e2 : Real.pi / 2 * q.2.1.toReal = Real.pi / 2 * r.2.1.toReal := congrArg (fun x => x.1.2) hqr
    have e3 : ∀ s, Nc s q = Nc s r := fun s => congrFun (congrArg (fun x => x.2) hqr) s
    have e4 : q.2.1 = r.2.1 :=
      (ENNReal.toReal_eq_toReal_iff' (life q hq) (life r hr)).1 (mul_left_cancel₀ (by positivity) e2)
    refine Prod.ext e1 (path_eq e4 (life q hq) hq.2.1 hr.2.1 fun s => ?_)
    obtain ⟨f1, f2, f3⟩ := hq.2.2.2 s
    refine h4.1 (Nc s q) _ _ _ _ (hq.2.2.1 s) f1 f2 (trunkPath_rightCont _ _) (trunkPath_rightCont _ _) f3 ?_
    rw [e3 s]; exact (hr.2.2.2 s).2.2
  have : Nonempty ((S07.Side → ℝ) × S07.CornerPath) := ⟨fun _ => 0, 0, ⟨fun _ => 0, IsCadlag.const⟩⟩
  have : MeasurableSpace.CountablySeparated (((S07.Side → ℝ) × ℝ) × (S07.Side → Nest)) := nests_separated
  obtain ⟨U, hU, hUlaw, hUE⟩ := exists_transfer hF'.meas hN'.meas hlaw hE hi
  have hae : (fun ω => ((fun s => a s ω), (U ω).2)) =ᵐ[J] U := by
    filter_upwards [hUE] with ω hω
    exact Prod.ext (congrArg (fun x => x.1.1) hω.2).symm rfl
  refine ⟨fun ω => (U ω).2, hU.congr hae.symm, ⟨k, hk0, hkt, ?_⟩, ?_⟩
  · rw [Measure.map_congr hae, hUlaw]
  · filter_upwards [hUE, hcan, hF.dead] with ω hω hc hdead
    obtain ⟨hω, hR⟩ := hω
    have e2 : Real.pi / 2 * (U ω).2.1.toReal = T ω := congrArg (fun x => x.1.2) hR
    have e3 : ∀ s, Nc s (U ω) = N' s ω := fun s => congrFun (congrArg (fun x => x.2) hR) s
    refine ⟨e2 ▸ hω.1, ?_, fun s => ?_⟩
    · rw [← e2, show 2 / Real.pi * (Real.pi / 2 * (U ω).2.1.toReal) = (U ω).2.1.toReal by field_simp,
        ENNReal.ofReal_toReal (life _ hω)]
    · obtain ⟨f1, f2, f3⟩ := hω.2.2.2 s
      rw [e3 s] at f1 f2 f3
      have hs := same_symm (fun σ k => hdead s σ k) f1.closed (hc s).1
      obtain ⟨g1, g2, g3⟩ := h4.2 (N' s ω) (N s ω) (trunkPath (U ω).2 s) f1 hs
      exact ⟨g1, g3.1 f2, g2.1 f3⟩

end CriticalFK.P459
