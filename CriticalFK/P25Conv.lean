import CriticalFK.P25Mart

/-! P25, existence: the values at a fixed point converge along the generations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ}

theorem Ok.on_upd (h : T.Ok B) (z : ℂ) {ν : Nd} (ω : Om) (c : Curve) :
    T.ch ν (Function.update ω ν c) = T.ch ν ω ∧ (T.on z ν (Function.update ω ν c) ↔ T.on z ν ω) := by
  obtain ⟨h1, h2⟩ := agree (T := T) (ω := Function.update ω ν c) (ω' := ω) (ν := ν) fun κ hκ =>
    Function.update_of_ne (fun e => absurd hκ (by rw [e]; exact lt_irrefl _)) _ _
  refine ⟨h1, ?_⟩
  unfold on; rw [h1, h2]

/-- The children after resampling: the mean of the splitting at the preimage of the point. -/
theorem Ok.kid_upd (h : T.Ok B) {z : ℂ} {ν : Nd} {ω : Om} (hν : T.on z ν ω) :
    ∀ᵐ c ∂(T.S ν).law, (∃ i : Ix, T.on z (i :: ν) (Function.update ω ν c)) ∧
      ∑' i : Ix, T.va z (i :: ν) (Function.update ω ν c) = (T.S ν).M c (iv (T.ch ν ω) z) := by
  have hw := (iv_mem hν.2).1
  filter_upwards [(h ν).hit _ hw, (h ν).val] with c h1 h2
  simp only [Spl.reg, mem_iUnion] at h1
  obtain ⟨i, hi, hwi⟩ := h1
  obtain ⟨e1, e2⟩ := h.on_upd z (ν := ν) ω c
  have e3 : Function.update ω ν c ν = c := Function.update_self _ _ _
  have hon : T.on z (i :: ν) (Function.update ω ν c) :=
    h.on_cons.2 ⟨e2.2 hν, by rw [e3]; exact hi, by rw [e1, e3]; exact hwi⟩
  refine ⟨⟨i, hon⟩, ?_⟩
  rw [h.kid_eq hon]
  have e4 := h.iv_cons hon
  rw [e1, e3] at e4
  have e5 : T.va z (i :: ν) (Function.update ω ν c) = two ((T.S ν).lr i).1 ((T.S ν).lr i).2
      (iv (T.ch (i :: ν) (Function.update ω ν c)) z) := ite_eq_left hon
  rw [e5, ← h2 i hi _ (iv_mem hon.2).1, e4]

/-- Almost surely the point is in a cell of every generation. -/
theorem Ok.ae_on (h : T.Ok B) {z : ℂ} (hz : z ∈ H) : ∀ᵐ ω ∂T.P, ∀ n : ℕ, ∃ ν : Nd, ν.length = n ∧
    T.on z ν ω := by
  have key : ∀ᵐ ω ∂T.P, ∀ ν : Nd, T.on z ν ω → ∃ i : Ix, T.on z (i :: ν) ω := by
    refine ae_all_iff.2 fun ν => ?_
    have hm : MeasurableSet {ω | T.on z ν ω → ∃ i : Ix, T.on z (i :: ν) ω} := by
      have e : {ω | T.on z ν ω → ∃ i : Ix, T.on z (i :: ν) ω} =
          {ω | T.on z ν ω}ᶜ ∪ ⋃ i : Ix, {ω | T.on z (i :: ν) ω} := by
        ext ω; simp [imp_iff_not_or]
      rw [e]
      exact (h.mon z ν).compl.union (MeasurableSet.iUnion fun i => h.mon z (i :: ν))
    refine h.ae_resample ν hm fun ω => ?_
    by_cases hν : T.on z ν ω
    · filter_upwards [h.kid_upd hν] with c hc _ using hc.1
    · exact ae_of_all _ fun c hh => absurd ((h.on_upd z ω c).2.1 hh) hν
  filter_upwards [key] with ω hω n
  induction n with
  | zero => exact ⟨[], rfl, mem_univ _, by show z ∈ V id; rw [V_id]; exact hz⟩
  | succ n ih =>
    obtain ⟨ν, hl, hν⟩ := ih
    obtain ⟨i, hi⟩ := hω ν hν
    exact ⟨i :: ν, by simp [hl], hi⟩

/-- The change at a node has mean zero on every event of the former generations. -/
theorem Ok.dv_mean (h : T.Ok B) (z : ℂ) (ν : Nd) {s : Set Om} (hs : MeasurableSet s)
    (hsν : ∀ ω c, Function.update ω ν c ∈ s ↔ ω ∈ s) : ∫ ω in s, T.dv z ν ω ∂T.P = 0 := by
  have hP := h.prob
  have hi : Integrable (T.dv z ν) T.P := Integrable.of_bound (h.mdv z ν).aestronglyMeasurable (2 * B)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.dv_le z ν ω)
  have hi2 : Integrable (fun ω => ((s.indicator (T.dv z ν) ω : ℝ) : ℂ)) T.P := (hi.indicator hs).ofReal
  have h1 := h.resample ν hi2 fun ω => by
    have e : ∀ c, s.indicator (T.dv z ν) (Function.update ω ν c) =
        if ω ∈ s then T.dv z ν (Function.update ω ν c) else 0 := fun c => by
      by_cases hω : ω ∈ s
      · rw [ite_eq_left hω, indicator_of_mem ((hsν ω c).2 hω)]
      · rw [ite_eq_right hω, indicator_of_notMem fun hh => hω ((hsν ω c).1 hh)]
    simp only [e]
    by_cases hω : ω ∈ s
    · simp only [hω, ite_true]
      have h2 : ∫ c, T.dv z ν (Function.update ω ν c) ∂(T.S ν).law = 0 := by
        by_cases hν : T.on z ν ω
        · have hm := mean_pt (h ν) (iv_mem hν.2).1
          have := (h ν).prob
          have e2 : (fun c => T.dv z ν (Function.update ω ν c)) =ᵐ[(T.S ν).law]
              fun c => (T.S ν).M c (iv (T.ch ν ω) z) -
                two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν ω) z) := by
            filter_upwards [h.kid_upd hν] with c hc
            obtain ⟨e1, e3⟩ := h.on_upd z (ν := ν) ω c
            unfold dv
            rw [hc.2, show T.va z ν (Function.update ω ν c) = _ from ite_eq_left (e3.2 hν), e1]
          rw [integral_congr_ae e2, integral_sub hm.1 (integrable_const _), hm.2, integral_const,
            probReal_univ, one_smul, sub_self]
        · refine integral_eq_zero_of_ae (ae_of_all _ fun c => ?_)
          exact h.dv_zero fun hh => hν ((h.on_upd z ω c).2.1 hh)
      have h3 : ∫ c, ((T.dv z ν (Function.update ω ν c) : ℝ) : ℂ) ∂(T.S ν).law =
          ((∫ c, T.dv z ν (Function.update ω ν c) ∂(T.S ν).law : ℝ) : ℂ) := integral_ofReal
      rw [h3, h2]; simp
    · simp only [hω, ite_false]; simp
  have h4 : ∫ ω, ((s.indicator (T.dv z ν) ω : ℝ) : ℂ) ∂T.P =
      ((∫ ω, s.indicator (T.dv z ν) ω ∂T.P : ℝ) : ℂ) := integral_ofReal
  rw [h4, integral_indicator hs] at h1
  exact_mod_cast h1

end Tr
end CriticalFK.P25
