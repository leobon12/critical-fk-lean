import CriticalFK.P25OnPt

/-! P25, existence: the values at a fixed point along the generations are a bounded martingale. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ}

theorem agree {ω ω' : Om} : ∀ {ν : Nd}, (∀ κ : Nd, κ.length < ν.length → ω κ = ω' κ) →
    T.ch ν ω = T.ch ν ω' ∧ (ω ∈ T.ex ν ↔ ω' ∈ T.ex ν)
  | [], _ => ⟨rfl, Iff.rfl⟩
  | i :: ν, h => by
    obtain ⟨h1, h2⟩ := agree (ν := ν) fun κ hκ => h κ (hκ.trans (by simp))
    have h3 := h ν (by simp)
    refine ⟨?_, ?_⟩
    · show T.ch ν ω ∘ (T.S ν).kid i (ω ν) = _
      rw [h1, h3]; rfl
    · show (ω ∈ T.ex ν ∧ ω ν ∈ (T.S ν).ok i) ↔ _
      rw [h2, h3]; rfl

/-- The curves of the first generations. -/
def rs (n : ℕ) (ω : Om) : Om := fun ν => if ν.length < n then ω ν else default

theorem measurable_rs (n : ℕ) : Measurable (rs n) := measurable_pi_iff.2 fun ν => by
  unfold rs; split_ifs
  · exact measurable_pi_apply ν
  · exact measurable_const

/-- The information of the first generations. -/
def Fl : Filtration ℕ (inferInstance : MeasurableSpace Om) where
  seq n := MeasurableSpace.comap (rs n) inferInstance
  mono' := fun m n hmn => by
    have e : rs m = rs m ∘ rs n := by
      funext ω ν
      show rs m ω ν = rs m (rs n ω) ν
      unfold rs
      by_cases h : ν.length < m
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h.trans_le hmn)]
      · rw [ite_eq_right h, ite_eq_right h]
    show MeasurableSpace.comap (rs m) _ ≤ MeasurableSpace.comap (rs n) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_rs m).comap_le
  le' := fun n => (measurable_rs n).comap_le

theorem va_rs (z : ℂ) {ν : Nd} {n : ℕ} (hn : ν.length ≤ n) (ω : Om) :
    T.va z ν (rs n ω) = T.va z ν ω := by
  obtain ⟨h1, h2⟩ := agree (T := T) (ω := rs n ω) (ω' := ω) (ν := ν) fun κ hκ =>
    ite_eq_left (hκ.trans_le hn)
  unfold va on
  rw [h1]; simp only [h2]
  split_ifs <;> rfl

/-- The value at the point in the generation `n`. -/
def Un (T : Tr) (z : ℂ) (n : ℕ) (ω : Om) : ℝ := ∑' ν : Nd, if ν.length = n then T.va z ν ω else 0

theorem Ok.Un_eq (h : T.Ok B) {z : ℂ} {ν : Nd} {ω : Om} (hν : T.on z ν ω) :
    T.Un z ν.length ω = T.va z ν ω := by
  unfold Un
  rw [tsum_eq_single ν fun ν' hne => ?_, ite_eq_left rfl]
  split_ifs with hl
  · exact ite_eq_right fun ho => hne (h.same_gen hl ho.1 hν.1 ho.2 hν.2)
  · rfl

theorem Un_none {z : ℂ} {n : ℕ} {ω : Om} (h : ∀ ν : Nd, ν.length = n → ¬ T.on z ν ω) :
    T.Un z n ω = 0 := by
  unfold Un
  refine (tsum_congr fun ν => ?_).trans tsum_zero
  split_ifs with hl
  · exact ite_eq_right (h ν hl)
  · rfl

theorem Ok.mUn (h : T.Ok B) (z : ℂ) (n : ℕ) : Measurable (T.Un z n) := by
  refine Measurable.tsum fun ν => ?_
  split_ifs
  · exact h.mva z ν
  · exact measurable_const

theorem Ok.Un_le (h : T.Ok B) (z : ℂ) (n : ℕ) (ω : Om) : |T.Un z n ω| ≤ B := by
  by_cases hν : ∃ ν : Nd, ν.length = n ∧ T.on z ν ω
  · obtain ⟨ν, rfl, hν⟩ := hν
    rw [h.Un_eq hν]; exact h.va_le z ν ω
  · push Not at hν
    rw [Un_none hν, abs_zero]; exact h.B_nonneg

/-- The change of the value at a node. -/
def dv (T : Tr) (z : ℂ) (ν : Nd) (ω : Om) : ℝ := (∑' i : Ix, T.va z (i :: ν) ω) - T.va z ν ω

theorem Ok.kid_eq (h : T.Ok B) {z : ℂ} {ν : Nd} {ω : Om} {i : Ix} (hi : T.on z (i :: ν) ω) :
    ∑' j : Ix, T.va z (j :: ν) ω = T.va z (i :: ν) ω :=
  tsum_eq_single i fun j hne => ite_eq_right fun ho => hne
    (List.cons.inj (h.same_gen (ν := j :: ν) (ν' := i :: ν) rfl ho.1 hi.1 ho.2 hi.2)).1

theorem kid_none {z : ℂ} {ν : Nd} {ω : Om} (hn : ∀ i : Ix, ¬ T.on z (i :: ν) ω) :
    ∑' j : Ix, T.va z (j :: ν) ω = 0 := by
  rw [← tsum_zero (α := ℝ) (β := Ix)]
  exact tsum_congr fun j => ite_eq_right (hn j)

theorem Ok.dv_zero (h : T.Ok B) {z : ℂ} {ν : Nd} {ω : Om} (hν : ¬ T.on z ν ω) : T.dv z ν ω = 0 := by
  unfold dv
  rw [kid_none fun i hi => hν (h.on_cons.1 hi).1]
  rw [show T.va z ν ω = 0 from ite_eq_right hν, sub_zero]

theorem Ok.dv_le (h : T.Ok B) (z : ℂ) (ν : Nd) (ω : Om) : |T.dv z ν ω| ≤ 2 * B := by
  have h1 : |∑' j : Ix, T.va z (j :: ν) ω| ≤ B := by
    by_cases hi : ∃ i : Ix, T.on z (i :: ν) ω
    · obtain ⟨i, hi⟩ := hi
      rw [h.kid_eq hi]; exact h.va_le _ _ _
    · push Not at hi
      rw [kid_none hi, abs_zero]; exact h.B_nonneg
  unfold dv
  linarith [abs_sub (∑' j : Ix, T.va z (j :: ν) ω) (T.va z ν ω), h.va_le z ν ω]

theorem Ok.mdv (h : T.Ok B) (z : ℂ) (ν : Nd) : Measurable (T.dv z ν) :=
  (Measurable.tsum fun i => h.mva z (i :: ν)).sub (h.mva z ν)

/-- The change of the value is the sum over the nodes of the generation. -/
theorem Ok.Un_succ (h : T.Ok B) (z : ℂ) (n : ℕ) (ω : Om) : T.Un z (n + 1) ω - T.Un z n ω =
    ∑' ν : Nd, if ν.length = n then T.dv z ν ω else 0 := by
  by_cases hν : ∃ ν : Nd, ν.length = n ∧ T.on z ν ω
  · obtain ⟨ν, rfl, hν⟩ := hν
    rw [tsum_eq_single ν fun ν' hne => ?_, ite_eq_left rfl, h.Un_eq hν]
    · unfold dv
      congr 1
      by_cases hi : ∃ i : Ix, T.on z (i :: ν) ω
      · obtain ⟨i, hi⟩ := hi
        rw [h.kid_eq hi]; exact h.Un_eq hi
      · push Not at hi
        rw [kid_none hi]
        refine Un_none fun ν' hl ho => ?_
        rcases ν' with _ | ⟨i, κ⟩
        · simp at hl
        · obtain rfl := h.same_gen (by simpa using hl) (h.on_cons.1 ho).1.1 hν.1
            (h.on_cons.1 ho).1.2 hν.2
          exact hi i ho
    · split_ifs with hl
      · exact h.dv_zero fun ho => hne (h.same_gen hl ho.1 hν.1 ho.2 hν.2)
      · rfl
  · push Not at hν
    have h1 : T.Un z (n + 1) ω = 0 := Un_none fun ν' hl ho => by
      rcases ν' with _ | ⟨i, κ⟩
      · simp at hl
      · exact hν κ (by simpa using hl) (h.on_cons.1 ho).1
    rw [h1, Un_none hν, sub_zero]
    refine ((tsum_congr fun ν => ?_).trans tsum_zero).symm
    split_ifs with hl
    · exact h.dv_zero (hν ν hl)
    · rfl

end Tr
end CriticalFK.P25
