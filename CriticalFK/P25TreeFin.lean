import CriticalFK.P25TreeId

/-! P25, existence: the identity after splitting any finite set of nodes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25

theorem re_tsum_nonpos {ι : Type} {f : ι → ℂ} (h : ∀ i, (f i).re ≤ 0) : (∑' i, f i).re ≤ 0 := by
  by_cases hs : Summable f
  · rw [Complex.re_tsum hs]; exact tsum_nonpos h
  · rw [tsum_eq_zero_of_not_summable hs]; simp

theorem norm_exp_le {z : ℂ} (h : z.re ≤ 0) : ‖Complex.exp z‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 h

namespace Tr
variable (T : Tr) (Φ : HTest)

/-- The exponent of a node, zero if it does not exist. -/
def E (ν : Nd) (ω : Om) : ℂ := if ω ∈ T.ex ν then ee (T.ch ν ω) (T.vl ν) Φ else 0

/-- The exponent of a node of the boundary of the split set `A`. -/
def term (A : Set Nd) (ω : Om) (ν : Nd) : ℂ := if tl A ν ∧ ν ∉ A then T.E Φ ν ω else 0

variable {T} {B : ℝ}

theorem Ok.mee (h : T.Ok B) (ν : Nd) (x : ℝ × ℝ) : Measurable fun ω => ee (T.ch ν ω) x Φ :=
  (measurable_const.mul (Complex.measurable_ofReal.comp
    (meas_int (h.gd ν) (h.mch ν) (measurable_two _ _) Φ))).sub
      (Complex.measurable_ofReal.comp ((meas_green (h.gd ν) (h.mch ν) Φ).const_mul _))

theorem Ok.mE (h : T.Ok B) (ν : Nd) : Measurable (T.E Φ ν) :=
  Measurable.ite (h.mex ν) (h.mee Φ ν _) measurable_const

theorem Ok.mterm (h : T.Ok B) (A : Set Nd) (ν : Nd) : Measurable fun ω => T.term Φ A ω ν := by
  unfold term; split_ifs
  · exact h.mE Φ ν
  · exact measurable_const

theorem Ok.E_re (h : T.Ok B) (ν : Nd) (ω : Om) : (T.E Φ ν ω).re ≤ 0 := by
  unfold E; split_ifs
  · exact ee_re_nonpos (h.gd ν ω) _ Φ
  · simp

theorem Ok.term_re (h : T.Ok B) (A : Set Nd) (ν : Nd) (ω : Om) : (T.term Φ A ω ν).re ≤ 0 := by
  unfold term; split_ifs
  · exact h.E_re Φ ν ω
  · simp

/-- Almost surely the means are right in all nodes. -/
theorem Ok.ae_val (h : T.Ok B) : ∀ᵐ ω ∂T.P, ∀ ν, ∀ i, ω ν ∈ (T.S ν).ok i → ∀ z ∈ H,
    (T.S ν).M (ω ν) (localCoord ((T.S ν).kid i (ω ν)) z) =
      two ((T.S ν).lr i).1 ((T.S ν).lr i).2 z := by
  have := fun ν => (h ν).prob
  refine ae_all_iff.2 fun ν => ?_
  exact (measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) ν).quasiMeasurePreserving.ae (h ν).val

/-- The children of a node. -/
theorem kids (ν : Nd) (ω : Om) (hν : ω ∈ T.ex ν) (i : Ix) : T.E Φ (i :: ν) ω =
    if ω ν ∈ (T.S ν).ok i then ee (T.ch ν ω ∘ (T.S ν).kid i (ω ν)) ((T.S ν).lr i) Φ else 0 := by
  unfold E
  by_cases hi : ω ν ∈ (T.S ν).ok i
  · rw [ite_eq_left hi, ite_eq_left (show ω ∈ T.ex (i :: ν) from ⟨hν, hi⟩)]; rfl
  · rw [ite_eq_right hi, ite_eq_right (show ω ∉ T.ex (i :: ν) from fun h => hi h.2)]

theorem kids_zero (ν : Nd) (ω : Om) (hν : ω ∉ T.ex ν) (i : Ix) : T.E Φ (i :: ν) ω = 0 :=
  ite_eq_right fun h => hν h.1

theorem tl_insert {A : Finset Nd} {μ : Nd} (hlen : ∀ κ ∈ A, κ.length ≤ μ.length) (ν : Nd) :
    tl (insert μ (A : Set Nd)) ν ↔ tl (A : Set Nd) ν ∨ (tl (A : Set Nd) μ ∧ ∃ i, ν = i :: μ) := by
  induction ν with
  | nil => simp [tl]
  | cons i κ ih =>
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with rfl | h2
      · rcases ih.1 h1 with h3 | ⟨-, j, e⟩
        · exact Or.inr ⟨h3, i, rfl⟩
        · exact absurd (congrArg List.length e) (by simp)
      · rcases ih.1 h1 with h3 | ⟨-, j, rfl⟩
        · exact Or.inl ⟨h3, h2⟩
        · exact absurd (hlen _ h2) (by simp)
    · rintro (⟨h1, h2⟩ | ⟨h1, j, e⟩)
      · exact ⟨tl_mono (subset_insert _ _) h1, mem_insert_of_mem _ h2⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact ⟨tl_mono (subset_insert _ _) h1, mem_insert _ _⟩

/-- The new boundary: the node is replaced by its children. -/
theorem term_insert {A : Finset Nd} {μ : Nd} (hμ : μ ∉ A) (hlen : ∀ κ ∈ A, κ.length ≤ μ.length)
    (ht : tl (A : Set Nd) μ) (ω : Om) : T.term Φ (insert μ (A : Set Nd)) ω =
      Function.update (T.term Φ A ω) μ 0 +
        Function.extend (fun i : Ix => i :: μ) (fun i => T.E Φ (i :: μ) ω) 0 := by
  have hinj : Function.Injective fun i : Ix => i :: μ := fun i j e => (List.cons.inj e).1
  have hne : ∀ i : Ix, i :: μ ≠ μ := fun i e => absurd (congrArg List.length e) (by simp)
  funext ν
  rw [Pi.add_apply]
  by_cases h1 : ν = μ
  · subst h1
    rw [Function.update_self, Function.extend_apply' _ _ _ (by rintro ⟨i, e⟩; exact hne i e)]
    unfold term
    rw [ite_eq_right fun h => h.2 (mem_insert _ _)]; simp
  · rw [Function.update_of_ne h1]
    by_cases h2 : ∃ i : Ix, i :: μ = ν
    · obtain ⟨i, rfl⟩ := h2
      rw [hinj.extend_apply]
      have hA : i :: μ ∉ (A : Set Nd) := fun h => absurd (hlen _ h) (by simp)
      unfold term
      rw [ite_eq_left ⟨(tl_insert hlen _).2 (Or.inr ⟨ht, i, rfl⟩), fun h => h.elim h1 hA⟩,
        ite_eq_right fun h => hμ h.1.2, zero_add]
    · rw [Function.extend_apply' _ _ _ h2, Pi.zero_apply, add_zero]
      unfold term
      congr 1
      rw [tl_insert hlen, mem_insert_iff]
      refine propext ⟨?_, ?_⟩
      · rintro ⟨h3 | ⟨-, i, e⟩, h4⟩
        · exact ⟨h3, fun h => h4 (Or.inr h)⟩
        · exact absurd ⟨i, e.symm⟩ h2
      · rintro ⟨h3, h4⟩
        exact ⟨Or.inl h3, fun h => h.elim h1 h4⟩

theorem term_same {A : Finset Nd} {μ : Nd} (hlen : ∀ κ ∈ A, κ.length ≤ μ.length)
    (ht : ¬ tl (A : Set Nd) μ) (ω : Om) : T.term Φ (insert μ (A : Set Nd)) ω = T.term Φ A ω := by
  funext ν
  unfold term
  congr 1
  rw [tl_insert hlen, mem_insert_iff]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h3 | ⟨h, -⟩, h4⟩
    · exact ⟨h3, fun h => h4 (Or.inr h)⟩
    · exact absurd h ht
  · rintro ⟨h3, h4⟩
    exact ⟨Or.inl h3, fun h => h.elim (fun e => ht (e ▸ h3)) h4⟩

theorem Ok.kid_summable (h : T.Ok B) (μ : Nd) {ω : Om}
    (hω : ∀ i, ω μ ∈ (T.S μ).ok i → ∀ z ∈ H, (T.S μ).M (ω μ) (localCoord ((T.S μ).kid i (ω μ)) z) =
      two ((T.S μ).lr i).1 ((T.S μ).lr i).2 z) : Summable fun i : Ix => T.E Φ (i :: μ) ω := by
  by_cases hex : ω ∈ T.ex μ
  · obtain ⟨t, h1, -⟩ := split_sum (h μ) (h.gd μ ω) hω Φ
    simp only [kids Φ μ ω hex]
    exact h1.summable
  · simp only [kids_zero Φ μ ω hex]; exact summable_zero

end Tr
end CriticalFK.P25
