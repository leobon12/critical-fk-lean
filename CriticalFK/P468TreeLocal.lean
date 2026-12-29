import CriticalFK.P468TreeKernel
import IGBlueprint.Lib.N42_1CovSplit

/-! Restriction of the finite-depth field character to one occupied node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr

theorem tl_depth (d : ℕ) (ν : Nd) : tl {κ | κ.length ≤ d} ν ↔ ν.length ≤ d + 1 := by
  induction ν with
  | nil => simp [tl]
  | cons i ν ih => simp only [tl, mem_setOf_eq, List.length_cons, ih]; omega

theorem term_depth (T : Tr) (Φ : HTest) (d : ℕ) (ω : Om) (ν : Nd) :
    T.term Φ {κ | κ.length ≤ d} ω ν = if ν.length = d + 1 then T.E Φ ν ω else 0 := by
  unfold term
  congr 1
  rw [tl_depth]
  simp only [mem_setOf_eq]
  apply propext
  omega

theorem ee_off {f : SphereMap} (hf : Gd f) (x : ℝ × ℝ) (Φ : HTest)
    (hd : Disjoint (V f) (tsupport (Φ : ℂ → ℝ))) : ee f x Φ = 0 := by
  have he : ∫ z in V f, two x.1 x.2 (iv f z) * Φ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1 hd hz h), mul_zero]
  have hc := Lib.N42_1CovSplit.greenCov_off_right Φ Φ hd
  simp only [greenCov] at hc
  simp [ee, he, hc]

theorem depth_term_extend {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {ν : Nd}
    (hν : ω ∈ T.ex ν) (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ V (T.ch ν ω)) :
    T.term Φ {κ | κ.length ≤ ν.length} ω =
      Function.extend (fun i : Ix => i :: ν) (fun i => T.E Φ (i :: ν) ω) 0 := by
  have hinj : Function.Injective fun i : Ix => i :: ν := fun i j he => (List.cons.inj he).1
  funext μ
  rw [term_depth]
  rcases μ with _ | ⟨i, κ⟩
  · rw [ite_eq_right (by simp), Function.extend_apply' _ _ _ (by simp)]
    rfl
  · by_cases he : κ = ν
    · subst κ
      rw [hinj.extend_apply, ite_eq_left (by simp)]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact he (List.cons.inj hj).2.symm)]
      change (if (i :: κ).length = ν.length + 1 then T.E Φ (i :: κ) ω else 0) = 0
      split_ifs with hl
      · unfold E
        split_ifs with hx
        · apply ee_off (h.gd _ ω)
          refine disjoint_left.2 fun z hz hz' => he ?_
          exact h.same_gen (by simpa using hl) hx.1 hν (h.V_mono i κ ω hz) (hΦ hz')
        · rfl
      · rfl

/-- A test supported in a node sees only that node's splitting. -/
theorem depth_char_node {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {ν : Nd}
    (hν : ω ∈ T.ex ν)
    (hv : ∀ i, ω ν ∈ (T.S ν).ok i → ∀ z ∈ H,
      (T.S ν).M (ω ν) (localCoord ((T.S ν).kid i (ω ν)) z) =
        two ((T.S ν).lr i).1 ((T.S ν).lr i).2 z)
    (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ V (T.ch ν ω)) :
    Complex.exp (∑' μ, T.term Φ {κ | κ.length ≤ ν.length} ω μ) =
      gc (localCoord (T.ch ν ω) '' (T.S ν).reg (ω ν))
        (fun z => (T.S ν).M (ω ν) (iv (T.ch ν ω) z)) Φ := by
  obtain ⟨t, ht, he⟩ := split_sum (h ν) (h.gd ν ω) hv Φ
  have hinj : Function.Injective fun i : Ix => i :: ν := fun i j he => (List.cons.inj he).1
  have hs : HasSum (fun i : Ix => T.E Φ (i :: ν) ω) t := by
    refine ht.congr_fun fun i => ?_
    rw [kids Φ ν ω hν i]
  rw [depth_term_extend h hν Φ hΦ, ((hasSum_extend_zero hinj).2 hs).tsum_eq, he]

/-- In the conformal chart of a node the finite-depth character is the
character of its own line splitting. -/
theorem depth_char_push {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {ν : Nd}
    (hν : ω ∈ T.ex ν)
    (hv : ∀ i, ω ν ∈ (T.S ν).ok i → ∀ z ∈ H,
      (T.S ν).M (ω ν) (localCoord ((T.S ν).kid i (ω ν)) z) =
        two ((T.S ν).lr i).1 ((T.S ν).lr i).2 z)
    (θ Φ : HTest)
    (hΦ : ∀ z, Φ z = SupercriticalConformalCovariance.confPushTest (h.gd ν ω).conf θ z) :
    Complex.exp (∑' μ, T.term Φ {κ | κ.length ≤ ν.length} ω μ) =
      gc ((T.S ν).reg (ω ν)) ((T.S ν).M (ω ν)) θ := by
  have hs : tsupport (Φ : ℂ → ℝ) ⊆ V (T.ch ν ω) := by
    rw [show (Φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest (h.gd ν ω).conf θ
      from funext hΦ]
    exact (SupercriticalConformalCovariance.confPushTest (h.gd ν ω).conf θ).tsupport_subset
  rw [depth_char_node h hν hv Φ hs]
  exact gc_push (h.gd ν ω) (reg_open (h ν) _) (reg_sub (h ν) _) _ θ Φ hΦ

end CriticalFK.P468

#print axioms CriticalFK.P468.depth_char_push
