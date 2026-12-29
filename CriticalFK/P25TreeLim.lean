import CriticalFK.P25TreeStep

/-! P25, existence: the cells of a boundary of the tree are disjoint; the limit of the identity when
all nodes which are not leaves are split. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.LocalSets (zeroGFFTestCov_self_nonneg)
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ}

theorem Ok.V_cons (h : T.Ok B) (i : Ix) (ν : Nd) (ω : Om) :
    V (T.ch (i :: ν) ω) = localCoord (T.ch ν ω) '' V ((T.S ν).kid i (ω ν)) :=
  V_comp ((h ν).gd i _)

theorem Ok.V_mono (h : T.Ok B) (i : Ix) (ν : Nd) (ω : Om) : V (T.ch (i :: ν) ω) ⊆ V (T.ch ν ω) := by
  rw [h.V_cons]; exact image_mono ((h ν).gd i _).V_sub

/-- Two cells of the same generation with a common point are the same. -/
theorem Ok.same_gen (h : T.Ok B) {ω : Om} {z : ℂ} : ∀ {ν ν' : Nd}, ν.length = ν'.length →
    ω ∈ T.ex ν → ω ∈ T.ex ν' → z ∈ V (T.ch ν ω) → z ∈ V (T.ch ν' ω) → ν = ν'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _, _, _ => absurd hl (by simp)
  | i :: ν, i' :: ν', hl, h1, h2, h3, h4 => by
    obtain rfl := h.same_gen (by simpa using hl) h1.1 h2.1 (h.V_mono _ _ _ h3) (h.V_mono _ _ _ h4)
    rw [h.V_cons] at h3 h4
    by_contra hne
    have hi : i ≠ i' := fun e => hne (by rw [e])
    exact disjoint_left.1 ((h.gd ν ω).disj ((h ν).gd i _).V_sub ((h ν).gd i' _).V_sub
      ((h ν).disj _ i i' hi h1.2 h2.2)) h3 h4

/-- The ancestors of a node. -/
theorem Ok.anc (h : T.Ok B) {A : Set Nd} {ω : Om} {z : ℂ} {n : ℕ} : ∀ {ν : Nd}, tl A ν → ω ∈ T.ex ν →
    z ∈ V (T.ch ν ω) → n < ν.length → ∃ κ, κ.length = n ∧ κ ∈ A ∧ ω ∈ T.ex κ ∧ z ∈ V (T.ch κ ω)
  | [], _, _, _, hn => absurd hn (by simp)
  | i :: ν, h1, h2, h3, hn => by
    have h4 := h.V_mono _ _ _ h3
    rcases (Nat.lt_succ_iff.1 (by simpa using hn)).lt_or_eq with h5 | h5
    · exact h.anc h1.1 h2.1 h4 h5
    · exact ⟨ν, h5.symm, h1.2, h2.1, h4⟩

/-- The node belongs to the boundary of the split set, and exists. -/
def bd (T : Tr) (A : Set Nd) (ω : Om) (ν : Nd) : Prop := (tl A ν ∧ ν ∉ A) ∧ ω ∈ T.ex ν

theorem Ok.bd_eq (h : T.Ok B) {A : Set Nd} {ω : Om} {z : ℂ} {ν ν' : Nd} (h1 : T.bd A ω ν)
    (h2 : T.bd A ω ν') (h3 : z ∈ V (T.ch ν ω)) (h4 : z ∈ V (T.ch ν' ω)) : ν = ν' := by
  rcases lt_trichotomy ν.length ν'.length with hl | hl | hl
  · obtain ⟨κ, e, hA, hx, hz⟩ := h.anc h2.1.1 h2.2 h4 hl
    exact absurd (h.same_gen e hx h1.2 hz h3 ▸ hA) h1.1.2
  · exact h.same_gen hl h1.2 h2.2 h3 h4
  · obtain ⟨κ, e, hA, hx, hz⟩ := h.anc h1.1.1 h1.2 h3 hl
    exact absurd (h.same_gen e hx h2.2 hz h4 ▸ hA) h2.1.2

/-- The union of the cells of the boundary. -/
def rg (T : Tr) (A : Set Nd) (ω : Om) : Set ℂ := ⋃ ν, ⋃ _ : T.bd A ω ν, V (T.ch ν ω)

theorem Ok.rg_open (h : T.Ok B) (A : Set Nd) (ω : Om) : IsOpen (T.rg A ω) :=
  isOpen_iUnion fun ν => isOpen_iUnion fun _ => (h.gd ν ω).V_open

theorem Ok.rg_sub (h : T.Ok B) (A : Set Nd) (ω : Om) : T.rg A ω ⊆ H :=
  iUnion_subset fun ν => iUnion_subset fun _ => (h.gd ν ω).V_sub

/-- The cell, empty if the node is not in the boundary. -/
def cl (T : Tr) (A : Set Nd) (ω : Om) (ν : Nd) : Set ℂ := if T.bd A ω ν then V (T.ch ν ω) else ∅

theorem Ok.cl_props (h : T.Ok B) (A : Set Nd) (ω : Om) : (∀ ν, IsOpen (T.cl A ω ν)) ∧
    (∀ ν, T.cl A ω ν ⊆ H) ∧ (Pairwise fun ν ν' => Disjoint (T.cl A ω ν) (T.cl A ω ν')) ∧
    ⋃ ν, T.cl A ω ν = T.rg A ω := by
  refine ⟨fun ν => ?_, fun ν => ?_, fun ν ν' hne => ?_, ?_⟩
  · unfold cl; split_ifs
    · exact (h.gd ν ω).V_open
    · exact isOpen_empty
  · unfold cl; split_ifs
    · exact (h.gd ν ω).V_sub
    · exact empty_subset _
  · refine disjoint_left.2 fun z hz hz' => hne ?_
    unfold cl at hz hz'
    split_ifs at hz hz' with h1 h2
    · exact h.bd_eq h1 h2 hz hz'
    · exact absurd hz' (notMem_empty _)
    · exact absurd hz (notMem_empty _)
    · exact absurd hz (notMem_empty _)
  · unfold rg
    refine iUnion_congr fun ν => ?_
    unfold cl
    by_cases hν : T.bd A ω ν
    · simp only [hν, ite_true, iUnion_true]
    · simp only [hν, ite_false, iUnion_false]

/-- The weight which dominates the exponents. -/
def wt (B : ℝ) (Φ : HTest) (z : ℂ) : ℝ := B * |Φ z| + cH / 2 * (Φ z * ‖z‖) ^ 2

theorem wt_int (B : ℝ) (Φ : HTest) : Integrable (wt B Φ) :=
  ((Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).abs.const_mul B).add
    ((integrable_wt Φ).const_mul _)

theorem Ok.B_nonneg (h : T.Ok B) : 0 ≤ B := (abs_nonneg _).trans (h []).bx.1

theorem wt_nonneg {B : ℝ} (hB : 0 ≤ B) (Φ : HTest) (z : ℂ) : 0 ≤ wt B Φ z := by
  have := cH_pos
  unfold wt; positivity

theorem norm_ee {f : SphereMap} (hf : Gd f) {x : ℝ × ℝ} (hx : |x.1| ≤ B ∧ |x.2| ≤ B) (Φ : HTest) :
    ‖ee f x Φ‖ ≤ ∫ z in V f, wt B Φ z := by
  have hΦi : Integrable (Φ : ℂ → ℝ) := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have h1 : |∫ z in V f, two x.1 x.2 (iv f z) * Φ z| ≤ ∫ z in V f, B * |Φ z| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hΦi.abs.const_mul B).integrableOn ?_
    refine (ae_restrict_iff' hf.V_open.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_le.2 (two_mem (iv_mem hz).1 (abs_le.1 hx.1) (abs_le.1 hx.2))) (abs_nonneg _)
  have h2 := green_le hf.V_open hf.V_sub Φ
  have h3 := zeroGFFTestCov_self_nonneg hf.V_open hf.V_sub Φ
  unfold wt
  rw [integral_add (hΦi.abs.const_mul B).integrableOn ((integrable_wt Φ).const_mul _).integrableOn,
    integral_const_mul (cH / 2)]
  unfold ee
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact h1
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- The weight of a node. -/
def wn (T : Tr) (B : ℝ) (Φ : HTest) (A : Set Nd) (ω : Om) (ν : Nd) : ℝ := ∫ z in T.cl A ω ν, wt B Φ z

theorem Ok.wn_sum (h : T.Ok B) (Φ : HTest) (A : Set Nd) (ω : Om) :
    HasSum (T.wn B Φ A ω) (∫ z in T.rg A ω, wt B Φ z) := by
  obtain ⟨h1, -, h3, h4⟩ := h.cl_props A ω
  have := mean_hasSum h1 h3 (f := wt B Φ) (wt_int B Φ).integrableOn
  rwa [h4] at this

theorem Ok.wn_nonneg (h : T.Ok B) (Φ : HTest) (A : Set Nd) (ω : Om) (ν : Nd) : 0 ≤ T.wn B Φ A ω ν :=
  integral_nonneg fun z => wt_nonneg h.B_nonneg Φ z

theorem Ok.term_le (h : T.Ok B) (Φ : HTest) (A : Set Nd) (ω : Om) (ν : Nd) :
    ‖T.term Φ A ω ν‖ ≤ T.wn B Φ A ω ν := by
  by_cases hν : T.bd A ω ν
  · have e1 : T.term Φ A ω ν = ee (T.ch ν ω) (T.vl ν) Φ := by
      unfold term E; rw [ite_eq_left hν.1, ite_eq_left hν.2]
    have e2 : T.cl A ω ν = V (T.ch ν ω) := ite_eq_left hν
    unfold wn
    rw [e1, e2]
    exact norm_ee (h.gd ν ω) (h ν).bx Φ
  · have e1 : T.term Φ A ω ν = 0 := by
      unfold term E
      by_cases h1 : tl A ν ∧ ν ∉ A
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hν ⟨h1, h2⟩]
      · rw [ite_eq_right h1]
    rw [e1, norm_zero]; exact h.wn_nonneg Φ A ω ν

end Tr
end CriticalFK.P25
