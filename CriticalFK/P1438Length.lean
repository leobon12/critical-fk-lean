import CriticalFK.P525Deterministic
import CriticalFK.P526Curves

/-! P1438. Lengths for the completed distance: a curve which runs around a loop a few times, and short curves
from one open set to another near a common limit point. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1438

/-- A loop, continued with period one. -/
def turn {X : Type*} (γ : unitInterval → X) (t : ℝ) : X := γ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

theorem turn_of_mem {X : Type*} {γ : unitInterval → X} (h01 : γ 0 = γ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    turn γ t = γ ⟨t, ht⟩ := by
  unfold turn
  rcases ht.2.eq_or_lt with rfl | h
  · have : (⟨Int.fract (1 : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : unitInterval) = 0 :=
      Subtype.ext Int.fract_one
    rw [this, h01]; rfl
  · congr 1; exact Subtype.ext (Int.fract_eq_self.mpr ⟨ht.1, h⟩)

theorem turn_add_int {X : Type*} (γ : unitInterval → X) (t : ℝ) (n : ℤ) : turn γ (t + n) = turn γ t := by
  unfold turn; congr 1; exact Subtype.ext (Int.fract_add_intCast t n)

theorem turn_continuous {X : Type*} [TopologicalSpace X] {γ : unitInterval → X} (hγ : Continuous γ)
    (h01 : γ 0 = γ 1) : Continuous (turn γ) := by
  have h : turn γ = (fun t => γ (projIcc 0 1 zero_le_one t)) ∘ Int.fract := funext fun t => by
    change _ = γ (projIcc 0 1 zero_le_one (Int.fract t))
    rw [projIcc_of_mem zero_le_one ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]; rfl
  rw [h]
  refine ContinuousOn.comp_fract'' (hγ.comp continuous_projIcc).continuousOn ?_
  change γ (projIcc 0 1 zero_le_one 0) = γ (projIcc 0 1 zero_le_one 1)
  rw [projIcc_left, projIcc_right]; exact h01

theorem turn_variation {X : Type*} [PseudoEMetricSpace X] {γ : unitInterval → X} (h01 : γ 0 = γ 1) :
    eVariationOn (turn γ) (Icc (-1) 3) ≤ 4 * eVariationOn γ univ := by
  have h0 : ∀ n : ℤ, eVariationOn (turn γ) (Icc n (n + 1)) ≤ eVariationOn γ univ := fun n => by
    have e : EqOn (turn γ) (fun t => γ (projIcc 0 1 zero_le_one (t - n))) (Icc (n : ℝ) (n + 1)) := fun t ht => by
      have hm : t - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change turn γ t = γ (projIcc 0 1 zero_le_one (t - n))
      rw [projIcc_of_mem zero_le_one hm, ← turn_of_mem h01 hm, ← turn_add_int γ (t - n) n, sub_add_cancel]
    rw [eVariationOn.congr e]
    exact eVariationOn.comp_le_of_monotoneOn γ (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (t - n))
      (fun a _ b _ hab => monotone_projIcc _ (by linarith)) (fun _ _ => mem_univ _)
  have add : ∀ a c d : ℝ, a ≤ c → c ≤ d → eVariationOn (turn γ) (Icc a d) =
      eVariationOn (turn γ) (Icc a c) + eVariationOn (turn γ) (Icc c d) := fun a c d h1 h2 => by
    have := eVariationOn.Icc_add_Icc (turn γ) (s := univ) h1 h2 (mem_univ _)
    simpa only [univ_inter] using this.symm
  have a1 := h0 (-1)
  have a2 := h0 0
  have a3 := h0 1
  have a4 := h0 2
  norm_num at a1 a2 a3 a4
  rw [add (-1) 0 3 (by norm_num) (by norm_num), add 0 1 3 (by norm_num) (by norm_num),
    add 1 2 3 (by norm_num) (by norm_num)]
  refine (add_le_add a1 (add_le_add a2 (add_le_add a3 a4))).trans_eq ?_
  ring

/-- Running through at most four periods of a loop. -/
theorem turn_comp {X : Type*} [PseudoEMetricSpace X] {γ c : unitInterval → X} (h01 : γ 0 = γ 1) {s τ : ℝ}
    (hs : -1 ≤ s) (hτ : 0 ≤ τ) (hsτ : s + τ ≤ 3) (hc : ∀ u, c u = turn γ (s + τ * u)) :
    eVariationOn c univ ≤ 4 * eVariationOn γ univ := by
  refine le_trans ?_ (turn_variation h01)
  have e : c = turn γ ∘ fun u : unitInterval => s + τ * u := funext hc
  rw [e]
  refine eVariationOn.comp_le_of_monotoneOn _ _ (fun a _ b _ hab => ?_) fun u _ => ?_
  · have : (a : ℝ) ≤ b := hab
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hτ)
  · constructor <;> nlinarith [u.2.1, u.2.2]

/-- The length of a curve, as the variation for the installed metric. -/
theorem length_eq_variation (d : ST2.SphereDistance) (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ST2.Sphere))
    (hm : ∀ x y, m.dist x y = d (x, y)) (p : C(unitInterval, ST2.Sphere)) :
    ST2.curveLength d p = @eVariationOn unitInterval _ ST2.Sphere _
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace _ (m.replaceTopology ht.symm).toPseudoMetricSpace.toPseudoEMetricSpace)
      p univ :=
  (P525.curveLength_eq_pathLength d m ht hm p).trans
    (@PositiveQMetric.pathLength_eq_variation_univ ST2.Sphere
      (m.replaceTopology ht.symm).toPseudoMetricSpace.toPseudoEMetricSpace _ _ _)

theorem turn_length {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d) (γ c : C(unitInterval, ST2.Sphere))
    (h01 : γ 0 = γ 1) {s τ : ℝ} (hs : -1 ≤ s) (hτ : 0 ≤ τ) (hsτ : s + τ ≤ 3) (hc : ∀ u, c u = turn γ (s + τ * u)) :
    ST2.curveLength d c ≤ 4 * ST2.curveLength d γ := by
  obtain ⟨m, ht, hm, -⟩ := hd
  rw [length_eq_variation d m ht hm, length_eq_variation d m ht hm]
  exact @turn_comp ST2.Sphere (m.replaceTopology ht.symm).toPseudoMetricSpace.toPseudoEMetricSpace γ c h01 s τ
    hs hτ hsτ hc

theorem distance_le_length (d : ST2.SphereDistance) (p : C(unitInterval, ST2.Sphere)) (t : unitInterval) :
    ENNReal.ofReal (d (p 0, p t)) ≤ ST2.curveLength d p := by
  let s : ℕ → unitInterval := fun i => if i = 0 then 0 else if i = 1 then t else 1
  have hs : Monotone s := by
    refine monotone_nat_of_le_succ fun i => ?_
    rcases i with _ | _ | i
    · exact unitInterval.nonneg'
    · simp only [s]; norm_num; exact unitInterval.le_one'
    · simp [s]
  refine le_iSup_of_le 2 (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le (by simp [s])
    (le_iSup_of_le (by simp [s]) ?_))))
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [s]

theorem punctured_open : IsOpen ST2.punctured := (finite_range ST2.standardMarks).isClosed.isOpen_compl

/-- Short curves away from the marks between two open sets near a common limit point. -/
theorem short_transverse {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d)
    (hl : ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured, ST2.internalDistance d ST2.punctured x y = ENNReal.ofReal (d (x, y)))
    {A B U : Set ST2.Sphere} (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U) {x₀ : ST2.Sphere} (h0 : x₀ ∈ U)
    (hxA : x₀ ∈ closure A) (hxB : x₀ ∈ closure B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : C(unitInterval, ST2.Sphere), T 0 ∈ A ∧ T 1 ∈ B ∧ (∀ t, T t ∈ U ∧ T t ∈ ST2.punctured) ∧
      ST2.curveLength d T ≤ ENNReal.ofReal ε := by
  have hdense : Dense ST2.punctured := by
    have := P03.sphere_completion_dense d hd
    rwa [DenseRange, Subtype.range_val] at this
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ y, d (x₀, y) < ρ → y ∈ U := by
    obtain ⟨m, ht, hm, -⟩ := hd
    let m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.mp hU x₀ h0
    exact ⟨ρ, hρ, fun y hy => h (show m.dist y x₀ < ρ by rw [m.dist_comm, hm]; exact hy)⟩
  have htri : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z) := by
    obtain ⟨m, -, hm, -⟩ := hd
    intro x y z
    rw [← hm, ← hm, ← hm]; exact m.dist_triangle x y z
  have hsymm : ∀ x y, d (x, y) = d (y, x) := by
    obtain ⟨m, -, hm, -⟩ := hd
    intro x y
    rw [← hm, ← hm]; exact m.dist_comm x y
  have hself : d (x₀, x₀) = 0 := by
    obtain ⟨m, -, hm, -⟩ := hd
    rw [← hm]; exact m.dist_self x₀
  set κ := min ρ ε with hκ
  have hκ0 : 0 < κ := lt_min hρ hε
  have hN : IsOpen {y | d (x₀, y) < κ / 4} := isOpen_lt (d.continuous.comp (by fun_prop)) continuous_const
  have hN0 : x₀ ∈ {y | d (x₀, y) < κ / 4} := by change d (x₀, x₀) < κ / 4; rw [hself]; linarith
  have pick : ∀ A : Set ST2.Sphere, IsOpen A → x₀ ∈ closure A → ∃ z ∈ A, z ∈ ST2.punctured ∧ d (x₀, z) < κ / 4 := by
    intro A hA hx
    obtain ⟨z, hz⟩ := hdense.inter_open_nonempty _ (hN.inter hA) (mem_closure_iff.mp hx _ hN hN0)
    exact ⟨z, hz.1.2, hz.2, hz.1.1⟩
  obtain ⟨z, hzA, hzp, hz⟩ := pick A hA hxA
  obtain ⟨y, hyB, hyp, hy⟩ := pick B hB hxB
  have hzy : d (z, y) < κ / 2 := by
    have := htri z x₀ y
    rw [hsymm z x₀] at this; linarith
  have hlt : ST2.internalDistance d ST2.punctured z y < ENNReal.ofReal (κ / 2) := by
    rw [hl z hzp y hyp]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hzy
  obtain ⟨T, hT⟩ := iInf_lt_iff.mp hlt
  obtain ⟨T0, hT⟩ := iInf_lt_iff.mp hT
  obtain ⟨T1, hT⟩ := iInf_lt_iff.mp hT
  obtain ⟨Tp, hT⟩ := iInf_lt_iff.mp hT
  refine ⟨T, T0 ▸ hzA, T1 ▸ hyB, fun t => ⟨hball _ ?_, Tp t⟩, hT.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h1 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp ((distance_le_length d T t).trans_lt hT)
    rw [T0] at h1
    have := htri x₀ z (T t)
    linarith [min_le_left ρ ε]
  · linarith [min_le_right ρ ε]

end CriticalFK.P1438
