import CriticalFK.P209Star
import CriticalFK.P201GreenB
import CriticalFK.P202SideWindow

/-! P209: the windows of the exhaustion, finite unions of rational balls whose closures lie in an open set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The closed rational ball. -/
def cB (i : ℕ × ℕ) : Set ℂ := closedBall (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1))

/-- The first balls inside an open set. -/
def wq (O : Window) (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k).image Nat.unpair).filter fun i => cB i ⊆ points O

theorem mem_wq {O : Window} {k : ℕ} {i : ℕ × ℕ} : i ∈ wq O k ↔ (∃ n < k, Nat.unpair n = i) ∧ cB i ⊆ points O := by
  simp [wq]

theorem kb_wq (O : Window) (k : ℕ) : kb (wq O k) ⊆ points O :=
  iUnion₂_subset fun _ hi => (mem_wq.1 hi).2

theorem fb_wq_le (O : Window) (k : ℕ) : fb (wq O k) ≤ O := (fb_sub_kb _).trans (kb_wq O k)

theorem fb_mono {F F' : Finset (ℕ × ℕ)} (h : F ⊆ F') : fb F ≤ fb F' :=
  biUnion_subset_biUnion_left (t := fun i => qBall i) h

theorem wq_mono (O : Window) : Monotone (wq O) := fun k l hkl i hi =>
  mem_wq.2 ⟨(mem_wq.1 hi).1.imp fun _ h => ⟨h.1.trans_le hkl, h.2⟩, (mem_wq.1 hi).2⟩

theorem iUnion_wq (O : Window) : ⋃ k, ((fb (wq O k) : Window) : Set ℂ) = points O := by
  refine Subset.antisymm (iUnion_subset fun k => fb_wq_le O k) fun z hz => ?_
  obtain ⟨F, h1, h2⟩ := exists_fb (isCompact_singleton (x := z)) O.isOpen (singleton_subset_iff.2 hz)
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h1 rfl)
  refine mem_iUnion.2 ⟨Nat.pair i.1 i.2 + 1, mem_iUnion₂.2 ⟨i, mem_wq.2 ⟨⟨_, Nat.lt_succ_self _, Nat.unpair_pair _ _⟩, ?_⟩, hzi⟩⟩
  exact (subset_iUnion₂ (s := fun i (_ : i ∈ F) => cB i) i hi).trans h2

theorem measurableSet_wq (k : ℕ) (F : Finset (ℕ × ℕ)) : MeasurableSet {O : Window | wq O k = F} := by
  have e : {O : Window | wq O k = F} = {_O | F ⊆ (Finset.range k).image Nat.unpair} ∩
      ⋂ i ∈ (Finset.range k).image Nat.unpair, {O : Window | cB i ⊆ points O ↔ i ∈ F} := by
    ext O
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨Finset.filter_subset _ _, fun i hi => ⟨fun h => Finset.mem_filter.2 ⟨hi, h⟩, fun h => (Finset.mem_filter.1 h).2⟩⟩
    · rintro ⟨h1, h2⟩
      ext i
      exact ⟨fun h => (h2 i (Finset.mem_filter.1 h).1).1 (Finset.mem_filter.1 h).2,
        fun h => Finset.mem_filter.2 ⟨h1 h, (h2 i (h1 h)).2 h⟩⟩
  rw [e]
  refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun i _ => ?_)
  have h : MeasurableSet {O : Window | cB i ⊆ points O} := MoT.S05M2.meas_sub (isCompact_closedBall _ _)
  by_cases hi : i ∈ F
  · simp only [hi, iff_true]; exact h
  · simp only [hi, iff_false]; exact h.compl

/-- The outside of the finite union. -/
def oc (F : Finset (ℕ × ℕ)) : Window := ⟨(kb F)ᶜ, (isCompact_kb F).isClosed.isOpen_compl⟩

theorem points_oc (F : Finset (ℕ × ℕ)) : points (oc F) = (kb F)ᶜ := rfl

theorem fb_adm (F : Finset (ℕ × ℕ)) : ZBAdmissible (fb F) := P201.adm (isBounded_fb F)

theorem fb_oc (F : Finset (ℕ × ℕ)) : Disjoint (closure (points (fb F))) (points (oc F)) :=
  disjoint_compl_right.mono_left (closure_minimal (fb_sub_kb F) (isCompact_kb F).isClosed)

theorem oc_nonempty (F : Finset (ℕ × ℕ)) : (points (oc F)).Nonempty := by
  rw [points_oc, nonempty_compl]
  intro h
  exact noncompact_univ ℂ (h ▸ isCompact_kb F)

/-- A set on the sphere which avoids infinity and the balls. -/
theorem sub_oc {F : Finset (ℕ × ℕ)} {A : Set Sph} (hp : pole ∉ A) (hd : Disjoint A (pt '' kb F)) :
    A ⊆ onSphere (oc F) := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe z => exact ⟨z, fun hz => hd.le_bot ⟨hx, mem_image_of_mem pt hz⟩, rfl⟩

theorem cutVar_eq (B : Window) (φ : PlaneTest) : cutVar B φ = greenCov (points B) φ φ :=
  InteractingSLE.GFF.zeroGFFTestCov_indicator B φ.continuous φ.hasCompactSupport φ.continuous φ.hasCompactSupport

/-- **The variances of the windows exhaust the variance.** -/
theorem tendsto_cutVar {U O : Window} (hU : ZBAdmissible U) (hO : O ≤ U) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U) :
    Tendsto (fun k => Real.exp (-(cutVar (fb (wq O k)) φ) / 2)) atTop
      (𝓝 (Real.exp (-(greenCov (points O) φ φ) / 2))) := by
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have h := P201.Adm.gv_iSup hU (W := fun k => fb (wq O k)) (fun k l hkl => fb_mono (wq_mono O hkl))
    (fun k => (fb_wq_le O k).trans hO) φ'
  rw [iUnion_wq] at h
  have h2 : Tendsto (fun k => cutVar (fb (wq O k)) φ) atTop (𝓝 (greenCov (points O) φ φ)) :=
    h.congr fun k => (cutVar_eq _ φ).symm
  exact (Real.continuous_exp.tendsto _).comp (h2.neg.div_const 2)

end CriticalFK.P209
