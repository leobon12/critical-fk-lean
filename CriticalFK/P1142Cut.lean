import CriticalFK.P25L2
import CriticalFK.P25Side
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! P1142: finitely many cut-offs of one test function away from a closed set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1142
open P25

/-- The cut-offs of `φ` at scale `r`: discs `c i` which cover the support, and for every set of
indices a test which vanishes on the chosen discs and is `φ` off the doubled discs. -/
structure Cut (φ : HT) (r : ℝ) (N : ℕ) (c : Fin N → ℂ) (η : Finset (Fin N) → HT) : Prop where
  cover : tsupport φ ⊆ ⋃ i, ball (c i) r
  le : ∀ I z, |φ z - η I z| ≤ |φ z|
  supp : ∀ I, tsupport (η I) ⊆ tsupport φ
  zero : ∀ I, ∀ i ∈ I, ∀ x ∈ ball (c i) r, η I x = 0
  same : ∀ I x, (∀ i ∈ I, x ∉ ball (c i) (2 * r)) → η I x = φ x

theorem exists_cut (φ : HT) {r : ℝ} (hr : 0 < r) : ∃ N c η, Cut φ r N c η := by
  classical
  obtain ⟨t, -, ht⟩ := φ.hasCompactSupport.isCompact.elim_nhds_subcover (fun x => ball x r)
    fun x _ => ball_mem_nhds x hr
  let c : Fin t.card → ℂ := fun i => (t.equivFin.symm i : ℂ)
  let b : ∀ i, ContDiffBump (c i) := fun i => ⟨r, 2 * r, hr, by linarith⟩
  let p : Finset (Fin t.card) → ℂ → ℝ := fun I z => ∏ i ∈ I, (1 - b i z)
  have hp0 : ∀ I z, 0 ≤ p I z := fun I z =>
    Finset.prod_nonneg fun i _ => by linarith [(b i).le_one (x := z)]
  have hp1 : ∀ I z, p I z ≤ 1 := fun I z =>
    Finset.prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨by linarith [(b i).le_one (x := z)], by linarith [(b i).nonneg (x := z)]⟩) |>.2
  have hps : ∀ I, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p I) := fun I =>
    contDiff_prod fun i _ => contDiff_const.sub (b i).contDiff
  have hts : ∀ I, tsupport (fun z => φ z * p I z) ⊆ tsupport φ := fun I =>
    closure_mono fun z hz => Function.mem_support.2 fun h =>
      (Function.mem_support.1 hz) (by rw [h, zero_mul])
  let η : Finset (Fin t.card) → HT := fun I =>
    ⟨fun z => φ z * p I z, φ.contDiff.mul (hps I),
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hts I),
      (hts I).trans φ.tsupport_subset⟩
  refine ⟨t.card, c, η, ⟨fun x hx => ?_, fun I z => ?_, hts, fun I i hi x hx => ?_,
    fun I x hx => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    simpa [c] using hxy
  · show |φ z - φ z * p I z| ≤ |φ z|
    rw [show φ z - φ z * p I z = φ z * (1 - p I z) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hp0 I z, hp1 I z]
  · show φ x * p I x = 0
    have h1 : b i x = 1 := (b i).one_of_mem_closedBall (ball_subset_closedBall hx)
    have : p I x = 0 := Finset.prod_eq_zero hi (by rw [h1, sub_self])
    rw [this, mul_zero]
  · show φ x * p I x = φ x
    have : p I x = 1 := Finset.prod_eq_one fun i hi => by
      have h1 : b i x = 0 := (b i).zero_of_le_dist (by
        have := hx i hi; rwa [mem_ball, not_lt] at this)
      rw [h1, sub_zero]
    rw [this, mul_one]

open Classical in
/-- The discs which meet a set. -/
def hit {N : ℕ} (c : Fin N → ℂ) (r : ℝ) (S : Set ℂ) : Finset (Fin N) :=
  Finset.univ.filter fun i => ¬ Disjoint S (ball (c i) (2 * r) ∩ H)

theorem mem_hit {N : ℕ} {c : Fin N → ℂ} {r : ℝ} {S : Set ℂ} {i : Fin N} :
    i ∈ hit c r S ↔ ¬ Disjoint S (ball (c i) (2 * r) ∩ H) := by simp [hit]

variable {φ : HT} {r : ℝ} {N : ℕ} {c : Fin N → ℂ} {η : Finset (Fin N) → HT}

theorem Cut.off (h : Cut φ r N c η) (hr : 0 < r) (S : Set ℂ) (hS : S ⊆ H) :
    tsupport (η (hit c r S)) ⊆ H \ S := by
  intro x hx
  have hxφ := h.supp _ hx
  refine ⟨φ.tsupport_subset hxφ, fun hxS => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.cover hxφ)
  have hm : i ∈ hit c r S := mem_hit.2 (not_disjoint_iff.2
    ⟨x, hxS, ball_subset_ball (by linarith) hi, hS hxS⟩)
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [isOpen_ball.mem_nhds hi] with y hy
  exact h.zero _ i hm y hy

theorem Cut.eq_of (h : Cut φ r N c η) {S : Set ℂ} {x : ℂ} {s : ℝ} (hs : ball x s ⊆ H \ S)
    (hrs : 4 * r ≤ s) : η (hit c r S) x = φ x := by
  refine h.same _ _ fun i hi hx => ?_
  obtain ⟨w, hwS, hw, -⟩ := not_disjoint_iff.1 (mem_hit.1 hi)
  refine (hs (show w ∈ ball x s from ?_)).2 hwS
  rw [mem_ball] at hx hw ⊢
  have := dist_triangle w (c i) x
  rw [dist_comm x] at hx
  linarith

theorem measurable_hit {Ω : Type} [MeasurableSpace Ω] {A : Ω → Set ℂ}
    (hA : Measurable[_, hittingSigma] A) (c : Fin N → ℂ) (r : ℝ) (I : Finset (Fin N)) :
    MeasurableSet {ω | hit c r (A ω) = I} := by
  have h1 : ∀ i, MeasurableSet {ω | Disjoint (A ω) (ball (c i) (2 * r) ∩ H)} := fun i =>
    hA (measurableSet_avoid (isOpen_ball.inter QuantumZipper.isOpen_H) inter_subset_right)
  have e : {ω | hit c r (A ω) = I} = ⋂ i, {ω | (i ∈ I ↔
      ¬ Disjoint (A ω) (ball (c i) (2 * r) ∩ H))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro rfl i; exact mem_hit
    · exact fun h => Finset.ext fun i => mem_hit.trans (h i).symm
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ I
  · simp only [hi, true_iff]; exact (h1 i).compl
  · simp only [hi, false_iff, not_not]; exact h1 i

end CriticalFK.P1142
