import CriticalFK.P61BoundaryBasic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.PartitionOfUnity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma finite_bump_sum_le {J : Type*} [Fintype J] {N : ℕ}
    (col : J → Fin N) (f : J → C(ℝ, ℝ))
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1)
    (hd : ∀ i j, i ≠ j → col i = col j → Disjoint (tsupport (f i)) (tsupport (f j)))
    (x : ℝ) : ∑ j, f j x ≤ (N : ℝ) := by
  let s := Finset.univ.filter (fun j => f j x ≠ 0)
  have hc : s.card ≤ N := by
    simpa using Finset.card_le_card_of_injOn col
      (t := (Finset.univ : Finset (Fin N))) (by simp [Set.MapsTo]) (by
        intro i hi j hj he
        by_contra hij
        exact Set.disjoint_left.mp (hd i j hij he)
          (subset_closure (Finset.mem_filter.mp hi).2)
          (subset_closure (Finset.mem_filter.mp hj).2))
  calc
    ∑ j, f j x = ∑ j ∈ s, f j x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simpa [s] using hj
    _ ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hf1 j x)
    _ ≤ (N : ℝ) := by simpa using (Nat.cast_le.mpr hc : (s.card : ℝ) ≤ N)

/-- A bounded-overlap family of arbitrarily small tests, uniformly detecting every point. -/
lemma small_test_cover {N : ℕ} {τ : ℝ} (hτ : 1 < τ)
    (hN : IsEmpty (Besicovitch.SatelliteConfig ℝ N τ))
    {L K : Set ℝ} (hL : IsCompact L) {ρ : ℝ} (hρ : 0 < ρ)
    (hLK : ∀ x ∈ L, closedBall x ρ ⊆ K) :
    ∃ m : ℕ, ∃ f : Fin m → C(ℝ, ℝ),
      (∀ j, NonnegTest K (f j)) ∧ (∀ x, ∑ j, f j x ≤ 1) ∧
      (∀ j, ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j), ‖x-y‖ ≤ 2*ρ) ∧
      ∀ x ∈ L, ∃ j, f j x = 1 / ((N : ℝ) + 1) := by
  let q : Besicovitch.BallPackage L ℝ :=
    ⟨Subtype.val, fun _ => ρ, fun _ => hρ, ρ, fun _ => le_rfl⟩
  obtain ⟨s, hsd, hsc⟩ := Besicovitch.exist_disjoint_covering_families hτ hN q
  let I := {p : Fin N × L // p.2 ∈ s p.1}
  let c : I → ℝ := fun i => i.1.2.1
  have hc : L ⊆ ⋃ i : I, ball (c i) ρ := by
    intro x hx
    have hx' := hsc (show x ∈ range q.c from ⟨⟨x, hx⟩, rfl⟩)
    simp only [mem_iUnion] at hx' ⊢
    obtain ⟨i, y, hy, hxy⟩ := hx'
    exact ⟨⟨(i, y), hy⟩, hxy⟩
  obtain ⟨a, ha⟩ := hL.elim_finite_subcover (fun i : I => ball (c i) ρ)
    (fun _ => isOpen_ball) hc
  have ha' : L ⊆ ⋃ i : a, ball (c i) ρ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ha hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨f, hfs⟩ := BumpCovering.exists_isSubordinate_of_locallyFinite hL.isClosed
    (fun i : a => ball (c i) ρ) (fun _ => isOpen_ball) (locallyFinite_of_finite _) ha'
  have hfd : ∀ i j : a, i ≠ j → i.1.1.1 = j.1.1.1 →
      Disjoint (tsupport (f i)) (tsupport (f j)) := by
    intro i j hij he
    have hy : i.1.1.2 ≠ j.1.1.2 := by
      intro h
      exact hij (Subtype.ext (Subtype.ext (Prod.ext he h)))
    exact (hsd i.1.1.1 i.1.2 (by simpa [← he] using j.1.2) hy).mono
      ((hfs i).trans ball_subset_closedBall) ((hfs j).trans ball_subset_closedBall)
  let e := Fintype.equivFin a
  let g : Fin (Fintype.card a) → C(ℝ, ℝ) :=
    fun j => ((1 / ((N : ℝ) + 1)) : ℝ) • f (e.symm j)
  have hp : 0 < (1 / ((N : ℝ) + 1)) := by positivity
  have hs j : tsupport (g j) ⊆ tsupport (f (e.symm j)) := tsupport_mul_subset_right
  refine ⟨Fintype.card a, g, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨(hs j).trans ((hfs _).trans (ball_subset_closedBall.trans (hLK _ (e.symm j).1.1.2.2))), ?_⟩
    intro x
    exact mul_nonneg hp.le (f.nonneg _ _)
  · intro x
    have hb := finite_bump_sum_le (fun i : a => i.1.1.1) f f.nonneg f.le_one hfd x
    have he : (∑ j : Fin (Fintype.card a), f (e.symm j) x) = ∑ i : a, f i x :=
      e.symm.sum_comp (fun i => f i x)
    change (∑ j, (1 / ((N : ℝ) + 1)) * f (e.symm j) x) ≤ 1
    rw [← Finset.mul_sum, he]
    calc
      _ ≤ (1 / ((N : ℝ) + 1)) * (N : ℝ) := mul_le_mul_of_nonneg_left hb hp.le
      _ ≤ 1 := by rw [one_div, inv_mul_le_one₀ (by positivity)]; linarith
  · intro j x hx y hy
    have hx' := ball_subset_closedBall (hfs _ (hs j hx))
    have hy' := ball_subset_closedBall (hfs _ (hs j hy))
    simpa only [dist_eq_norm, two_mul] using (dist_triangle x (c (e.symm j)) y).trans
      (add_le_add hx' (by simpa [dist_comm] using hy'))
  · intro x hx
    obtain ⟨i, hi⟩ := f.eventuallyEq_one' x hx
    refine ⟨e i, ?_⟩
    change (1 / ((N : ℝ) + 1)) * f (e.symm (e i)) x = _
    have hi' : f i x = 1 := hi.self_of_nhds
    rw [e.symm_apply_apply, hi']
    exact mul_one _

end CriticalFK.P61.Boundary
