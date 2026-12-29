import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Interval.Set.Disjoint

/-! Elementary topology used in the proof on paper p. 101, second paragraph.
These special cases are proved below. The component theorem uses the paper's
alternative closed-disk parametrization argument. A boundary encounter alone
is not asserted to be a passage, and no universal inradius is claimed. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P221

/-- Paper p. 101, the interior-ball alternative: a connected open ball
meeting a domain either meets its boundary or is contained in that domain. -/
def BoundaryBallDichotomy : Prop :=
  ∀ (D : Set ℂ) (z : ℂ) (r : ℝ),
    (ball z r ∩ D).Nonempty →
      (ball z r ∩ frontier D).Nonempty ∨ ball z r ⊆ D

theorem BoundaryBallDichotomy_of : BoundaryBallDichotomy := by
  intro D z r hD
  by_cases hb : (ball z r ∩ frontier D).Nonempty
  · exact Or.inl hb
  right
  have hc : ball z r ⊆ interior D ∪ interior Dᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hf
    exact hb ⟨x, hx, hf⟩
  have hdis : Disjoint (interior D) (interior Dᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases (convex_ball z r).isPreconnected.subset_or_subset
      isOpen_interior isOpen_interior hdis hc with hi | ho
  · exact hi.trans interior_subset
  · obtain ⟨x, hx, hxD⟩ := hD
    exact False.elim (interior_subset (ho hx) hxD)

/-- A positive separation in a compact set bounds the number of pieces.
This is also the packing argument for the interior-ball alternative. -/
theorem finite_separated {X : Type*} [PseudoMetricSpace X]
    {K S : Set X} (hK : IsCompact K) (hSK : S ⊆ K)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : S.Pairwise fun x y => δ ≤ dist x y) : S.Finite := by
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (δ / 2) (half_pos hδ)
  have hlocal : ∀ y, (S ∩ ball y (δ / 2)).Finite := by
    intro y
    apply Set.Subsingleton.finite
    intro x hx z hz
    by_contra hne
    have hlow := hsep hx.1 hz.1 hne
    have hhigh : dist x z < δ := by
      have ht := dist_triangle x y z
      have hx' : dist x y < δ / 2 := hx.2
      have hz' : dist y z < δ / 2 := by simpa [dist_comm] using hz.2
      linarith
    exact (not_lt_of_ge hlow) hhigh
  apply (hT.biUnion (fun y _ => hlocal y)).subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov (hSK hx))
  exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩

/-- Paper p. 101, Jordan continuity argument. Distinct parameter intervals
with disjoint interiors and a fixed positive endpoint displacement are finite.
Continuity suffices; injectivity of the Jordan chart is not needed here. -/
def FiniteBoundaryTraversals : Prop :=
  ∀ (f : ℝ → ℂ), ContinuousOn f (Icc 0 1) →
    ∀ ε : ℝ, 0 < ε → ∀ I : Set (ℝ × ℝ),
      (∀ p ∈ I, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ε ≤ dist (f p.1) (f p.2)) →
      I.PairwiseDisjoint (fun p => Ioo p.1 p.2) → I.Finite

theorem FiniteBoundaryTraversals_of : FiniteBoundaryTraversals := by
  intro f hf ε hε I hI hdis
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  have hlen : ∀ p ∈ I, δ ≤ p.2 - p.1 := by
    intro p hp
    have H := hI p hp
    by_contra hh
    have hsmall : dist p.1 p.2 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr H.2.1.le)]
      linarith
    exact (not_lt_of_ge H.2.2.2)
      (hmod p.1 ⟨H.1, H.2.1.le.trans H.2.2.1⟩
        p.2 ⟨H.1.trans H.2.1.le, H.2.2.1⟩ hsmall)
  have hsep : I.Pairwise fun p q => δ ≤ dist p.1 q.1 := by
    intro p hp q hq hpq
    have hd := Set.Ioo_disjoint_Ioo.mp (hdis hp hq hpq)
    have hlp := hlen p hp
    have hlq := hlen q hq
    rcases le_total p.1 q.1 with h | h
    · rw [max_eq_right h, min_le_iff] at hd
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      rcases hd with hd | hd
      · linarith
      · linarith [(hI q hq).2.1]
    · rw [max_eq_left h, min_le_iff] at hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      rcases hd with hd | hd
      · linarith [(hI p hp).2.1]
      · linarith
  have himage : (Prod.fst '' I).Finite := by
    refine finite_separated (K := Icc (0 : ℝ) 1) isCompact_Icc ?_ hδ ?_
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨(hI p hp).1, (hI p hp).2.1.le.trans (hI p hp).2.2.1⟩
    · rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩ hne
      exact hsep hp hq (fun he => hne (congrArg Prod.fst he))
  apply himage.of_finite_image
  intro p hp q hq he
  by_contra hne
  have hh : δ ≤ dist p.1 q.1 := hsep hp hq hne
  rw [he, dist_self] at hh
  exact (not_le_of_gt hδ) hh

/-- Finitely many connected patches give finitely many ambient components
meeting the covered set. The patches need not be entire components. -/
theorem finite_components_from_patches (A B : Set ℂ) {T : Set ℂ}
    (hT : T.Finite) (P : ℂ → Set ℂ)
    (hcov : A ∩ B ⊆ ⋃ i ∈ T, P i)
    (hP : ∀ i ∈ T, IsPreconnected (P i) ∧ P i ⊆ A) :
    (connectedComponentIn A '' (A ∩ B)).Finite := by
  have hlocal : ∀ i ∈ T, (connectedComponentIn A '' P i).Finite := by
    intro i hi
    apply Set.Subsingleton.finite
    rintro C ⟨x, hx, rfl⟩ D ⟨y, hy, rfl⟩
    exact connectedComponentIn_eq
      ((hP i hi).1.subset_connectedComponentIn hx (hP i hi).2 hy)
  apply (hT.biUnion hlocal).subset
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion₂.mpr ⟨i, hi, x, hxi, rfl⟩

/-- Paper p. 101, second proof paragraph, closed-disk parametrization route.
There are finitely many components of a parametrized open disk cut by the
outer ball which meet the smaller closed ball. This controls thin passages
without asserting a uniform inradius. A closed Jordan chart is a special
case; only continuity on the closed parameter disk is needed. -/
def FiniteBufferedComponents : Prop :=
  ∀ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) →
    ∀ z : ℂ, ∀ r R : ℝ, r < R →
      let A := (f '' ball 0 1) ∩ ball z R
      (connectedComponentIn A '' (A ∩ closedBall z r)).Finite

theorem FiniteBufferedComponents_of : FiniteBufferedComponents := by
  intro f hf z r R hrR
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf)
      (R - r) (sub_pos.mpr hrR)
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded (δ / 3) (by positivity)
  let Q : ℂ → Set ℂ := fun i => ball 0 1 ∩ ball i (δ / 3)
  let S : Set ℂ := {i ∈ T | ∃ y ∈ Q i, f y ∈ closedBall z r}
  let A := (f '' ball 0 1) ∩ ball z R
  have hS : S.Finite := hT.subset (fun _ hi => hi.1)
  apply finite_components_from_patches A (closedBall z r) hS (fun i => f '' Q i)
  · rintro x ⟨⟨⟨y, hy, rfl⟩, _⟩, hfy⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov (ball_subset_closedBall hy))
    exact mem_iUnion₂.mpr ⟨i, ⟨hi, y, ⟨hy, hyi⟩, hfy⟩, y, ⟨hy, hyi⟩, rfl⟩
  · intro i hi
    obtain ⟨y, hy, hfy⟩ := hi.2
    have hQ : Q i ⊆ closedBall 0 1 := fun _ hx => ball_subset_closedBall hx.1
    refine ⟨((convex_ball (0 : ℂ) 1).inter (convex_ball i (δ / 3))).isPreconnected.image
      f (hf.mono hQ), ?_⟩
    rintro x ⟨v, hv, rfl⟩
    refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
    have hdist : dist v y < δ := by
      have hv' : dist v i < δ / 3 := hv.2
      have hy' : dist i y < δ / 3 := by simpa [dist_comm] using hy.2
      have ht := dist_triangle v i y
      linarith
    have hsmall := hmod v (hQ hv) y (hQ hy) hdist
    have hyz : dist (f y) z ≤ r := hfy
    have ht := dist_triangle (f v) (f y) z
    change dist (f v) z < R
    linarith

end CriticalFK.P221
