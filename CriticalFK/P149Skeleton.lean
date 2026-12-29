import CriticalFK.S07DefsTopology
import Mathlib.Topology.MetricSpace.Bounded

/-! The closed auxiliary carrier used on p.60. The null-family condition is
used as stated: only finitely many large disks, with no local-finiteness
assumption at the diameter. -/

noncomputable section
open Set Topology Metric
open scoped Classical
namespace CriticalFK.P149
open S07

/-- Small compact pieces attached to a closed set have no new accumulation
points away from that set. Empty pieces are allowed. -/
theorem isClosed_union_attached
    {X ι : Type*} [MetricSpace X] (B : Set X) (hB : IsClosed B)
    (D : ι → Set X) (hD : ∀ i, IsCompact (D i))
    (hmeet : ∀ i, (D i).Nonempty → (D i ∩ B).Nonempty)
    (hnull : ∀ ε > 0, {i | ε ≤ diam (D i)}.Finite) :
    IsClosed (B ∪ ⋃ i, D i) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hxB : x ∈ Bᶜ := fun h => hx (Or.inl h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x hxB
  let J : Set ι := {i | ε / 2 ≤ diam (D i)}
  have hJ : J.Finite := hnull _ (half_pos hε)
  let A : Set X := B ∪ ⋃ i ∈ J, D i
  have hA : IsClosed A := hB.union
    (hJ.isCompact_biUnion (fun i _ => hD i)).isClosed
  have hsub : A ⊆ B ∪ ⋃ i, D i := by
    rintro y (hy | hy)
    · exact Or.inl hy
    · obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hy
      exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨Aᶜ ∩ ball x (ε / 2), ?_,
    hA.isOpen_compl.inter isOpen_ball,
    ⟨fun h => hx (hsub h), mem_ball_self (half_pos hε)⟩⟩
  rintro y ⟨hyA, hyx⟩ (hyB | hyD)
  · exact hyA (Or.inl hyB)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hyD
    have hsmall : diam (D i) < ε / 2 := by
      by_contra h
      exact hyA (Or.inr (mem_iUnion₂.mpr ⟨i, le_of_not_gt h, hi⟩))
    obtain ⟨p, hpD, hpB⟩ := hmeet i ⟨y, hi⟩
    have hpy : dist p y < ε / 2 :=
      (dist_le_diam_of_mem (hD i).isBounded hpD hi).trans_lt hsmall
    have hpx : p ∈ ball x ε := by
      have hyx' : dist y x < ε / 2 := hyx
      have := dist_triangle p y x
      exact show dist p x < ε by linarith
    exact hball hpx hpB

theorem tangentDisk_isCompact (v : CornerPath) (A : AuxiliaryModel v) (n : ℕ) :
    IsCompact (tangentDisk v A n) := by
  unfold tangentDisk
  split_ifs
  · exact isCompact_closedBall _ _
  · exact isCompact_empty

theorem tangentDisk_meets_diameter {v : CornerPath} {A : AuxiliaryModel v}
    (h : TangentConfiguration v A) (n : ℕ) (hn : (tangentDisk v A n).Nonempty) :
    (tangentDisk v A n ∩ diameterPoint v '' Icc 0 v.1.toNNReal).Nonempty := by
  cases he : jumpEnumeration v n with
  | none => simp [tangentDisk, he] at hn
  | some j => rw [(h.1 n j he).2.2]; exact singleton_nonempty _

theorem tangentDisk_null {v : CornerPath} {A : AuxiliaryModel v}
    (h : TangentConfiguration v A) :
    ∀ ε > 0, {n | ε ≤ diam (tangentDisk v A n)}.Finite := by
  intro ε hε
  refine (h.2.2 (ε / 2) (half_pos hε)).subset ?_
  intro n hn
  change ε ≤ diam (tangentDisk v A n) at hn
  cases he : jumpEnumeration v n with
  | none => simp [tangentDisk, he, not_le.mpr hε] at hn
  | some j =>
    have hr := (h.1 n j he).1
    have hd : diam (tangentDisk v A n) ≤ 2 * A.radius n := by
      simpa [tangentDisk, he] using
        (Metric.diam_closedBall (x := tangentCenter v A n) hr.le)
    exact ⟨by linarith, by simp [he]⟩

theorem diameter_isCompact (v : CornerPath) :
    IsCompact (diameterPoint v '' Icc 0 v.1.toNNReal) := by
  apply isCompact_Icc.image
  unfold diameterPoint
  fun_prop

/-- Closedness includes accumulation at the source and target, and does not
require the radius sequence to be monotone or the enumeration to be ordered. -/
theorem auxiliarySkeleton_isClosed {v : CornerPath} {A : AuxiliaryModel v}
    (h : TangentConfiguration v A) : IsClosed (auxiliarySkeleton v A) := by
  have hd := isClosed_union_attached _ (diameter_isCompact v).isClosed
    (tangentDisk v A) (tangentDisk_isCompact v A)
    (tangentDisk_meets_diameter h) (tangentDisk_null h)
  have hp : IsClosed ((ball (0 : ℂ) 1)ᶜ ∪
      diameterPoint v '' Icc 0 v.1.toNNReal ∪ ⋃ n, tangentDisk v A n) := by
    rw [union_assoc]
    exact isOpen_ball.isClosed_compl.union hd
  apply (OnePoint.isClosed_iff_of_mem (by
    exact Or.inl (mem_singleton _))).mpr
  have he : OnePoint.some ⁻¹' auxiliarySkeleton v A =
      (ball (0 : ℂ) 1)ᶜ ∪ diameterPoint v '' Icc 0 v.1.toNNReal ∪
        ⋃ n, tangentDisk v A n := by
    ext z
    constructor
    · rintro (hz | ⟨y, hy, he⟩)
      · exact (OnePoint.coe_ne_infty z hz).elim
      · exact OnePoint.coe_injective he ▸ hy
    · intro hz
      exact Or.inr ⟨z, hz, rfl⟩
  rwa [he]

/-- Every quotient point has a representative on the closed carrier. This
uses exactly the last clause of the Moore decomposition specification. -/
theorem auxiliarySkeleton_surjects {v : CornerPath} {A : AuxiliaryModel v}
    (h : MooreDecomposition v A) :
    auxiliaryProjection v A '' auxiliarySkeleton v A = univ := by
  apply eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨y, hxy, hy⟩ := (h.2 x).2.2.2.2
    exact ⟨y, hy, Quotient.sound ((auxiliarySetoid v A).symm hxy)⟩

end CriticalFK.P149
