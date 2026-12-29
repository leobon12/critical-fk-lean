import CriticalFK.P12Sequences
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ZeroAtInfty

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

lemma seq_dist_apply_le (f g : Seq W) (n : ℕ) : dist (f n) (g n) ≤ dist f g :=
  BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) n

lemma representation_dist_le {m n : Config W} {f g : Seq W}
    (R : Representation m f) (S : Representation n g) : dist m n ≤ dist f g := by
  let δ := dist f g
  let M : Matching m.mult n.mult :=
    { rel := fun i j => R.index i = S.index j ∧ dist i.val.1 j.val.1 ≤ δ
      right_unique := fun h₁ h₂ => S.injective (h₁.1.symm.trans h₂.1)
      left_unique := fun h₁ h₂ => R.injective (h₁.1.trans h₂.1.symm) }
  apply Config.dist_le dist_nonneg
  refine ⟨M, fun i j hij => hij.2, ?_, ?_⟩
  · intro i hi
    have hd := seq_dist_apply_le f g (R.index i)
    rw [R.value] at hd
    obtain ⟨b, hb, hd'⟩ := Pointed.close_some W i.val.1 _ hd hi
    obtain ⟨j, hj, hjb⟩ := S.some_at hb
    exact ⟨j, hj.symm, by change dist i.val.1 j.val.1 ≤ δ; rw [hjb]; exact hd'⟩
  · intro j hj
    have hd := seq_dist_apply_le g f (S.index j)
    rw [dist_comm g f, S.value] at hd
    obtain ⟨a, ha, hd'⟩ := Pointed.close_some W j.val.1 _ hd hj
    obtain ⟨i, hi, hia⟩ := R.some_at ha
    exact ⟨i, hi, by change dist i.val.1 j.val.1 ≤ δ; rw [hia, dist_comm]; exact hd'⟩

lemma decode_lipschitz : LipschitzWith 1 (decode : Seq W → Config W) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  exact (representation_dist_le (decodeRep f) (decodeRep g)).trans_eq (by simp)

def seqExtend (f : Seq W) : C(OnePoint ℕ, Pointed W) :=
  ⟨fun n => n.elim 0 f, by
    rw [OnePoint.continuous_iff]
    constructor
    · simpa only [OnePoint.elim_infty, OnePoint.elim_some, coclosedCompact_eq_cocompact]
        using zero_at_infty f
    · exact continuous_of_discreteTopology⟩

lemma seqExtend_isometry : Isometry (seqExtend : Seq W → C(OnePoint ℕ, Pointed W)) := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    induction x using OnePoint.rec with
    | infty => exact dist_nonneg
    | coe n => exact seq_dist_apply_le f g n
  · change dist f.toBCF g.toBCF ≤ dist (seqExtend f) (seqExtend g)
    apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro n
    exact ContinuousMap.dist_apply_le_dist (f := seqExtend f) (g := seqExtend g) (n : OnePoint ℕ)

lemma seq_secondCountable [SecondCountableTopology α] (a₀ : α) (ha₀ : W.w a₀ = 0) :
    SecondCountableTopology (Seq W) := by
  letI := Pointed.secondCountable W a₀ ha₀
  haveI : FirstCountableTopology (OnePoint ℕ) := ⟨fun x => by
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      infer_instance
    | coe n => rw [OnePoint.nhds_coe_eq]; infer_instance⟩
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  exact seqExtend_isometry.isEmbedding.secondCountableTopology

lemma config_secondCountable [SecondCountableTopology α] (a₀ : α) (ha₀ : W.w a₀ = 0) :
    SecondCountableTopology (Config W) := by
  letI := seq_secondCountable a₀ ha₀
  haveI : TopologicalSpace.SeparableSpace (Config W) :=
    decode_surjective.denseRange.separableSpace decode_lipschitz.continuous
  infer_instance

end CriticalFK.P12
