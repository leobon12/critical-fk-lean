import CriticalFK.P658Contracts
import CriticalFK.P660Law
import CriticalFK.P184Charts

/-! P910: almost every limit fan is regular. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem size_pos {Φ : FanSpace T Z} {z : Z} (h : ∀ a, P660.GoodStep T (Φ.node z a)) : ∀ a b, 0 < Φ.sizeFrom z b a
  | [], _ => one_pos
  | i :: a, b => mul_pos (P660.jump_pos ((h b).2.2 i)) (size_pos h a (b ++ [i]))

theorem regular_turn {y : LoopDisk} (h : RegularDisk y) (u : ℝ) : RegularDisk (turn u y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, h2, h3, h4, h5, h6⟩
  have h7 : y.1.2 ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using h1
  have h8 := P184.label_mem y.length h7 u
  simpa [S04.boundaryCircle, turn, LoopDisk.label] using h8

theorem above_finite {v : CornerPath} (ht : v.1 < ⊤) {n : ℕ} (hn : (jumpEnumeration v n).isSome) :
    {m | jumpSize v n < jumpSize v m}.Finite := by
  have hpos := P660.jump_pos hn
  have hs : ∀ m ∈ {m | jumpSize v n < jumpSize v m}, (jumpEnumeration v m).isSome := fun m hm => by
    by_contra hs
    have h0 := P660.jump_zero hs
    have h1 : jumpSize v n < jumpSize v m := hm
    linarith
  refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hpos).subset ?_) (f := fun m => (jumpEnumeration v m).getD (0, .left)) ?_
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
    simp only [hj, Option.getD_some]
    refine ⟨hJ.1, ?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne]; exact hJ.2.1.le
    · rw [← P660.jumpSize_eq hj]; exact le_of_lt hm
  · intro m hm m' hm' he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hs m' hm')
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact (P142.isJumpEnumeration.2 v).2 m m' j hj hj'

theorem bySize_rank {v : CornerPath} (ht : v.1 < ⊤) (h : v ∈ P660.RankSet) (i : ℕ) :
    (jumpEnumeration v (bySize v i)).isSome ∧ {m | jumpSize v (bySize v i) < jumpSize v m}.ncard = i := by
  have h2 : {n | (jumpEnumeration v n).isSome}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨n, hn, hs⟩ := h.2 (N + 1)
    have : n ≤ N := hN hs
    omega
  obtain ⟨n, hn, hr⟩ := P660.rank_exists (fun n hn m hm he => h.1 n m hn hm he) h2
    (fun n hn m hm => by rw [P660.jump_zero hn]; exact P660.jump_pos hm) (fun n hn => above_finite ht hn) i
  have he : ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧
      {m | jumpSize v n < jumpSize v m}.ncard = i := ⟨n, hn, above_finite ht hn, hr⟩
  unfold bySize
  rw [dite_eq_left he]
  exact ⟨he.choose_spec.1, he.choose_spec.2.2⟩

theorem rank_unique {v : CornerPath} (ht : v.1 < ⊤) (hv : v ∈ P660.RankSet) {n m : ℕ} (hn : (jumpEnumeration v n).isSome)
    (hm : (jumpEnumeration v m).isSome)
    (h : {l | jumpSize v n < jumpSize v l}.ncard = {l | jumpSize v m < jumpSize v l}.ncard) : n = m := by
  have key : ∀ {n m : ℕ}, (jumpEnumeration v n).isSome →
      {l | jumpSize v n < jumpSize v l}.ncard = {l | jumpSize v m < jumpSize v l}.ncard → ¬ jumpSize v n < jumpSize v m := by
    intro n m hn h hlt
    have h1 : {l | jumpSize v m < jumpSize v l} ⊂ {l | jumpSize v n < jumpSize v l} :=
      (ssubset_iff_of_subset fun l (hl : _ < _) => hlt.trans hl).2 ⟨m, hlt, fun h' => lt_irrefl (jumpSize v m) h'⟩
    exact absurd h (ncard_lt_ncard h1 (above_finite ht hn)).ne'
  exact hv.1 n m hn hm (le_antisymm (not_lt.1 (key hm h.symm)) (not_lt.1 (key hn h)))

theorem bySize_spec {v : CornerPath} (ht : v.1 < ⊤) (h : v ∈ P660.RankSet) :
    Function.Injective (bySize v) ∧ (∀ i, (jumpEnumeration v (bySize v i)).isSome) ∧
      ∀ j, (jumpEnumeration v j).isSome → ∃ i, bySize v i = j := by
  refine ⟨fun i j e => ?_, fun i => (bySize_rank ht h i).1, fun j hj => ⟨{l | jumpSize v j < jumpSize v l}.ncard, ?_⟩⟩
  · rw [← (bySize_rank ht h i).2, ← (bySize_rank ht h j).2, e]
  · exact rank_unique ht h (bySize_rank ht h _).1 hj (bySize_rank ht h _).2

theorem ranks_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, Φ.path z a ∈ P660.RankSet := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law h.1).map_eq] at h1
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))

theorem marks_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a j, 0 < Φ.marks z a j ∧ Φ.marks z a j < 1 := by
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hu : IsProbabilityMeasure unitLaw := P660.unit_prob h1
  have h5 : Φ.law.map Φ.marks = Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw := by
    have e := congrArg (Measure.map Prod.snd) h4
    have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
    rw [Measure.map_map measurable_snd hm] at e
    refine e.trans ?_
    change Measure.snd _ = _
    rw [Measure.snd_prod]
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun j => ?_
  have h6 : Φ.law.map (fun z => Φ.marks z a j) = I01.seedLaw := by
    have e := congrArg (Measure.map fun m : List ℕ → ℕ → ℝ => m a j) h5
    rw [Measure.map_map (by fun_prop) h3] at e
    refine e.trans ?_
    rw [show (fun m : List ℕ → ℕ → ℝ => m a j) = (fun u : ℕ → ℝ => u j) ∘ fun m => m a from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have h7 : ∀ᵐ u ∂I01.seedLaw, 0 < u ∧ u < 1 := by
    unfold I01.seedLaw
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu h0
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩
  rw [← h6] at h7
  exact ae_of_ae_map (((measurable_pi_apply j).comp ((measurable_pi_apply a).comp h3)).aemeasurable) h7

/-- Almost every limit fan is regular. -/
def FanRegular : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ᵐ z ∂Φ.law, Regular Φ z

theorem FanRegular_of : FanRegular := by
  intro Ω Z _ _ _ _ T Φ h
  filter_upwards [P660.fan_good h, ranks_ae h, marks_ae h, h.2.2.2.2.2.2.2.1] with z h1 h2 h3 h4
  have hd (a) : RegularDisk (T.disk (Φ.node z a)) := (h1 a).1.1
  refine ⟨fun a => (h1 a).1, h4, fun a => ?_, fun a => size_pos h1 a [], h3, fun a => ?_⟩
  · unfold FanSpace.rooted
    split_ifs
    · exact regular_turn (hd a) _
    · exact hd a
  · exact bySize_spec (h1 a).1.2.2.1.1.2.1 (h2 a)

#print axioms FanRegular_of
end CriticalFK.P910
