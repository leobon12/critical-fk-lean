import CriticalFK.P660Track
import CriticalFK.P662
import CriticalFK.P488Ends
import CriticalFK.P488Space
import CriticalFK.P488Jumps
import CriticalFK.P183Contour

/-! P660: at almost every sample of a tree every rank of the jumps is taken, and the path is as the inherited windows need it. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S07

/-- An injective real function on an infinite set of numbers, with finitely many values above each value, takes every rank. -/
theorem rank_exists {f : ℕ → ℝ} {I : Set ℕ} (hi : InjOn f I) (hI : I.Infinite) (h0 : ∀ n ∉ I, ∀ m ∈ I, f n < f m)
    (hf : ∀ n ∈ I, {m | f n < f m}.Finite) (i : ℕ) : ∃ n ∈ I, {m | f n < f m}.ncard = i := by
  have step : ∀ A : Finset ℕ, (A : Set ℕ) ⊆ I → ∃ n ∈ I, n ∉ A ∧ ∀ m ∈ I, m ∉ A → f m ≤ f n := by
    intro A hA
    obtain ⟨n0, h1, h2⟩ := (hI.sdiff A.finite_toSet).nonempty
    let B : Set ℕ := {m | m ∈ I ∧ m ∉ A ∧ f n0 ≤ f m}
    have hB : B.Finite := by
      refine ((hf n0 h1).union (finite_singleton n0)).subset fun m hm => ?_
      rcases hm.2.2.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (hi hm.1 h1 h.symm)
    obtain ⟨n, hn, hmax⟩ := hB.exists_maximalFor f B ⟨n0, h1, h2, le_rfl⟩
    refine ⟨n, hn.1, hn.2.1, fun m hm hmA => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (hmax (j := m) ⟨hm, hmA, hn.2.2.trans hlt.le⟩ hlt.le) (not_le.2 hlt)
  have key : ∀ i : ℕ, ∃ A : Finset ℕ, (A : Set ℕ) ⊆ I ∧ A.card = i ∧ ∀ n ∈ A, ∀ m ∈ I, m ∉ A → f m < f n := by
    intro i
    induction i with
    | zero => exact ⟨∅, by simp, rfl, by simp⟩
    | succ i ih =>
      obtain ⟨A, h1, h2, h3⟩ := ih
      obtain ⟨n, hn, hnA, hm⟩ := step A h1
      refine ⟨insert n A, ?_, by rw [Finset.card_insert_of_notMem hnA, h2], ?_⟩
      · intro m hm'
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hm') with rfl | h
        · exact hn
        · exact h1 h
      · intro k hk m hmI hmA
        rw [Finset.mem_insert, not_or] at hmA
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact (hm m hmI hmA.2).lt_of_ne fun h => hmA.1 (hi hmI hn h)
        · exact h3 k hk m hmI hmA.2
  obtain ⟨A, h1, h2, h3⟩ := key i
  obtain ⟨n, hn, hnA, hm⟩ := step A h1
  refine ⟨n, hn, ?_⟩
  have : {m | f n < f m} = (A : Set ℕ) := by
    ext m
    constructor
    · intro hlt
      by_contra hmA
      by_cases hmI : m ∈ I
      · exact absurd (hm m hmI hmA) (not_le.2 hlt)
      · exact lt_asymm hlt (h0 m hmI n hn)
    · intro hmA; exact h3 m hmA n hn hnA
  rw [this, Set.ncard_coe_finset, h2]

/-- Every rank is the rank of a jump. -/
def AllRanks (v : CornerPath) : Prop := ∀ i, (jumpEnumeration v (bySize v i)).isSome

theorem jump_pos {v : CornerPath} {n : ℕ} (h : (jumpEnumeration v n).isSome) : 0 < jumpSize v n := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
  rw [jumpSize_eq hj]
  exact abs_pos.2 (((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩).2.2

theorem jump_zero {v : CornerPath} {n : ℕ} (h : ¬ (jumpEnumeration v n).isSome) : jumpSize v n = 0 := by
  rw [Option.not_isSome_iff_eq_none] at h
  simp [jumpSize, h]

theorem allRanks_of {v : CornerPath} (ht : v.1 < ⊤) (h1 : InjOn (jumpSize v) {n | (jumpEnumeration v n).isSome})
    (h2 : {n | (jumpEnumeration v n).isSome}.Infinite) : AllRanks v := by
  have hf : ∀ n ∈ {n | (jumpEnumeration v n).isSome}, {m | jumpSize v n < jumpSize v m}.Finite := by
    intro n hn
    have hpos := jump_pos hn
    refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hpos).subset ?_) (f := fun m => (jumpEnumeration v m).getD (0, .left)) ?_
    · rintro _ ⟨m, hm, rfl⟩
      have hs : (jumpEnumeration v m).isSome := by
        by_contra hs; have := jump_zero hs; exact absurd (hpos.trans (show _ < _ from hm)) (by rw [this]; exact lt_irrefl _)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
      have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
      simp only [hj, Option.getD_some]
      refine ⟨hJ.1, ?_, ?_⟩
      · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne]; exact hJ.2.1.le
      · rw [← jumpSize_eq hj]; exact le_of_lt hm
    · intro m hm m' hm' he
      have hs : ∀ m ∈ {m | jumpSize v n < jumpSize v m}, (jumpEnumeration v m).isSome := by
        intro m hm; by_contra hs; have := jump_zero hs
        exact absurd (hpos.trans (show _ < _ from hm)) (by rw [this]; exact lt_irrefl _)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hs m' hm')
      simp only [hj, hj', Option.getD_some] at he
      subst he
      exact (P142.isJumpEnumeration.2 v).2 m m' j hj hj'
  intro i
  obtain ⟨n, hn, hr⟩ := rank_exists h1 h2 (fun n hn m hm => by rw [jump_zero hn]; exact jump_pos hm) hf i
  have he : ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧
      {m | jumpSize v n < jumpSize v m}.ncard = i := ⟨n, hn, hf n hn, hr⟩
  unfold bySize
  rw [dite_eq_left he]
  exact he.choose_spec.1

/-- The two facts of FanJumpSizes as a measurable set. -/
def RankSet : Set CornerPath :=
  {v | ∀ n m, (jumpEnumeration v n).isSome → (jumpEnumeration v m).isSome → jumpSize v n = jumpSize v m → n = m} ∩
    {v | ∀ N, ∃ n, N ≤ n ∧ (jumpEnumeration v n).isSome}

theorem measurableSet_rankSet : MeasurableSet RankSet := by
  have hs (n : ℕ) : MeasurableSet {v : CornerPath | (jumpEnumeration v n).isSome} := by
    have : {v : CornerPath | (jumpEnumeration v n).isSome} = (fun v => (P142.code (jumpEnumeration v n)).1) ⁻¹' {1} := by
      ext v; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, P142.code]; split_ifs <;> simp_all
    rw [this]; exact (P142.measurable_code n).fst (measurableSet_singleton 1)
  refine MeasurableSet.inter ?_ ?_
  · have : {v : CornerPath | ∀ n m, (jumpEnumeration v n).isSome → (jumpEnumeration v m).isSome → jumpSize v n = jumpSize v m → n = m} =
        ⋂ n : ℕ, ⋂ m : ℕ, ⋂ _ : n ≠ m,
          ({v | (jumpEnumeration v n).isSome} ∩ ({v | (jumpEnumeration v m).isSome} ∩ {v | jumpSize v n = jumpSize v m}))ᶜ := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
      exact ⟨fun h n m hn hh => hn (h n m hh.1 hh.2.1 hh.2.2), fun h n m h1 h2 h3 => by
        by_contra hn; exact h n m hn ⟨h1, h2, h3⟩⟩
    rw [this]
    exact .iInter fun n => .iInter fun m => .iInter fun _ =>
      ((hs n).inter ((hs m).inter (measurableSet_eq_fun (P156.measurable_jumpSize n) (P156.measurable_jumpSize m)))).compl
  · have : {v : CornerPath | ∀ N, ∃ n, N ≤ n ∧ (jumpEnumeration v n).isSome} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n, {v | (jumpEnumeration v n).isSome} := by
      ext v; simp
    rw [this]
    exact .iInter fun N => .iUnion fun n => .iUnion fun _ => hs n

theorem rankSet_ae : ∀ᵐ v ∂uniformSplitLaw 1, v ∈ RankSet := by
  have h : uniformSplitLaw 1 RankSetᶜ = 0 := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [uniformSplitLaw, Measure.bind_apply measurableSet_rankSet.compl hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    have h1 : RankSet ∈ ae (cornerLaw (1 * u, 1 * (1 - u))) := by
      filter_upwards [P662.FanJumpSizes_of _ hz] with v hv
      refine ⟨fun n m hn hm he => hv.1 hn hm he, fun N => ?_⟩
      obtain ⟨n, hn, hN⟩ := hv.2.exists_gt N
      exact ⟨n, hN.le, hn⟩
    exact mem_ae_iff.1 h1
  exact mem_ae_iff.2 h

theorem pathGood_of {v : CornerPath} (h : CornerRegular v) : PathGood v := by
  refine ⟨fun a t => P183.sidePath_nonneg h a t, fun n j hj a => ?_⟩
  have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
  have : (𝓝[<] j.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hJ.1⟩
  refine ge_of_tendsto ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim j.1) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P183.sidePath_nonneg h a r⟩ ⟨s, hs, rfl⟩

/-- What holds at almost every sample of the tree. -/
def GoodStep {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) : Prop :=
  StepGeometry (T.step ω) ∧ PathGood (T.path ω) ∧ AllRanks (T.path ω)

theorem goodStep_ae {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T) : ∀ᵐ ω ∂T.law, GoodStep T ω := by
  have h1 := rankSet_ae
  rw [← (P488.path_law hT).map_eq] at h1
  filter_upwards [hT.2.2.2.2.2.2.2, ae_of_ae_map hT.2.2.1.aemeasurable h1] with ω h2 h3
  have hc : CornerRegular (T.path ω) := h2.2.2.1.1
  refine ⟨h2, pathGood_of hc, allRanks_of hc.2.1 (fun n hn m hm he => h3.1 n m hn hm he) fun hf => ?_⟩
  obtain ⟨N, hN⟩ := hf.bddAbove
  obtain ⟨n, h4, h5⟩ := h3.2 (N + 1)
  exact absurd (hN h5) (by omega)

end CriticalFK.P660
#print axioms CriticalFK.P660.goodStep_ae
