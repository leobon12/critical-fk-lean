import CriticalFK.P660Law
import CriticalFK.P492SplitArea

/-! P913: at almost every sample of a fan every node has regular geometry, and `bySize` numbers exactly the jumps. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P913
open S48 S07 P660

/-- Only finitely many jumps are larger than a given one. -/
theorem larger_finite {v : CornerPath} (ht : v.1 < ⊤) {n : ℕ} (hn : (jumpEnumeration v n).isSome) :
    {m | jumpSize v n < jumpSize v m}.Finite := by
  have hpos := jump_pos hn
  have hs : ∀ m ∈ {m | jumpSize v n < jumpSize v m}, (jumpEnumeration v m).isSome := by
    intro m hm
    by_contra hs
    have h0 := jump_zero hs
    have h1 : jumpSize v n < jumpSize v m := hm
    linarith
  refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hpos).subset ?_)
    (f := fun m => (jumpEnumeration v m).getD (0, .left)) ?_
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
    simp only [hj, Option.getD_some]
    refine ⟨hJ.1, ?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne]; exact hJ.2.1.le
    · rw [← jumpSize_eq hj]; exact le_of_lt hm
  · intro m hm m' hm' he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hs m' hm')
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact (P142.isJumpEnumeration.2 v).2 m m' j hj hj'

/-- `bySize` is a bijection of the ranks onto the numbers of the jumps. -/
def Numbered (v : CornerPath) : Prop :=
  Function.Injective (bySize v) ∧ ∀ n, (jumpEnumeration v n).isSome ↔ ∃ i, bySize v i = n

theorem numbered_of {v : CornerPath} (ht : v.1 < ⊤)
    (h1 : ∀ n m, (jumpEnumeration v n).isSome → (jumpEnumeration v m).isSome → jumpSize v n = jumpSize v m → n = m)
    (h2 : {n | (jumpEnumeration v n).isSome}.Infinite) : Numbered v := by
  have hall : AllRanks v := allRanks_of ht (fun n hn m hm he => h1 n m hn hm he) h2
  have hex : ∀ i, ∃ n, (jumpEnumeration v n).isSome ∧ {m | jumpSize v n < jumpSize v m}.Finite ∧
      {m | jumpSize v n < jumpSize v m}.ncard = i := fun i => by
    obtain ⟨n, hn, hr⟩ := rank_exists (f := jumpSize v) (fun n hn m hm he => h1 n m hn hm he) h2
      (fun n hn m hm => by rw [jump_zero hn]; exact jump_pos hm) (fun n hn => larger_finite ht hn) i
    exact ⟨n, hn, larger_finite ht hn, hr⟩
  have hrank : ∀ i, {m | jumpSize v (bySize v i) < jumpSize v m}.ncard = i := fun i => by
    have h := (hex i).choose_spec.2.2
    unfold bySize
    rw [dite_eq_left (hex i)]
    exact h
  refine ⟨fun i j hij => by rw [← hrank i, ← hrank j, hij], fun n => ⟨fun hn => ?_, ?_⟩⟩
  · refine ⟨{m | jumpSize v n < jumpSize v m}.ncard, ?_⟩
    generalize hi : {m | jumpSize v n < jumpSize v m}.ncard = i
    have hb := hall i
    have hr := hrank i
    apply h1 _ _ hb hn
    rcases lt_trichotomy (jumpSize v (bySize v i)) (jumpSize v n) with h | h | h
    · exfalso
      have : {m | jumpSize v n < jumpSize v m}.ncard < {m | jumpSize v (bySize v i) < jumpSize v m}.ncard :=
        ncard_lt_ncard ⟨fun m hm => h.trans hm, fun hs => (lt_irrefl _ : ¬ jumpSize v n < jumpSize v n) (hs h)⟩ (larger_finite ht hb)
      omega
    · exact h
    · exfalso
      have : {m | jumpSize v (bySize v i) < jumpSize v m}.ncard < {m | jumpSize v n < jumpSize v m}.ncard :=
        ncard_lt_ncard ⟨fun m hm => h.trans hm, fun hs => (lt_irrefl _ : ¬ jumpSize v (bySize v i) < jumpSize v (bySize v i)) (hs h)⟩ (larger_finite ht hn)
      omega
  · rintro ⟨i, rfl⟩
    exact hall i

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is used at every node of a fan. -/
def NodeGood (T : TreeSpace Ω) (ω : Ω) : Prop :=
  GoodStep T ω ∧ P492.Her T 1 ω ∧ Numbered (T.path ω)

theorem nodeGood_ae (hT : IsDiskTree T) : ∀ᵐ ω ∂T.law, NodeGood T ω := by
  have h1 := rankSet_ae
  rw [← (P488.path_law hT).map_eq] at h1
  filter_upwards [goodStep_ae hT, P492.ae_her hT 1, ae_of_ae_map hT.2.2.1.aemeasurable h1] with ω h2 h3 h4
  refine ⟨h2, h3, numbered_of (h2.1.2.2.1.1).2.1 h4.1 fun hf => ?_⟩
  obtain ⟨N, hN⟩ := hf.bddAbove
  obtain ⟨n, h5, h6⟩ := h4.2 (N + 1)
  exact absurd (hN h6) (by omega)

/-- A sample of the fan which is good at every node. -/
def SampleGood (Φ : FanSpace T Z) (z : Z) : Prop :=
  (∀ a, NodeGood T (Φ.node z a)) ∧ ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i

theorem sampleGood_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, SampleGood Φ z := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, NodeGood T (Φ.node z a) := by
    rw [ae_all_iff]; intro a
    exact ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le (nodeGood_ae h.1))
  filter_upwards [h1, h.2.2.2.2.2.2.2.1] with z h2 h3
  exact ⟨h2, h3⟩

#print axioms sampleGood_ae
end CriticalFK.P913
