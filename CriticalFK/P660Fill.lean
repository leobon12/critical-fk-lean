import CriticalFK.P660FanGood

/-! P660: the closed cells of the fan fill the disk: every open set which meets the disk contains a whole closed cell. The children of a cell are
dense in it (`StepGeometry`), every jump has a rank, and the cells are small (`S48.FanMesh`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem larger_finite {v : CornerPath} (ht : v.1 < ⊤) {n : ℕ} (hn : (jumpEnumeration v n).isSome) : {m | jumpSize v n < jumpSize v m}.Finite := by
  have hpos := jump_pos hn
  have hs : ∀ m ∈ {m | jumpSize v n < jumpSize v m}, (jumpEnumeration v m).isSome := by
    intro m hm; by_contra hs; have := jump_zero hs
    exact absurd (hpos.trans (show _ < _ from hm)) (by rw [this]; exact lt_irrefl _)
  refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hpos).subset ?_) (f := fun m => (jumpEnumeration v m).getD (0, .left)) ?_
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

/-- Every jump has a rank. -/
theorem bySize_onto {v : CornerPath} (ht : v.1 < ⊤)
    (h1 : ∀ n m, (jumpEnumeration v n).isSome → (jumpEnumeration v m).isSome → jumpSize v n = jumpSize v m → n = m)
    {n : ℕ} (hn : (jumpEnumeration v n).isSome) : ∃ i, bySize v i = n := by
  refine ⟨{m | jumpSize v n < jumpSize v m}.ncard, ?_⟩
  have he : ∃ n', (jumpEnumeration v n').isSome ∧ {m | jumpSize v n' < jumpSize v m}.Finite ∧
      {m | jumpSize v n' < jumpSize v m}.ncard = {m | jumpSize v n < jumpSize v m}.ncard := ⟨n, hn, larger_finite ht hn, rfl⟩
  unfold bySize
  rw [dite_eq_left he]
  obtain ⟨a1, a2, a3⟩ := he.choose_spec
  refine h1 _ _ a1 hn ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : {m | jumpSize v n < jumpSize v m} ⊂ {m | jumpSize v he.choose < jumpSize v m} :=
      ⟨fun m hm => h.trans (show _ < _ from hm), fun h2 => lt_irrefl _ (show jumpSize v n < jumpSize v n from h2 h)⟩
    exact absurd a3 (ncard_lt_ncard this a2).ne'
  · have : {m | jumpSize v he.choose < jumpSize v m} ⊂ {m | jumpSize v n < jumpSize v m} :=
      ⟨fun m hm => (show jumpSize v n < jumpSize v he.choose from h).trans (show _ < _ from hm),
        fun h2 => lt_irrefl _ (show jumpSize v he.choose < jumpSize v he.choose from h2 h)⟩
    exact absurd a3 (ncard_lt_ncard this (larger_finite ht hn)).ne

/-- Every jump of every node has a rank. -/
def Onto (Φ : FanSpace T Z) (z : Z) : Prop := ∀ a n, (jumpEnumeration (Φ.path z a) n).isSome → ∃ i, bySize (Φ.path z a) i = n

theorem onto_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Onto Φ z := by
  have h1 : ∀ᵐ ω ∂T.law, ∀ n, (jumpEnumeration (T.path ω) n).isSome → ∃ i, bySize (T.path ω) i = n := by
    have h2 := rankSet_ae
    rw [← (P488.path_law h.1).map_eq] at h2
    filter_upwards [h.1.2.2.2.2.2.2.2, ae_of_ae_map h.1.2.2.1.aemeasurable h2] with ω h3 h4 n hn
    exact bySize_onto (show CornerRegular (T.path ω) from h3.2.2.1.1).2.1 h4.1 hn
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le h1)

/-- In every generation there is a cell which reaches into a given open set. -/
theorem dense_cells {Φ : FanSpace T Z} {z : Z} (hz : ∀ a, GoodStep T (Φ.node z a)) (ho : Onto Φ z) :
    ∀ (d : ℕ) (b : List ℕ) (V : Set ℂ), IsOpen V → (V ∩ ball 0 1).Nonempty →
      ∃ a : List ℕ, a.length = d ∧ ∃ w ∈ ball (0 : ℂ) 1, Φ.viewFrom z b a w ∈ V
  | 0, b, V, _, ⟨w, h1, h2⟩ => ⟨[], rfl, w, h2, h1⟩
  | d + 1, b, V, hV, ⟨w, h1, h2⟩ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, g1, -, -, -, g2, -⟩ := (hz b).1
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (g2 (ball_subset_closedBall h2)) V hV h1
    obtain ⟨n, hn, u, hu, rfl⟩ := mem_iUnion₂.1 hp'
    have hn : ((T.step (Φ.node z b)).piece n).isSome := hn
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
    have hj : (jumpEnumeration (Φ.path z b) n).isSome := by
      by_contra hj
      rw [Option.not_isSome_iff_eq_none] at hj
      have : (T.step (Φ.node z b)).piece n = none := by unfold StepData.piece; rw [show jumpEnumeration (T.step (Φ.node z b)).path n = none from hj]
      rw [this] at hn; exact absurd hn (by simp)
    obtain ⟨i, hi⟩ := ho b n hj
    have hopen := (g1 n c hc).2.2.1.1.continuousOn.isOpen_inter_preimage isOpen_ball hV
    obtain ⟨a, h3, x, hx, h4⟩ := dense_cells hz ho d (b ++ [i]) _ hopen ⟨u, ⟨hu, hp⟩, hu⟩
    refine ⟨i :: a, by simp [h3], x, hx, ?_⟩
    change T.map (Φ.node z b) (bySize (Φ.path z b) i) (Φ.viewFrom z (b ++ [i]) a x) ∈ V
    rw [hi]; exact h4.2

/-- **Every open set which meets the image of the closed disc contains a whole closed cell.** -/
theorem cell_inside {Φ : FanSpace T Z} {z : Z} (hz : ∀ a, GoodStep T (Φ.node z a)) (ho : Onto Φ z)
    (hm : ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view z a '' Metric.closedBall 0 1)}.Finite) (E : ST3.Sphere ≃ₜ ST3.Sphere) {U : Set ST3.Sphere}
    (hU : IsOpen U) (h : (U ∩ range (shutOf E)).Nonempty) :
    ∃ a, closure (S08.closureExtension (shutOf E) '' (Φ.view z a '' closedBall 0 1)) ⊆ U := by
  have hc : Continuous fun w : ℂ => E (OnePoint.some w) := E.continuous.comp OnePoint.continuous_coe
  obtain ⟨_, h1, w, rfl⟩ := h
  have h2 : ((fun w : ℂ => E (OnePoint.some w)) ⁻¹' U ∩ ball 0 1).Nonempty := by
    have h3 : w.1 ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact w.2
    exact mem_closure_iff.1 h3 _ (hU.preimage hc) h1
  obtain ⟨z₀, h3, h4⟩ := h2
  obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 (hU.preimage hc) z₀ h3
  obtain ⟨N, hN⟩ := ((hm (δ / 3) (by positivity)).image List.length).bddAbove
  obtain ⟨a, h6, x, hx, h7⟩ := dense_cells hz ho (N + 1) [] (ball z₀ (δ / 3)) isOpen_ball ⟨z₀, mem_ball_self (by positivity), h4⟩
  have h8 : Metric.diam (Φ.view z a '' closedBall 0 1) < δ / 3 := by
    by_contra h8
    have := hN ⟨a, not_lt.1 h8, rfl⟩
    omega
  have hmaps : MapsTo (Φ.view z a) (closedBall 0 1) (closedBall 0 1) := by
    exact view_maps hz a []
  have h9 : Φ.view z a '' closedBall 0 1 ⊆ closedBall z₀ (2 * δ / 3) := by
    rintro _ ⟨p, hp, rfl⟩
    have g1 := dist_le_diam_of_mem (isBounded_closedBall.subset hmaps.image_subset) (mem_image_of_mem (Φ.view z a) hp)
      (mem_image_of_mem (Φ.view z a) (ball_subset_closedBall hx))
    have g2 : dist (Φ.view z a x) z₀ < δ / 3 := h7
    rw [mem_closedBall]
    linarith [dist_triangle (Φ.view z a p) (Φ.view z a x) z₀]
  refine ⟨a, (closure_minimal ?_ ((isCompact_closedBall z₀ (2 * δ / 3)).image hc).isClosed).trans ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', rfl⟩ := hp
    rw [shutOf_ext E (hmaps hp')]
    exact ⟨_, h9 (mem_image_of_mem _ hp'), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h5 (closedBall_subset_ball (by linarith) hp)

end CriticalFK.P660
#print axioms CriticalFK.P660.onto_ae
#print axioms CriticalFK.P660.cell_inside
