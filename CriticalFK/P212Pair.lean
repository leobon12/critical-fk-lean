import CriticalFK.P112Cut
import IGBlueprint.Lib.N11_4RbaTop

/-! P212: found sets of finitely many lines, abstract part. If the found sets are pairwise separated
off a common part, a piece left by all of them is a piece left by one of them. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
namespace CriticalFK.P212

/-- `R` and `S` share `a`; off the other one each of them lies in its own piece of the disk without `a`. -/
structure Apart (R S a V W : Set ℂ) : Prop where
  left : a ⊆ R
  right : a ⊆ S
  disj : Disjoint V W
  keepV : ∀ C : Set ℂ, IsPreconnected C → C ⊆ D \ a → (C ∩ V).Nonempty → C ⊆ V
  keepW : ∀ C : Set ℂ, IsPreconnected C → C ⊆ D \ a → (C ∩ W).Nonempty → C ⊆ W
  inV : (R ∩ D) \ S ⊆ V
  inW : (S ∩ D) \ R ⊆ W

/-- The piece of `z` off `R`. -/
def piece (R : Set ℂ) (z : ℂ) : Set ℂ := connectedComponentIn (D \ R) z

theorem piece_sub (R : Set ℂ) (z : ℂ) : piece R z ⊆ D \ R := connectedComponentIn_subset _ _
theorem piece_conn (R : Set ℂ) (z : ℂ) : IsPreconnected (piece R z) := isPreconnected_connectedComponentIn

theorem piece_max {R C : Set ℂ} {z : ℂ} (hC : IsPreconnected C) (hz : z ∈ C) (h : C ⊆ D \ R) : C ⊆ piece R z :=
  hC.subset_connectedComponentIn hz h

theorem Apart.beat {R S a V W : Set ℂ} (h : Apart R S a V W) {z : ℂ} (hz : z ∈ D) (hR : z ∉ R) (hS : z ∉ S) :
    Disjoint (piece S z) R ∨ Disjoint (piece R z) S := by
  by_contra hc
  push Not at hc
  obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.1 hc.1
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 hc.2
  have h1 := h.keepV _ (piece_conn S z) (fun w hw => ⟨(piece_sub _ _ hw).1, fun k => (piece_sub _ _ hw).2 (h.right k)⟩)
    ⟨u, hu, h.inV ⟨⟨hu', (piece_sub _ _ hu).1⟩, (piece_sub _ _ hu).2⟩⟩
  have h2 := h.keepW _ (piece_conn R z) (fun w hw => ⟨(piece_sub _ _ hw).1, fun k => (piece_sub _ _ hw).2 (h.left k)⟩)
    ⟨v, hv, h.inW ⟨⟨hv', (piece_sub _ _ hv).1⟩, (piece_sub _ _ hv).2⟩⟩
  exact disjoint_left.1 h.disj (h1 (mem_connectedComponentIn ⟨hz, hS⟩)) (h2 (mem_connectedComponentIn ⟨hz, hR⟩))

/-- One of finitely many found sets already cuts out the piece. -/
theorem one_of {R : ℕ → Set ℂ} (h : ∀ i j, i ≠ j → ∃ a V W, Apart (R i) (R j) a V W) {z : ℂ} (hz : z ∈ D) :
    ∀ N : ℕ, 0 < N → (∀ j < N, z ∉ R j) → ∃ j < N, ∀ i < N, piece (R j) z ⊆ piece (R i) z := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact fun _ => ⟨0, one_pos, fun i hi => by rw [Nat.lt_one_iff.1 hi]⟩
  | succ N hN ih =>
    intro hR
    obtain ⟨j, hj, hm⟩ := ih fun j hj => hR j (hj.trans N.lt_succ_self)
    obtain ⟨a, V, W, hA⟩ := h j N hj.ne
    have hzj := hR j (hj.trans N.lt_succ_self)
    have hzN := hR N N.lt_succ_self
    have sub : ∀ {S T : Set ℂ}, z ∉ S → Disjoint (piece S z) T → piece S z ⊆ piece T z := fun {S T} hS hd =>
      piece_max (piece_conn _ _) (mem_connectedComponentIn ⟨hz, hS⟩) fun w hw =>
        ⟨(piece_sub _ _ hw).1, disjoint_left.1 hd hw⟩
    rcases hA.beat hz hzj hzN with k | k
    · have k1 := sub hzN k
      refine ⟨N, N.lt_succ_self, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact k1.trans (hm i hi)
      · exact Subset.rfl
    · have k1 := sub hzj k
      refine ⟨j, hj.trans N.lt_succ_self, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hm i hi
      · exact k1

/-- The piece of finitely many found sets is the piece of one of them. -/
theorem piece_one {R : ℕ → Set ℂ} (h : ∀ i j, i ≠ j → ∃ a V W, Apart (R i) (R j) a V W) {z : ℂ} (hz : z ∈ D)
    {N : ℕ} (hN : 0 < N) (hR : ∀ j < N, z ∉ R j) :
    ∃ j < N, piece (R j) z = piece (⋃ i ∈ Finset.range N, R i) z := by
  obtain ⟨j, hj, hm⟩ := one_of h hz N hN hR
  refine ⟨j, hj, Subset.antisymm ?_ ?_⟩
  · refine piece_max (piece_conn _ _) (mem_connectedComponentIn ⟨hz, hR j hj⟩) fun w hw => ⟨(piece_sub _ _ hw).1, ?_⟩
    simp only [mem_iUnion, not_exists]
    exact fun i hi hwi => (piece_sub _ _ (hm i (Finset.mem_range.1 hi) hw)).2 hwi
  · refine connectedComponentIn_mono _ (sdiff_subset_sdiff_right ?_)
    exact subset_iUnion₂_of_subset j (Finset.mem_range.2 hj) Subset.rfl

/-- **Janiszewski in the plane.** -/
theorem jan_plane {A B P Q : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hAB : IsPreconnected (A ∩ B))
    (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPA : Disjoint P A) (hQB : Disjoint Q B) {a b : ℂ}
    (h1 : a ∈ P) (h2 : b ∈ P) (h3 : a ∈ Q) (h4 : b ∈ Q) (hD : frontier D ⊆ A) (haD : a ∈ D) :
    ∃ E : Set ℂ, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ E ⊆ D \ (A ∪ B) := by
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hi : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  have ho : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  obtain ⟨E, hE, haE, hbE, hdis⟩ := IGBlueprint.Lib.N11_4Rba.jan_join (hA.image hc).isClosed (hB.image hc).isClosed
    (by rw [← image_inter hi]; exact hAB.image _ hc.continuousOn) (hP.image _ hc.continuousOn) (hQ.image _ hc.continuousOn)
    ((disjoint_image_iff hi).2 hPA) ((disjoint_image_iff hi).2 hQB) (mem_image_of_mem pt h1) (mem_image_of_mem pt h2)
    (mem_image_of_mem pt h3) (mem_image_of_mem pt h4)
  have hoD : IsOpen (pt '' D) := ho.isOpenMap _ isOpen_ball
  have hfr : frontier (pt '' D) = pt '' frontier D := by
    have hK : IsCompact (closure D) := (isBounded_ball : Bornology.IsBounded D).isCompact_closure
    have hcl : closure (pt '' D) = pt '' closure D :=
      (closure_minimal (image_mono subset_closure) (hK.image hc).isClosed).antisymm (image_closure_subset_closure_image hc)
    have hfD : frontier D = closure D \ D := (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).frontier_eq
    rw [hoD.frontier_eq, hcl, ← image_sdiff hi, hfD]
  have hED : E ⊆ pt '' D := by
    intro e he
    by_contra hn
    have hne : (E ∩ frontier (pt '' D)).Nonempty := by
      by_contra hc'
      have hs : E ⊆ pt '' D ∪ (closure (pt '' D))ᶜ := fun x hx => by
        by_cases hx1 : x ∈ pt '' D
        · exact Or.inl hx1
        · exact Or.inr fun hcl => hc' ⟨x, hx, hcl, by rwa [hoD.interior_eq]⟩
      obtain ⟨w, -, hw1, hw2⟩ := hE _ _ hoD isClosed_closure.isOpen_compl hs ⟨_, haE, mem_image_of_mem _ haD⟩
        ⟨e, he, (hs he).resolve_left hn⟩
      exact hw2 (subset_closure hw1)
    obtain ⟨w, hw, hw'⟩ := hne
    rw [hfr] at hw'
    exact disjoint_left.1 hdis hw (Or.inl (image_mono hD hw'))
  refine ⟨pt ⁻¹' E, IsPreconnected.preimage_of_isOpenMap hE hi ho.isOpenMap (hED.trans (image_subset_range _ _)), haE, hbE, fun w hw => ?_⟩
  obtain ⟨v, hv, e⟩ := hED hw
  refine ⟨hi e ▸ hv, ?_⟩
  rintro (k | k)
  · exact disjoint_left.1 hdis hw (Or.inl (mem_image_of_mem _ k))
  · exact disjoint_left.1 hdis hw (Or.inr (mem_image_of_mem _ k))

end CriticalFK.P212
