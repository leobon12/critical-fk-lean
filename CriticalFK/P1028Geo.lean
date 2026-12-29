import CriticalFK.P987Tree
import CriticalFK.P611Loop
import CriticalFK.P209Sides

/-! P1028, deterministic part: a simple loop is not in the closures of two disjoint chart regions; `Seen` for simple
disjoint collections is a statement about traces; the loops of `L u` lie in closed first-layer cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1028
open CriticalFK.P25 CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)

/-! ## Regions of charts -/

theorem img_V {f : SphereMap} (hf : Gd f) : f '' half = pt '' V f := by
  show f '' (pt '' H) = pt '' (localCoord f '' H)
  rw [image_image, image_image]
  exact image_congr fun z hz => (hf.coe hz).2

theorem img_open {f : SphereMap} (hf : Gd f) : IsOpen (f '' half) := by
  rw [img_V hf]; exact OnePoint.isOpenMap_coe _ hf.V_open

theorem img_ne (f : SphereMap) : (f '' half).Nonempty := ⟨_, _, ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩, rfl⟩

theorem img_cl {f : SphereMap} (hf : Gd f) : closure (f '' half) = f '' closure half := image_cl hf.cont subset_closure

theorem half_open : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

/-- The image of the boundary of the half-plane is a simple loop. -/
theorem exists_rim {f : SphereMap} (hf : Gd f) : ∃ E : Loop, E.IsSimple ∧ E.trace = f '' frontier half := by
  obtain ⟨E, ⟨η, rfl, hi⟩, ht⟩ := P611.exists_edge
  rw [ST3.trace_loopOf] at ht
  have hm : ∀ t, η t ∈ closure half := fun t => frontier_subset_closure (ht ▸ mem_range_self t)
  let ζ : ST3.ParametrizedLoop := ⟨fun t => f (η t), hf.cont.comp_continuous η.continuous hm⟩
  refine ⟨ST3.loopOf ζ, ⟨ζ, rfl, fun s t e => hi (hf.inj (hm s) (hm t) e)⟩, ?_⟩
  rw [ST3.trace_loopOf, ← ht]
  exact range_comp f η

/-- A simple loop in the closure of a chart region which misses the region is its whole boundary. -/
theorem trace_rim {f : SphereMap} (hf : Gd f) {ℓ : Loop} (hs : ℓ.IsSimple) (h : ℓ.trace ⊆ closure (f '' half))
    (hd : Disjoint (f '' half) ℓ.trace) : closure (f '' half) = f '' half ∪ ℓ.trace := by
  obtain ⟨E, hE, ht⟩ := exists_rim hf
  have hc : closure (half : Set Sph) = half ∪ frontier half := closure_eq_self_union_frontier _
  have hsub : ℓ.trace ⊆ E.trace := fun x hx => by
    have h1 := h hx
    rw [img_cl hf, hc, image_union] at h1
    exact ht ▸ h1.resolve_left fun h2 => disjoint_left.1 hd h2 hx
  have hI : (pt Complex.I : Sph) ∈ half := ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩
  have hx : f (pt Complex.I) ∉ E.trace := by
    rw [ht]
    rintro ⟨y, hy, e⟩
    have e' := hf.inj (frontier_subset_closure hy) (subset_closure hI) e
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 half_open) hy (e' ▸ hI)
  rw [P209.trace_eq_of_subset hs hE hx hsub, ht, img_cl hf, hc, image_union]

theorem low_not : (pt (-Complex.I) : Sph) ∉ closure half := by
  intro h
  rcases Lib.N53_1Fin.closure_half_cases h with ⟨z, hz, e⟩ | h | ⟨r, h⟩
  · have := OnePoint.coe_injective e
    subst this
    have h1 : 0 < (-Complex.I).im := hz
    simp at h1
    linarith
  · exact OnePoint.coe_ne_infty _ h
  · have h1 : -Complex.I = (r : ℂ) := OnePoint.coe_injective h
    have h2 := congrArg Complex.im h1
    simp at h2

/-- **Two disjoint chart regions have no simple loop in both closures.** -/
theorem no_common {f g : SphereMap} (hf : Gd f) (hg : Gd g) (hd : Disjoint (V f) (V g)) {ℓ : Loop} (hs : ℓ.IsSimple)
    (h1 : ℓ.trace ⊆ closure (f '' half)) (h2 : ℓ.trace ⊆ closure (g '' half)) : False := by
  have hd' : Disjoint (f '' half) (g '' half) := by
    rw [img_V hf, img_V hg]; exact (disjoint_image_iff OnePoint.coe_injective).2 hd
  have hA := trace_rim hf hs h1 ((hd'.closure_right (img_open hf)).mono_right h2)
  have hB := trace_rim hg hs h2 ((hd'.symm.closure_right (img_open hg)).mono_right h1)
  have hcl : ∀ {f : SphereMap}, Gd f → closure (f '' half) ⊆ closure half := fun {f} hf => by
    rw [img_cl hf]; exact hf.maps_cl.image_subset
  have hx : (pt (-Complex.I) : Sph) ∉ ℓ.trace := fun h => low_not (hcl hf (h1 h))
  obtain ⟨P, Q, hT⟩ := P209.exists_twoSides hs hx
  have key : ∀ {f : SphereMap}, Gd f → closure (f '' half) = f '' half ∪ ℓ.trace → ∀ S : Set Sph, IsConnected S → S ⊆ ℓ.traceᶜ →
      (S ∩ f '' half).Nonempty → S ⊆ f '' half := fun {f} hf hc S hS hSd hne =>
    hS.isPreconnected.subset_of_closure_inter_subset (img_open hf) hne fun y hy => by
      have h3 := hy.1
      rw [hc] at h3
      exact h3.resolve_right (hSd hy.2)
  have hP : P ⊆ ℓ.traceᶜ := hT.union ▸ subset_union_left
  have hQ : Q ⊆ ℓ.traceᶜ := hT.union ▸ subset_union_right
  have meet : ∀ {f : SphereMap}, Disjoint (f '' half) ℓ.trace → (P ∩ f '' half).Nonempty ∨ (Q ∩ f '' half).Nonempty := fun {f} hf => by
    obtain ⟨y, hy⟩ := img_ne f
    have h3 : y ∈ P ∪ Q := hT.union ▸ fun h => disjoint_left.1 hf hy h
    exact h3.imp (fun h => ⟨y, h, hy⟩) fun h => ⟨y, h, hy⟩
  have m1 := meet ((hd'.closure_right (img_open hf)).mono_right h2)
  have m2 := meet ((hd'.symm.closure_right (img_open hg)).mono_right h1)
  have fin : ∀ S T : Set Sph, S.Nonempty → S ⊆ f '' half → S ⊆ g '' half → False := fun S _ ⟨y, hy⟩ a b =>
    disjoint_left.1 hd' (a hy) (b hy)
  have hall : P ∪ Q ⊆ closure half := by
    have cA := subset_closure.trans (hcl hf)
    have cB := subset_closure.trans (hcl hg)
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact (fin P P hT.connA.nonempty (key hf hA P hT.connA hP m1) (key hg hB P hT.connA hP m2)).elim
    · exact union_subset ((key hf hA P hT.connA hP m1).trans cA) ((key hg hB Q hT.connB hQ m2).trans cB)
    · exact union_subset ((key hg hB P hT.connA hP m2).trans cB) ((key hf hA Q hT.connB hQ m1).trans cA)
    · exact (fin Q Q hT.connB.nonempty (key hf hA Q hT.connB hQ m1) (key hg hB Q hT.connB hQ m2)).elim
  exact low_not (hall (hT.union ▸ hx))

/-! ## `Seen` from traces -/

theorem trace_ne {ℓ : Loop} (h : ℓ.IsSimple) : ℓ.trace.Nonempty := by
  obtain ⟨η, rfl, -⟩ := h
  rw [ST3.trace_loopOf]; exact range_nonempty _

theorem occ_eq {Γ : LoopCollection} (h : Γ.IsSimpleDisjoint) {i j : Occurrence Γ}
    (e : (occurrenceLoop i).trace = (occurrenceLoop j).trace) : i = j := by
  by_contra hne
  obtain ⟨x, hx⟩ := trace_ne (h.1 i)
  exact disjoint_left.1 (h.2 i j hne) hx (e ▸ hx)

/-- For simple disjoint collections `Seen` compares the sets of traces. -/
theorem seen_of {f : SphereMap} (hf : Gd f) {Γ Δ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) (hΔ : Δ.IsSimpleDisjoint)
    (h0 : ∀ j : Occurrence Δ, (occurrenceLoop j).trace ⊆ closure half)
    (h1 : ∀ j : Occurrence Δ, ∃ i : Occurrence Γ, (occurrenceLoop i).trace = f '' (occurrenceLoop j).trace)
    (h2 : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ closure (f '' half) →
      ∃ j : Occurrence Δ, (occurrenceLoop i).trace = f '' (occurrenceLoop j).trace) : Seen f Γ Δ := by
  choose c hc using h1
  let F : Occurrence Δ → {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ closure (f '' half)} := fun j =>
    ⟨c j, by rw [hc, img_cl hf]; exact image_mono (h0 j)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro j j' e
      have e1 : c j = c j' := congrArg Subtype.val e
      refine occ_eq hΔ ((hf.inj.image_eq_image_iff (h0 j) (h0 j')).1 ?_)
      rw [← hc, ← hc, e1]
    · intro i
      obtain ⟨j, hj⟩ := h2 i.1 i.2
      exact ⟨j, Subtype.ext (occ_eq hΓ ((hc j).trans hj.symm))⟩
  exact ⟨Equiv.ofBijective F hF, fun j => ⟨hΔ.1 j, h0 j, hc j⟩⟩

/-! ## Loops are in closed first-layer cells -/

theorem T_img {D : Set ℂ} (hD : D ⊆ points dWin) : TT' '' (pt '' D) = pt '' (S44.toHalf '' D) := by
  rw [image_image, image_image]
  exact image_congr fun z hz => T_pt (P88.mem_disk.1 (hD hz))

/-- Every loop is in the closure of a cell of the first layer. -/
def Cov (u : HField) : Prop := ∀ i : Occurrence (L u), ∃ n, S10.CellIndex dWin (S44.loopLayer u) n ∧
  (occurrenceLoop i).trace ⊆ closure (pt '' (S44.toHalf '' points (S10.cell dWin (S44.loopLayer u) n)))

theorem ae_cov (h : S43.U6_1a) : ∀ᵐ u ∂P460.zeroLaw, Cov u := by
  filter_upwards [nst_read h, L_raw h] with u h1 e
  unfold Cov
  rw [e]
  intro i
  obtain ⟨j, hj⟩ := loop_of_map i
  obtain ⟨b, hb⟩ := (P38.s43_readout_iff.1 h1.1).1
  obtain ⟨⟨s, hs, ha⟩, rfl⟩ := b.surjective j
  obtain rfl | ⟨r, n, rfl⟩ := List.eq_nil_or_concat' s
  · exact absurd rfl hs
  have hn : S10.CellIndex dWin (S44.loopLayer u) n :=
    (P38.activeNode_singleton dWin 0 (Dk u) n).1 ((P38.activeNode_append dWin 0 (Dk u) r [n]).1 ha).1
  refine ⟨n, hn, ?_⟩
  have hsub : points (P38.nodeState dWin 0 (Dk u) (r ++ [n])).1 ⊆ points (S10.cell dWin (S44.loopLayer u) n) := by
    rw [P38.nodeState_append]
    refine (P38.node_domain_subset_root _ _ _ r).trans ?_
    rw [P38.nodeState_singleton]; exact subset_rfl
  have hin : points (S10.cell dWin (S44.loopLayer u) n) ⊆ points dWin := by
    have := P38.node_domain_subset_root dWin 0 (Dk u) [n]
    rw [P38.nodeState_singleton] at this; exact this
  rw [show (occurrenceLoop i).trace = _ from congrArg _ hj, P38.loop_map_trace, ← T_img hin, ← TT'.image_closure, hb]
  exact image_mono (frontier_subset_closure.trans (closure_mono (image_mono hsub)))

end CriticalFK.P1028
