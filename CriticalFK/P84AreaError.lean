import CriticalFK.P84Region
import CriticalFK.P84Area
import CriticalFK.P70Units

/-! The blue side of a loop against the volume of its blue filling. -/
noncomputable section
open Set Topology MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P84
open ST1 S03

variable {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2} {A B bl : Flag n → Prop}

abbrev cornerAt (M : Decorated n) (u : Flag n) (i : Fin 3) : FlagSphere M.1.val :=
  flagInclusion M.1.val u (triangleCorner i)

theorem inclusion_side (M : Decorated n) (u : Flag n) (i : Fin 3) (p : Triangle)
    (h : barycentric p i = 0) :
    flagInclusion M.1.val (across M.1.val i u) p = flagInclusion M.1.val u p :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, h, rfl⟩)).symm

theorem vertex_one (M : Decorated n) (u : Flag n) :
    cornerAt M (across M.1.val 1 u) 0 = cornerAt M u 0 :=
  inclusion_side M u 1 _ (by simp [barycentric, triangleCorner])
theorem vertex_two (M : Decorated n) (u : Flag n) :
    cornerAt M (across M.1.val 2 u) 0 = cornerAt M u 0 :=
  inclusion_side M u 2 _ (by simp [barycentric, triangleCorner])
theorem edge_zero (M : Decorated n) (u : Flag n) :
    cornerAt M (across M.1.val 0 u) 1 = cornerAt M u 1 :=
  inclusion_side M u 0 _ (by simp [barycentric, triangleCorner])

theorem lower_preconnected : IsPreconnected {p : Triangle | p.val.2 < 1/3} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {p : Triangle | p.val.2 < 1/3}) = triangleSet ∩ {p : ℝ × ℝ | p.2 < 1/3} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨p, h1⟩, h2, rfl⟩
  rw [e]
  refine (triangle_convex.inter ?_).isPreconnected
  rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 s t hs ht hst
  change b < 1/3 at h1
  change d < 1/3 at h2
  change s*b + t*d < 1/3
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst; subst hst; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 hs', mul_le_mul_of_nonneg_left h2.le ht]

/-- The blue side is a union of whole flags beyond the loop and pieces of loop flags. -/
theorem blueSide_flags (H : Sides M L A B bl) (hF : SideFacts M) :
    (∀ u, A u → ∀ p, flagInclusion M.1.val u p ∈ blueSide M L) ∧
      ∀ u p, flagInclusion M.1.val u p ∈ blueSide M L → A u ∨ comp M u = L := by
  obtain ⟨R, S, hR, hS, hRS, hc, hm⟩ := regions H
  have hsub : R ⊆ (interfaceTrace M.1.val M.2 L)ᶜ := by rw [hc]; exact subset_union_left
  have hstart : comp M L.out = L := Quot.out_eq L
  have hblue0 : ∀ u, BlueP M u (triangleCorner 0) := by
    intro u; unfold BlueP; split_ifs <;> simp [triangleCorner]
  have hx0 : cornerAt M L.out 0 ∈ R := (hm _ _).mpr (Or.inr ⟨hstart, hblue0 _⟩)
  set C := blueSide M L with hC
  have hC' : C = connectedComponentIn (interfaceTrace M.1.val M.2 L)ᶜ (cornerAt M L.out 0) := rfl
  have h0 : cornerAt M L.out 0 ∈ C := mem_connectedComponentIn (hsub hx0)
  have grow : ∀ {K : Set (FlagSphere M.1.val)} {y z}, IsPreconnected K → K ⊆ R → y ∈ K → y ∈ C →
      z ∈ K → z ∈ C := by
    intro K y z hK hKR hy hyC hz
    rw [hC', connectedComponentIn_eq hyC]
    exact hK.subset_connectedComponentIn hy (hKR.trans hsub) hz
  constructor
  swap
  · intro u p hp
    have hCR : C ⊆ R := isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hS hRS
      (by rw [← hc]; exact connectedComponentIn_subset _ _) ⟨_, h0, hx0⟩
    exact ((hm u p).mp (hCR hp)).imp id And.left
  have hlow : ∀ u, comp M u = L → Occ M u → cornerAt M u 0 ∈ C → cornerAt M u 1 ∈ C ∧
      ∀ v, cornerAt M v 1 = cornerAt M u 1 → comp M v = L → Occ M v → cornerAt M v 0 ∈ C := by
    intro u hu ho hx
    have hK : ∀ v, IsPreconnected (flagInclusion M.1.val v '' {p : Triangle | p.val.2 < 1/3}) :=
      fun v => lower_preconnected.image _ (inclusion_continuous _ v).continuousOn
    have hKR : ∀ v, comp M v = L → Occ M v →
        flagInclusion M.1.val v '' {p : Triangle | p.val.2 < 1/3} ⊆ R := by
      rintro v hv ho _ ⟨p, hp, rfl⟩
      refine (hm v p).mpr (Or.inr ⟨hv, ?_⟩)
      unfold BlueP; rw [ite_eq_left ho]; exact hp
    have k0 : ∀ v, cornerAt M v 0 ∈ flagInclusion M.1.val v '' {p : Triangle | p.val.2 < 1/3} :=
      fun v => ⟨_, by simp [triangleCorner], rfl⟩
    have k1 : ∀ v, cornerAt M v 1 ∈ flagInclusion M.1.val v '' {p : Triangle | p.val.2 < 1/3} :=
      fun v => ⟨_, by simp [triangleCorner], rfl⟩
    have h1 := grow (hK u) (hKR u hu ho) (k0 u) hx (k1 u)
    exact ⟨h1, fun v hv hv1 hv2 => grow (hK v) (hKR v hv1 hv2) (k1 v) (hv ▸ h1) (k0 v)⟩
  have hfull : ∀ u, A u → ∀ q, flagInclusion M.1.val u q ∈ C → ∀ p, flagInclusion M.1.val u p ∈ C := by
    intro u hu q hq p
    refine grow (K := range (flagInclusion M.1.val u)) (isPreconnected_range (inclusion_continuous _ u))
      ?_ ⟨q, rfl⟩ hq ⟨p, rfl⟩
    rintro _ ⟨p, rfl⟩
    exact (hm u p).mpr (Or.inl hu)
  have hseamL : ∀ u, comp M u = L → cornerAt M u 0 ∈ C → cornerAt M (seam M u) 0 ∈ C := by
    intro u hu hx
    by_cases ho : u.1.1 ∈ M.2
    · have e : seam M u = across M.1.val 0 u := by simp [seam, ho]
      refine (hlow u hu ho hx).2 _ (by rw [e]; exact edge_zero M u)
        ((P70.seam_component M u).trans hu) ?_
      rw [e]; exact (occ_across_zero M u).mpr ho
    · have e : seam M u = across M.1.val 2 u := by simp [seam, ho]
      rw [e, vertex_two]; exact hx
  have hloop : ∀ u, comp M u = L → cornerAt M u 0 ∈ C := by
    intro u hu
    have h1 : ∀ a, (comp M a = L ∧ cornerAt M a 0 ∈ C) →
        (comp M (across M.1.val 1 a) = L ∧ cornerAt M (across M.1.val 1 a) 0 ∈ C) :=
      fun a h => ⟨(comp_one M a).trans h.1, by rw [vertex_one]; exact h.2⟩
    have h2 : ∀ a, (comp M a = L ∧ cornerAt M a 0 ∈ C) →
        (comp M (seam M a) = L ∧ cornerAt M (seam M a) 0 ∈ C) :=
      fun a h => ⟨(P70.seam_component M a).trans h.1, hseamL a h.1 h.2⟩
    have h3 := P70.reachable_invariant (interfaceGraph M.1.val M.2)
      (fun a => comp M a = L ∧ cornerAt M a 0 ∈ C) (fun a b hab => ?_)
      (SimpleGraph.ConnectedComponent.exact (hu.trans hstart.symm))
    · exact ((iff_of_eq h3).mpr ⟨hstart, h0⟩).2
    · have k1 : ∀ a, (comp M (across M.1.val 1 a) = L ∧ cornerAt M (across M.1.val 1 a) 0 ∈ C) =
          (comp M a = L ∧ cornerAt M a 0 ∈ C) := fun a => propext
        ⟨fun h => by have := h1 _ h; rwa [P70.across_involutive] at this, h1 a⟩
      have k2 : ∀ a, (comp M (seam M a) = L ∧ cornerAt M (seam M a) 0 ∈ C) =
          (comp M a = L ∧ cornerAt M a 0 ∈ C) := fun a => propext
        ⟨fun h => by have := h2 _ h; rwa [P70.seam_involutive] at this, h2 a⟩
      rcases hab.2 with (h | h) | (h | h)
      · rw [← h]; exact (k1 a).symm
      · rw [← h]; exact (k2 a).symm
      · rw [← h]; exact k1 b
      · rw [← h]; exact k2 b
  have hzero : ∀ u, A u → A (across M.1.val 0 u) → cornerAt M u 0 ∈ C →
      cornerAt M (across M.1.val 0 u) 0 ∈ C := by
    intro u h1 h2 hx
    have h3 := hfull u h1 _ hx (triangleCorner 1)
    exact hfull _ h2 (triangleCorner 1) (by
      have := edge_zero M u
      change cornerAt M _ 1 ∈ C
      rw [this]; exact h3) _
  let Q : Flag n → Prop := fun u => A u → cornerAt M u 0 ∈ C
  have q1 : ∀ u, Q u → Q (across M.1.val 1 u) := by
    intro u hu h
    have h1 := H.a1 _ h
    rw [P70.across_involutive] at h1
    rw [vertex_one]; exact hu h1
  have qS : ∀ u, Q u → Q (seam M u) := by
    intro u hu h
    have h1 := H.aS _ h
    rw [P70.seam_involutive] at h1
    by_cases ho : u.1.1 ∈ M.2
    · have e : seam M u = across M.1.val 0 u := by simp [seam, ho]
      rw [e] at h ⊢; exact hzero u h1 h (hu h1)
    · have e : seam M u = across M.1.val 2 u := by simp [seam, ho]
      rw [e, vertex_two]; exact hu h1
  have qO : ∀ u, Q u → Q (P70.otherSeam M u) := by
    intro u hu h
    have hb : bl u := (H.other u).mp (H.abl _ h)
    by_cases ho : u.1.1 ∈ M.2
    · have e : P70.otherSeam M u = across M.1.val 2 u := by simp [P70.otherSeam, ho]
      rw [e, vertex_two]
      rcases H.cover u with h1 | h1 | h1
      · exact hu h1
      · exact (H.bbl u h1 hb).elim
      · exact hloop u h1
    · have e : P70.otherSeam M u = across M.1.val 0 u := by simp [P70.otherSeam, ho]
      rcases H.cover u with h1 | h1 | h1
      · rw [e] at h ⊢; exact hzero u h1 h (hu h1)
      · exact (H.bbl u h1 hb).elim
      · exact (ho ((H.lbl u h1).mp hb)).elim
  have i1 : ∀ u, Q (across M.1.val 1 u) ↔ Q u := fun u =>
    ⟨fun h => by have := q1 _ h; rwa [P70.across_involutive] at this, q1 u⟩
  have iS : ∀ u, Q (seam M u) ↔ Q u := fun u =>
    ⟨fun h => by have := qS _ h; rwa [P70.seam_involutive] at this, qS u⟩
  have iO : ∀ u, Q (P70.otherSeam M u) ↔ Q u := fun u =>
    ⟨fun h => by have := qO _ h; rwa [P70.otherSeam_involutive] at this, qO u⟩
  have iT : ∀ u, Q (triangleFlag M (triangleOf M u)) ↔ Q u := by
    intro u
    by_cases h : P70.firstFlag M u
    · rw [P70.triangleFlag_of_first M u h]
    · rw [P70.triangleFlag_of_second M u h]; exact iS u
  let P : TutteSide M → Prop := fun y => match y with
    | .inl u => Q u
    | .inr q => Q (triangleFlag M q)
  have hP : Inv2 (tutteFlip M) (tutteNext M) P := by
    rintro (u | q)
    · refine ⟨i1 u, ?_⟩
      by_cases h : P70.firstFlag M u
      · rw [P70.tutteNext_first M u h]; exact iS u
      · rw [P70.tutteNext_second M u h]; exact iT u
    · refine ⟨?_, Iff.rfl⟩
      exact (iT (P70.otherSeam M (triangleFlag M q))).trans (iO _)
  have hall : ∀ u, Q u := fun u =>
    (hF.conn (.inl L.out) (.inl u) P hP).mp (fun h => (H.al _ h hstart).elim)
  exact fun u hu p => hfull u hu _ (hall u hu) p

theorem loop_card (M : Decorated n) (L : Interface M.1.val M.2) :
    Nat.card {u : Flag n // comp M u = L} = 2 * (bluePerimeter M L + redPerimeter M L) := by
  rw [← P70.interface_flags_count M L, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The area of the blue side lies between the filling and the filling with the ring. -/
theorem area_bounds (H : Sides M L A B bl) (hF : SideFacts M) {v : ℕ}
    (hv : Nat.card {u // A u} = 2 * v) :
    0 ≤ blueArea M L - v/(2*(n:ℝ)) ∧
      blueArea M L - v/(2*(n:ℝ)) ≤ (bluePerimeter M L + redPerimeter M L : ℕ)/(2*(n:ℝ)) := by
  obtain ⟨h1, h2⟩ := blueSide_flags H hF
  set N := bluePerimeter M L + redPerimeter M L with hN
  have hcA : (Finset.univ.filter (fun u => A u)).card = 2 * v := by
    rw [← hv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcL : (Finset.univ.filter (fun u => comp M u = L)).card = 2 * N := by
    rw [hN, ← loop_card M L, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set s := ∑ t : Flag n, triangleArea (flagInclusion M.1.val t ⁻¹' blueSide M L) with hs
  have hlo : ((2 * v : ℕ) : ℝ≥0∞) ≤ s := by
    rw [← hcA, Finset.card_filter, hs]
    push_cast
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · rw [show flagInclusion M.1.val t ⁻¹' blueSide M L = univ from
        eq_univ_of_forall fun p => h1 t h p, measure_univ]
    · exact zero_le
  have hhi : s ≤ ((2 * v + 2 * N : ℕ) : ℝ≥0∞) := by
    rw [← hcA, ← hcL, Finset.card_filter, Finset.card_filter, hs]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ha : A t
    · rw [ite_eq_left ha]; exact prob_le_one.trans le_self_add
    by_cases hb : comp M t = L
    · rw [ite_eq_left hb]; exact prob_le_one.trans le_add_self
    · rw [show flagInclusion M.1.val t ⁻¹' blueSide M L = ∅ from
        eq_empty_of_forall_notMem fun p hp => (h2 t p hp).elim ha hb, measure_empty]
      exact zero_le
  have hfin : s ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hhi
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have e : blueArea M L = (4 * (n:ℝ))⁻¹ * s.toReal := by
    unfold blueArea
    rw [area_apply _ (blueSide_open M L).measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ← hs]
    simp
  have k1 : ((2 * v : ℕ) : ℝ) ≤ s.toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hfin).mpr hlo
    rwa [ENNReal.toReal_natCast] at this
  have k2 : s.toReal ≤ ((2 * v + 2 * N : ℕ) : ℝ) := by
    have := (ENNReal.toReal_le_toReal hfin (ENNReal.natCast_ne_top _)).mpr hhi
    rwa [ENNReal.toReal_natCast] at this
  push_cast at k1 k2
  have e1 : blueArea M L - v/(2*(n:ℝ)) = (s.toReal - 2*v)/(4*n) := by rw [e]; field_simp; ring
  rw [e1]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

#print axioms area_bounds
end CriticalFK.P84
