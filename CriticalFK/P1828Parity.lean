import CriticalFK.P84AreaError
import CriticalFK.P191Disjoint
import CriticalFK.P84Labels
import CriticalFK.P84RingCut
import CriticalFK.P70

/-! P1828: the colours of the loops of a finite map alternate. For a vertex of the map let N be the number of loops which have it
on their blue side. The parity of N is the same for all vertices (`blue_parity`). So for two loops c, m the number of the other
loops between them and the two colours satisfy one parity rule (`pair_parity`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1828
open ST1 S03 P84

variable {n : ℕ+} {M : Decorated n}

/-- A triangle meets only its own loop. -/
theorem trace_flag {L : Interface M.1.val M.2} {u : Flag n} {p : Triangle}
    (h : flagInclusion M.1.val u p ∈ interfaceTrace M.1.val M.2 L) : comp M u = L := by
  obtain ⟨t, ht, s, he⟩ := h
  have h1 := glue_lift M (Q := fun q => comp M q.1 = L ∧ P191.OnSegment M q.1 q.2)
    (fun u p i hp hq => P191.segment_step M L u p i hp hq) (Quotient.exact he)
  exact (h1.mpr ⟨ht, P191.onSegment_point M t s⟩).1

/-- A triangle of another loop is on one side. -/
theorem side_flag {L : Interface M.1.val M.2} {u : Flag n} (h : comp M u ≠ L) (p q : Triangle) :
    flagInclusion M.1.val u p ∈ blueSide M L ↔ flagInclusion M.1.val u q ∈ blueSide M L := by
  have key : ∀ p q, flagInclusion M.1.val u p ∈ blueSide M L → flagInclusion M.1.val u q ∈ blueSide M L := by
    intro p q hp
    unfold blueSide at hp ⊢
    rw [connectedComponentIn_eq hp]
    refine (isPreconnected_range (inclusion_continuous _ u)).subset_connectedComponentIn ⟨p, rfl⟩ ?_ ⟨q, rfl⟩
    rintro _ ⟨r, rfl⟩ hr
    exact h (trace_flag hr)
  exact ⟨key p q, key q p⟩

/-- The blue corner of a triangle of L is on the blue side of L, the red corner is not. -/
theorem side_own {A B bl : Flag n → Prop} {L : Interface M.1.val M.2} (H : Sides M L A B bl) {u : Flag n} (hu : comp M u = L) :
    cornerAt M u 0 ∈ blueSide M L ∧ cornerAt M u 2 ∉ blueSide M L := by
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
  · have hCR : C ⊆ R := isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hS hRS
      (by rw [← hc]; exact connectedComponentIn_subset _ _) ⟨_, h0, hx0⟩
    intro hp
    rcases (hm u _).mp (hCR hp) with h | h
    · exact H.al u h hu
    · have h := h.2
      unfold BlueP at h
      split_ifs at h <;> norm_num [triangleCorner] at h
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
  have hseamL : ∀ u, comp M u = L → cornerAt M u 0 ∈ C → cornerAt M (seam M u) 0 ∈ C := by
    intro u hu hx
    by_cases ho : u.1.1 ∈ M.2
    · have e : seam M u = across M.1.val 0 u := by simp [seam, ho]
      refine (hlow u hu ho hx).2 _ (by rw [e]; exact edge_zero M u)
        ((P70.seam_component M u).trans hu) ?_
      rw [e]; exact (occ_across_zero M u).mpr ho
    · have e : seam M u = across M.1.val 2 u := by simp [seam, ho]
      rw [e, vertex_two]; exact hx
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

/-- A property of flags which is kept by the three gluings holds everywhere or nowhere. -/
theorem flags_connected (hF : SideFacts M) {Q : Flag n → Prop} (h : ∀ i u, Q (across M.1.val i u) ↔ Q u) (u v : Flag n) :
    Q u ↔ Q v := by
  have iS : ∀ u, Q (seam M u) ↔ Q u := fun u => by unfold seam; split_ifs <;> exact h _ _
  have iO : ∀ u, Q (P70.otherSeam M u) ↔ Q u := fun u => by unfold P70.otherSeam; split_ifs <;> exact h _ _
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
    · refine ⟨h 1 u, ?_⟩
      by_cases h : P70.firstFlag M u
      · rw [P70.tutteNext_first M u h]; exact iS u
      · rw [P70.tutteNext_second M u h]; exact iT u
    · refine ⟨?_, Iff.rfl⟩
      exact (iT (P70.otherSeam M (triangleFlag M q))).trans (iO _)
  exact hF.conn (.inl u) (.inl v) P hP

theorem sides_exist (M : ST1.F n) (L : Interface (representative M).1.val (representative M).2) :
    ∃ A B bl, Sides (representative M) L A B bl := by
  have hF := side_facts P70.U3_tutte_of M
  have hstart : comp (representative M) L.out = L := Quot.out_eq L
  have key : ∀ t : Flag n, t.2 = false → comp (representative M) t = L → ∃ A B bl, Sides (representative M) L A B bl := by
    intro t ht hL
    obtain ⟨w, D, E, h⟩ := cut_exists (representative M) hF ht rfl rfl
    obtain ⟨A, B, bl, -, -, -, -, hS, -⟩ := sides_of_cut P70.U3_tutte_of (M := M) (t := t) h
    exact ⟨A, B, bl, hL ▸ hS ht⟩
  by_cases ht : L.out.2 = false
  · exact key _ ht hstart
  · refine key (seam (representative M) L.out) ?_ ((P70.seam_component _ _).trans hstart)
    rw [P70.seam_bit]; simpa using ht

/-- The loops which have the point x on their blue side. -/
def blueLoops (M : Decorated n) (x : FlagSphere M.1.val) : Finset (Interface M.1.val M.2) :=
  Finset.univ.filter fun L => x ∈ blueSide M L

theorem blue_corners (hs : ∀ L, ∃ A B bl, Sides M L A B bl) (u : Flag n) :
    blueLoops M (cornerAt M u 0) = insert (comp M u) (blueLoops M (cornerAt M u 2)) ∧
      comp M u ∉ blueLoops M (cornerAt M u 2) := by
  obtain ⟨A, B, bl, H⟩ := hs (comp M u)
  have h := side_own H rfl
  constructor
  · ext L
    simp only [blueLoops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hL : comp M u = L
    · subst hL; exact ⟨fun _ => Or.inl rfl, fun _ => h.1⟩
    · rw [side_flag hL (triangleCorner 0) (triangleCorner 2)]
      exact ⟨Or.inr, fun h => h.resolve_left (Ne.symm hL)⟩
  · simpa [blueLoops] using h.2

/-- **Parity.** -/
theorem blue_parity (hF : SideFacts M) (hs : ∀ L, ∃ A B bl, Sides M L A B bl) (u v : Flag n) :
    Even (blueLoops M (cornerAt M u 0)).card ↔ Even (blueLoops M (cornerAt M v 0)).card := by
  refine flags_connected hF (Q := fun u => Even (blueLoops M (cornerAt M u 0)).card) (fun i u => ?_) u v
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have e : cornerAt M (across M.1.val 0 u) 2 = cornerAt M u 2 := inclusion_side M u 0 _ (by simp [barycentric, triangleCorner])
    obtain ⟨a, b⟩ := blue_corners hs u
    obtain ⟨c, d⟩ := blue_corners hs (across M.1.val 0 u)
    rw [a, c, Finset.card_insert_of_notMem b, Finset.card_insert_of_notMem d, e]
  · rw [vertex_one]
  · rw [vertex_two]

/-- The other loops which separate two points. -/
def between (M : Decorated n) (c m : Interface M.1.val M.2) (p q : FlagSphere M.1.val) : Finset (Interface M.1.val M.2) :=
  Finset.univ.filter fun L => L ≠ c ∧ L ≠ m ∧ ¬ (p ∈ blueSide M L ↔ q ∈ blueSide M L)

theorem parity_count {ι : Type*} [Fintype ι] (P Q : ι → Prop) (h : Even (Finset.univ.filter P).card ↔ Even (Finset.univ.filter Q).card) :
    Even (Finset.univ.filter fun i => ¬ (P i ↔ Q i)).card := by
  have e : (Finset.univ.filter fun i => ¬ (P i ↔ Q i)).card + 2 * (Finset.univ.filter fun i => P i ∧ Q i).card =
      (Finset.univ.filter P).card + (Finset.univ.filter Q).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : P i <;> by_cases b : Q i <;> simp [a, b]
  have h2 := Nat.even_add.2 h
  rw [← e] at h2
  exact (Nat.even_add.1 h2).2 (even_two_mul _)

/-- **The rule for two loops.** p on the loop c, q on the loop m; m is on the blue side of c if and only if c is on the blue side
of m, when the number of loops in between is even; else exactly one of the two holds. -/
theorem pair_parity (hF : SideFacts M) (hs : ∀ L, ∃ A B bl, Sides M L A B bl) {c m : Interface M.1.val M.2} (hcm : c ≠ m)
    {p q : FlagSphere M.1.val} (hp : p ∈ interfaceTrace M.1.val M.2 c) (hq : q ∈ interfaceTrace M.1.val M.2 m) :
    Even (between M c m p q).card ↔ (q ∈ blueSide M c ↔ p ∈ blueSide M m) := by
  obtain ⟨⟨u, r⟩, rfl⟩ : ∃ x : Flag n × Triangle, flagInclusion M.1.val x.1 x.2 = p := by
    obtain ⟨t, -, s, h⟩ := hp; exact ⟨(t,_), h.symm⟩
  obtain ⟨⟨v, w⟩, rfl⟩ : ∃ x : Flag n × Triangle, flagInclusion M.1.val x.1 x.2 = q := by
    obtain ⟨t, -, s, h⟩ := hq; exact ⟨(t,_), h.symm⟩
  have hu : comp M u = c := trace_flag hp
  have hv : comp M v = m := trace_flag hq
  have h := parity_count (fun L => cornerAt M u 0 ∈ blueSide M L) (fun L => cornerAt M v 0 ∈ blueSide M L)
    (blue_parity hF hs u v)
  have a1 : cornerAt M u 0 ∈ blueSide M c := by obtain ⟨_, _, _, H⟩ := hs c; exact (side_own H hu).1
  have a2 : cornerAt M v 0 ∈ blueSide M m := by obtain ⟨_, _, _, H⟩ := hs m; exact (side_own H hv).1
  have b1 : cornerAt M v 0 ∈ blueSide M c ↔ flagInclusion M.1.val v w ∈ blueSide M c :=
    side_flag (by rw [hv]; exact hcm.symm) _ _
  have b2 : cornerAt M u 0 ∈ blueSide M m ↔ flagInclusion M.1.val u r ∈ blueSide M m :=
    side_flag (by rw [hu]; exact hcm) _ _
  have e : (Finset.univ.filter fun L => ¬ (cornerAt M u 0 ∈ blueSide M L ↔ cornerAt M v 0 ∈ blueSide M L)) =
      between M c m (flagInclusion M.1.val u r) (flagInclusion M.1.val v w) ∪
        ((if flagInclusion M.1.val v w ∈ blueSide M c then ∅ else {c}) ∪
          (if flagInclusion M.1.val u r ∈ blueSide M m then ∅ else {m})) := by
    ext L
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h1 : L = c
    · subst h1
      by_cases x : flagInclusion M.1.val v w ∈ blueSide M L <;> by_cases y : flagInclusion M.1.val u r ∈ blueSide M m <;>
        simp [a1, b1, x, y, hcm]
    by_cases h2 : L = m
    · subst h2
      by_cases x : flagInclusion M.1.val v w ∈ blueSide M c <;> by_cases y : flagInclusion M.1.val u r ∈ blueSide M L <;>
        simp [a2, b2, x, y, h1]
    have c1 : cornerAt M u 0 ∈ blueSide M L ↔ flagInclusion M.1.val u r ∈ blueSide M L :=
      side_flag (by rw [hu]; exact Ne.symm h1) _ _
    have c2 : cornerAt M v 0 ∈ blueSide M L ↔ flagInclusion M.1.val v w ∈ blueSide M L :=
      side_flag (by rw [hv]; exact Ne.symm h2) _ _
    rw [c1, c2]
    by_cases x : flagInclusion M.1.val v w ∈ blueSide M c <;> by_cases y : flagInclusion M.1.val u r ∈ blueSide M m <;>
      simp [x, y, h1, h2]
  rw [e, Finset.card_union_of_disjoint] at h
  swap
  · rw [Finset.disjoint_left]
    intro L hL
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    by_cases x : flagInclusion M.1.val v w ∈ blueSide M c <;> by_cases y : flagInclusion M.1.val u r ∈ blueSide M m <;>
      simp [x, y, hL.1, hL.2.1]
  by_cases x : flagInclusion M.1.val v w ∈ blueSide M c <;> by_cases y : flagInclusion M.1.val u r ∈ blueSide M m
  · simpa [x, y] using h
  · simpa [x, y, Nat.even_add_one] using h
  · simpa [x, y, Nat.even_add_one] using h
  · have : (({c} : Finset (Interface M.1.val M.2)) ∪ {m}).card = 2 := by
      rw [Finset.card_union_of_disjoint (by simpa using hcm)]; rfl
    simp only [x, y, ite_false, this] at h
    simpa [x, y, Nat.even_add] using h

end CriticalFK.P1828
#print axioms CriticalFK.P1828.pair_parity
#print axioms CriticalFK.P1828.sides_exist
