import CriticalFK.P539Sides
import CriticalFK.P84AreaError
import CriticalFK.P495CutArea

/-! P1827 (`P704.Gap2`), finite maps: two loops which no third loop separates look at each other with one colour. The union of all
loops splits the flag sphere into an open blue and an open red part; by Janiszewski's theorem points which no single loop separates
are not separated by the union. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1827
open ST1 S03 S09 P84

/-- Finitely many disjoint closed sets on the sphere: points which no single one separates are joined off all of them. -/
theorem join_off {ι : Type*} (F : Finset ι) (T : ι → Set Sph) (hc : ∀ i, IsClosed (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) {a b : Sph} (h : ∀ i ∈ F, b ∈ connectedComponentIn (T i)ᶜ a) :
    ∃ E : Set Sph, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ Disjoint E (⋃ i ∈ F, T i) := by
  have hu : IsPreconnected (univ : Set Sph) := isPreconnected_univ
  induction F using Finset.induction_on with
  | empty => exact ⟨univ, hu, mem_univ _, mem_univ _, by simp⟩
  | insert i F hi ih =>
    obtain ⟨E, h1, h2, h3, h4⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h5 := h i (Finset.mem_insert_self _ _)
    have ha : a ∈ (T i)ᶜ := by
      by_contra hn
      rw [connectedComponentIn_eq_empty hn] at h5
      exact h5
    have hdis : T i ∩ ⋃ j ∈ F, T j = ∅ := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_iUnion₂_right]
      exact fun j hj => hd i j fun e => hi (e ▸ hj)
    have := IGBlueprint.Lib.N11_4Rba.jan_join (hc i) (B := ⋃ j ∈ F, T j) (F.finite_toSet.isClosed_biUnion fun j _ => hc j)
      (by rw [hdis]; exact isPreconnected_empty) isPreconnected_connectedComponentIn h1
      (disjoint_left.2 fun x hx hx' => (connectedComponentIn_subset _ _ hx : x ∈ (T i)ᶜ) hx') h4 (mem_connectedComponentIn ha) h5 h2 h3
    simpa only [Finset.set_biUnion_insert] using this

section Map
variable {n : ℕ+} (M : Decorated n)

/-- Crossing a side of a flag does not change a condition of the kind "blue", "red". -/
theorem line_step (R : ℝ → Prop) (u : Flag n) (p : Triangle) (i : Fin 3) (hp : barycentric p i = 0)
    (h : if Occ M u then R p.val.2 else R (p.val.1 + p.val.2)) :
    if Occ M (across M.1.val i u) then R p.val.2 else R (p.val.1 + p.val.2) := by
  rcases side_cases M u i with rfl | ⟨-, ho⟩ | ⟨-, ho, -⟩
  · rw [bary_one] at hp
    have : ∀ v : Flag n, (if Occ M v then R p.val.2 else R (p.val.1 + p.val.2)) ↔ R p.val.2 := by
      intro v; split_ifs <;> simp [hp]
    exact (this _).2 ((this _).1 h)
  · simp only [ho]; exact h
  · simp only [ho]; exact h

/-- **The two colours of the sphere** off all loops. -/
theorem colours : ∃ R S : Set (FlagSphere M.1.val), IsOpen R ∧ IsOpen S ∧ Disjoint R S ∧
    (⋃ L, interfaceTrace M.1.val M.2 L)ᶜ ⊆ R ∪ S ∧ (∀ u p, flagInclusion M.1.val u p ∈ R ↔ BlueP M u p) ∧
      ∀ u p, flagInclusion M.1.val u p ∈ S ↔ RedP M u p := by
  obtain ⟨R, hR, hR'⟩ := region_exists M (fun q => BlueP M q.1 q.2) (fun u p i hp h => line_step M (· < 1/3) u p i hp h)
    (blueP_open M)
  obtain ⟨S, hS, hS'⟩ := region_exists M (fun q => RedP M q.1 q.2) (fun u p i hp h => line_step M (1/3 < ·) u p i hp h)
    (redP_open M)
  refine ⟨R, S, hR, hS, ?_, ?_, hR', hS'⟩
  · rw [Set.disjoint_left]
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨u, p⟩ h1 h2
    have h1 := (hR' u p).1 h1
    have h2 := (hS' u p).1 h2
    unfold BlueP at h1; unfold RedP at h2
    split_ifs at h1 h2 <;> linarith
  · intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨u, p⟩ hx
    by_contra hn
    obtain ⟨s, hs⟩ := on_segment M u p (fun h => hn (Or.inl ((hR' u p).2 h))) fun h => hn (Or.inr ((hS' u p).2 h))
    exact hx (mem_iUnion.2 ⟨comp M u, u, rfl, s, congrArg (flagInclusion M.1.val u) hs⟩)

/-- A flag meets no other loop than its own. -/
theorem flag_off {L : Interface M.1.val M.2} {u : Flag n} (h : comp M u ≠ L) :
    Disjoint (range (flagInclusion M.1.val u)) (interfaceTrace M.1.val M.2 L) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨t, ht, s, he⟩
  have h1 := glue_lift M (Q := fun q => comp M q.1 = L ∧ P191.OnSegment M q.1 q.2)
    (fun u p i hp hq => P191.segment_step M L u p i hp hq) (Quotient.exact he)
  exact h (h1.mpr ⟨ht, P191.onSegment_point M t s⟩).1

theorem flag_connected (u : Flag n) : IsPreconnected (range (flagInclusion M.1.val u)) :=
  isPreconnected_range (inclusion_continuous _ u)

theorem flag_trace (u : Flag n) : flagInclusion M.1.val u (segmentPoint M.2 u 0) ∈ interfaceTrace M.1.val M.2 (comp M u) :=
  ⟨u, rfl, 0, rfl⟩

theorem disjoint_traces {I J : Interface M.1.val M.2} (h : I ≠ J) :
    Disjoint (interfaceTrace M.1.val M.2 I) (interfaceTrace M.1.val M.2 J) :=
  Set.disjoint_left.2 fun _ h1 h2 => h (P191.interface_eq M h1 h2)

end Map

/-- The red corner of a flag of the loop is off its blue side. -/
theorem red_corner (x : FiniteSample) (L : SourceLoop x) :
    cornerAt (representative x.2.1) L.out 2 ∉ blueSide (representative x.2.1) L := by
  let y : FiniteMarked := ⟨x,(L,false)⟩
  obtain ⟨w, D, E, h, -, -⟩ := P495.markedFillingArea_spec y
  obtain ⟨-, -, hc⟩ := (ringCut_iff P70.U3_tutte_of _ w D E).1 h
  obtain ⟨A, B, bl, -, -, -, -, hS, -⟩ := sides_of_cut P70.U3_tutte_of (M := (markedLoopRoot y).map) (t := (markedLoopRoot y).start) hc
  have H := hS (P495.markedLoopRoot_bit y)
  rw [show comp (representative (markedLoopRoot y).map) (markedLoopRoot y).start = L from (markedLoopRoot y).onLoop] at H
  change Sides (representative x.2.1) L A B bl at H
  set M := representative x.2.1
  obtain ⟨R, S, hR, hS', hRS, hc', hm⟩ := regions H
  have hstart : comp M L.out = L := Quot.out_eq L
  have h0 : cornerAt M L.out 0 ∈ R := (hm _ _).2 (Or.inr ⟨hstart, by unfold BlueP; split_ifs <;> simp [triangleCorner]⟩)
  have hsub : blueSide M L ⊆ R := isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hS' hRS
    (by rw [← hc']; exact connectedComponentIn_subset _ _)
    ⟨_, mem_connectedComponentIn (by rw [hc']; exact Or.inl h0), h0⟩
  intro h2
  rcases (hm _ _).1 (hsub h2) with h3 | ⟨-, h3⟩
  · exact H.al _ h3 hstart
  · unfold BlueP at h3
    split_ifs at h3 <;> norm_num [triangleCorner] at h3

section Placed
variable {x : FiniteSample} (H : Source x ≃ₜ Sph)

abbrev tr (x : FiniteSample) (I : SourceLoop x) : Set (Source x) :=
  interfaceTrace (representative x.2.1).1.val (representative x.2.1).2 I

theorem tr_connected {I : SourceLoop x} {η : ST3.ParametrizedLoop} (h : range η = H '' tr x I) : IsConnected (tr x I) := by
  have h1 : IsConnected (H '' tr x I) := h ▸ isConnected_range η.continuous
  have h2 := h1.image H.symm H.symm.continuous.continuousOn
  rwa [← image_comp, H.symm_comp_self, image_id] at h2

/-- Off a simple loop there are only two components. -/
theorem two_components {J : SourceLoop x} {η : ST3.ParametrizedLoop} (h : Function.Injective η ∧ range η = H '' tr x J)
    {a b c : Source x} (ha : a ∈ (tr x J)ᶜ) (hb : b ∈ (tr x J)ᶜ) (hc : c ∈ (tr x J)ᶜ)
    (h1 : a ∉ connectedComponentIn (tr x J)ᶜ c) (h2 : b ∉ connectedComponentIn (tr x J)ᶜ c) :
    b ∈ connectedComponentIn (tr x J)ᶜ a := by
  have hT : (ST3.loopOf η).trace = H '' tr x J := (ST3.trace_loopOf η).trans h.2
  have off {p : Source x} (hp : p ∈ (tr x J)ᶜ) : H p ∉ (ST3.loopOf η).trace := by
    rw [hT, H.injective.mem_set_image]; exact hp
  have tr' {p q : Source x} (hq : q ∈ (tr x J)ᶜ) :
      p ∈ connectedComponentIn (tr x J)ᶜ q ↔ H p ∈ connectedComponentIn (ST3.loopOf η).traceᶜ (H q) := by
    rw [hT, ← image_compl_eq H.bijective, ← H.image_connectedComponentIn hq, H.injective.mem_set_image]
  obtain ⟨A, B, h3⟩ := P209.exists_twoSides ⟨η, rfl, h.1⟩ (off ha)
  rw [tr' hc] at h1 h2
  rw [tr' ha]
  have mem {p : Source x} (hp : p ∈ (tr x J)ᶜ) : H p ∈ A ∪ B := h3.union ▸ off hp
  rcases mem hc with k | k
  · rw [h3.compA k] at h1 h2
    rw [h3.symm.compA ((mem ha).resolve_left h1)]
    exact (mem hb).resolve_left h2
  · rw [h3.symm.compA k] at h1 h2
    rw [h3.compA ((mem ha).resolve_right h1)]
    exact (mem hb).resolve_right h2

/-- **Finite alternation.** Two loops which no third loop separates face each other with sides of one colour. -/
theorem facing_one {η : SourceLoop x → ST3.ParametrizedLoop} (h : ∀ I, Function.Injective (η I) ∧ range (η I) = H '' tr x I)
    {I J : SourceLoop x} (hIJ : I ≠ J)
    (hs : ∀ K, K ≠ I → K ≠ J → ∃ p ∈ tr x I, ∃ q ∈ tr x J, q ∈ connectedComponentIn (tr x K)ᶜ p)
    (h1 : tr x J ⊆ blueSide (representative x.2.1) I) : tr x I ⊆ blueSide (representative x.2.1) J := by
  set M := representative x.2.1 with hM
  by_contra hn
  have cI := tr_connected H (h I).2
  have cJ := tr_connected H (h J).2
  have hI : comp M I.out = I := Quot.out_eq I
  have hJ : comp M J.out = J := Quot.out_eq J
  have c0 (L : SourceLoop x) (u : Flag x.1) : cornerAt M u 0 ∈ (tr x L)ᶜ := P539.corner_off M L u
  -- the loop I misses the blue side of J
  have hIJ' : tr x I ⊆ (tr x J)ᶜ := fun p hp hq => (disjoint_traces M hIJ).le_bot ⟨hp, hq⟩
  have miss : ∀ p ∈ tr x I, p ∉ blueSide M J := by
    intro p hp hq
    refine hn fun q hq' => ?_
    change q ∈ connectedComponentIn (tr x J)ᶜ (cornerAt M J.out 0)
    rw [connectedComponentIn_eq hq]
    exact cI.isPreconnected.subset_connectedComponentIn hp hIJ' hq'
  let a := cornerAt M I.out 0
  let b := cornerAt M J.out 2
  -- both points, seen from their flags
  have fI : flagInclusion M.1.val I.out (segmentPoint M.2 I.out 0) ∈ tr x I := by
    have := flag_trace M I.out; rwa [hI] at this
  have fJ : flagInclusion M.1.val J.out (segmentPoint M.2 J.out 0) ∈ tr x J := by
    have := flag_trace M J.out; rwa [hJ] at this
  have offI {K : SourceLoop x} (hK : K ≠ I) : range (flagInclusion M.1.val I.out) ⊆ (tr x K)ᶜ := fun p hp hq =>
    (flag_off M (L := K) (u := I.out) (by rw [hI]; exact hK.symm)).le_bot ⟨hp, hq⟩
  have offJ {K : SourceLoop x} (hK : K ≠ J) : range (flagInclusion M.1.val J.out) ⊆ (tr x K)ᶜ := fun p hp hq =>
    (flag_off M (L := K) (u := J.out) (by rw [hJ]; exact hK.symm)).le_bot ⟨hp, hq⟩
  have joinI {K : SourceLoop x} (hK : K ≠ I) {p : Source x} (hp : p ∈ tr x I) : p ∈ connectedComponentIn (tr x K)ᶜ a := by
    have e1 : flagInclusion M.1.val I.out (segmentPoint M.2 I.out 0) ∈ connectedComponentIn (tr x K)ᶜ a :=
      (flag_connected M I.out).subset_connectedComponentIn ⟨_, rfl⟩ (offI hK) ⟨_, rfl⟩
    rw [connectedComponentIn_eq e1]
    exact cI.isPreconnected.subset_connectedComponentIn fI (fun q hq hq' => (disjoint_traces M hK).le_bot ⟨hq', hq⟩) hp
  have joinJ {K : SourceLoop x} (hK : K ≠ J) {p : Source x} (hp : p ∈ tr x J) : b ∈ connectedComponentIn (tr x K)ᶜ p := by
    have e1 : flagInclusion M.1.val J.out (segmentPoint M.2 J.out 0) ∈ connectedComponentIn (tr x K)ᶜ p :=
      cJ.isPreconnected.subset_connectedComponentIn hp (fun q hq hq' => (disjoint_traces M hK).le_bot ⟨hq', hq⟩) fJ
    rw [connectedComponentIn_eq e1]
    exact (flag_connected M J.out).subset_connectedComponentIn ⟨_, rfl⟩ (offJ hK) ⟨_, rfl⟩
  -- no loop separates them
  have key : ∀ K, b ∈ connectedComponentIn (tr x K)ᶜ a := by
    intro K
    by_cases hKI : K = I
    · subst hKI
      have e1 := h1 fJ
      change _ ∈ connectedComponentIn (tr x K)ᶜ a at e1
      rw [connectedComponentIn_eq e1]
      exact joinJ hIJ fJ
    by_cases hKJ : K = J
    · subst hKJ
      refine two_components H (h K) (c := cornerAt M K.out 0) (c0 _ _) ?_ (c0 _ _) ?_ (red_corner x K)
      · intro hq
        obtain ⟨t, ht, s, he⟩ := hq
        have e1 := glue_lift M (Q := fun q => comp M q.1 = K ∧ P191.OnSegment M q.1 q.2)
          (fun u p i hp hq => P191.segment_step M K u p i hp hq) (Quotient.exact he)
        have e2 := (e1.mpr ⟨ht, P191.onSegment_point M t s⟩).2
        unfold P191.OnSegment at e2
        split_ifs at e2 <;> norm_num [triangleCorner] at e2
      · intro hq
        have e1 := joinI hKI fI
        refine miss _ fI ?_
        change _ ∈ connectedComponentIn (tr x K)ᶜ _
        rwa [connectedComponentIn_eq hq]
    · obtain ⟨p, hp, q, hq, e⟩ := hs K hKI hKJ
      have e1 := joinI hKI hp
      rw [connectedComponentIn_eq e1, connectedComponentIn_eq e]
      exact joinJ hKJ hq
  -- so the union does not
  have hcl (K : SourceLoop x) : IsClosed (H '' tr x K) := H.isClosedMap _ (trace_closed M K)
  obtain ⟨E, e1, e2, e3, e4⟩ := join_off (Finset.univ : Finset (SourceLoop x)) (fun K => H '' tr x K) hcl
    (fun K L hKL => (disjoint_image_iff H.injective).2 (disjoint_traces M hKL)) (a := H a) (b := H b) fun K _ => by
      have := mem_image_of_mem H (key K)
      rwa [H.image_connectedComponentIn (c0 K _), image_compl_eq H.bijective] at this
  obtain ⟨R, S, hR, hS, hRS, hc, r1, r2⟩ := colours M
  have h2 := e1.image H.symm H.symm.continuous.continuousOn
  have a2 : a ∈ H.symm '' E := ⟨H a, e2, H.symm_apply_apply a⟩
  have b2 : b ∈ H.symm '' E := ⟨H b, e3, H.symm_apply_apply b⟩
  have ha : a ∈ R := (r1 _ _).2 (by unfold BlueP; split_ifs <;> simp [triangleCorner])
  have hb : b ∈ S := (r2 _ _).2 (by unfold RedP; split_ifs <;> norm_num [triangleCorner])
  have h3 : H.symm '' E ⊆ R ∪ S := by
    rintro _ ⟨y, hy, rfl⟩
    refine hc fun hu => ?_
    obtain ⟨K, hK⟩ := mem_iUnion.1 hu
    exact e4.le_bot ⟨hy, mem_iUnion₂.2 ⟨K, Finset.mem_univ _, H.symm y, hK, H.apply_symm_apply y⟩⟩
  exact hRS.le_bot ⟨h2.subset_left_of_subset_union hR hS hRS h3 ⟨a, a2, ha⟩ b2, hb⟩

/-- A connected set off all loops but one gives: separation does not depend on the points. -/
theorem facing {η : SourceLoop x → ST3.ParametrizedLoop} (h : ∀ I, Function.Injective (η I) ∧ range (η I) = H '' tr x I)
    {I J : SourceLoop x} (hIJ : I ≠ J)
    (hs : ∀ K, K ≠ I → K ≠ J → ∃ p ∈ tr x I, ∃ q ∈ tr x J, q ∈ connectedComponentIn (tr x K)ᶜ p) :
    tr x J ⊆ blueSide (representative x.2.1) I ↔ tr x I ⊆ blueSide (representative x.2.1) J := by
  refine ⟨facing_one H h hIJ hs, facing_one H h hIJ.symm fun K h1 h2 => ?_⟩
  obtain ⟨p, hp, q, hq, e⟩ := hs K h2 h1
  refine ⟨q, hq, p, hp, ?_⟩
  rw [← connectedComponentIn_eq e]
  refine mem_connectedComponentIn fun hn => ?_
  rw [connectedComponentIn_eq_empty (not_not.2 hn)] at e
  exact e

end Placed
end CriticalFK.P1827
#print axioms CriticalFK.P1827.facing
