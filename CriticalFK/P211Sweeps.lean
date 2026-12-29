import CriticalFK.P211Spread

/-! P211: the canonical clause of D6.6 for one auxiliary field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- The children of a live even node are live. -/
theorem live_one {c : ℝ} {N : HalfNode} (hp : N.present = true) (ha : N.active = true) (hm : N.mean = c) (hN : Two N)
    {j : ℕ} (hj : CellIndex N.domain (HL N) j) :
    (nextHalf c N j).present = true ∧ (nextHalf c N j).active = true := by
  have h1 : (nextHalf c N j).mean = N.mean - 1 ∨ (nextHalf c N j).mean = N.mean + 1 := ch_mean hN hj
  refine ⟨decide_eq_true ⟨hp, ha, hj⟩, decide_eq_true ⟨⟨hp, ha, hj⟩, fun h => ?_, fun h => ?_⟩⟩
  · have h' : (nextHalf c N j).mean = c - 2 := h
    rw [h', hm] at h1; rcases h1 with h | h <;> linarith
  · have h' : (nextHalf c N j).mean = c + 2 := h
    rw [h', hm] at h1; rcases h1 with h | h <;> linarith

theorem next_index {c : ℝ} {N : HalfNode} {j : ℕ} (h : (nextHalf c N j).present = true) :
    N.present = true ∧ N.active = true ∧ CellIndex N.domain (HL N) j := of_decide_eq_true h

theorem nice_ch {c : ℝ} {N : HalfNode} {j : ℕ} (h : Nice (nextHalf c N j)) : Nice (ch N j) :=
  ⟨⟨h.two.1, h.two.2⟩, h.rim, h.reach, h.link, h.comp, h.sel, h.inv, h.read, h.kids⟩

/-- The state of a live even node. -/
structure St (S : WallSystem) (R N : HalfNode) (c τ : ℝ) (T : PlaneField) : Prop where
  mean : N.mean = c
  bdd : Bornology.IsBounded (points N.domain)
  field : N.field = restrictField N.domain T
  under : Under R N
  sign : τ = -1 ∨ τ = 1
  kv : KV S N τ

section
variable {J : AuxiliaryField} (C : Ctx J) {W : Wall} (hW : Occurs (walls false J) W) {s : Side}
  (hJ : IsJordanWindow (sideWindow W s))
include C hW hJ

omit hJ in
/-- One turn: from a caller to a return. -/
theorem st_step {c τ : ℝ} {N : HalfNode} (hN : Nice N) (h : St (walls true J) (sideNode J W s) N c τ (liftAtWall J W))
    {j i : ℕ} (hp : (nextHalf c (nextHalf c N j) i).present = true)
    (ha : (nextHalf c (nextHalf c N j) i).active = true) (hH : Nice (nextHalf c N j)) :
    St (walls true J) (sideNode J W s) (nextHalf c (nextHalf c N j) i) c ((nextHalf c N j).mean - c)
      (liftAtWall J W) := by
  obtain ⟨hp1, ha1, hi⟩ := next_index hp
  obtain ⟨hp0, ha0, hj⟩ := next_index hp1
  have hH' := nice_ch hH
  have h1 : (ch N j).mean = N.mean - 1 ∨ (ch N j).mean = N.mean + 1 := ch_mean hN.two hj
  have h2 : (ch (ch N j) i).mean = (ch N j).mean - 1 ∨ (ch (ch N j) i).mean = (ch N j).mean + 1 := ch_mean hH'.two hi
  rw [h.mean] at h1
  have h3 := (of_decide_eq_true ha : _ ∧ _ ∧ _).2
  have h3a : (ch (ch N j) i).mean ≠ c - 2 := h3.1
  have h3b : (ch (ch N j) i).mean ≠ c + 2 := h3.2
  have hm : (ch (ch N j) i).mean = c := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
    · exact absurd (by rw [h2]; ring) h3a
    · rw [h2]; ring
    · rw [h2]; ring
    · exact absurd (by rw [h2]; ring) h3b
  have hle : (ch (ch N j) i).domain ≤ N.domain := (P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _)
  have hK := kids_ke C hW hN.two h.field h.bdd h.sign h.kv hj hH'
  have hU := under_step h.under hN hj hi (hm.trans h.mean.symm)
  have hkv := to_return hH' hK hi hm (by rcases h1 with h | h <;> rw [h] <;> intro h <;> linarith)
  refine ⟨hm, h.bdd.subset hle, ?_, ⟨hU.sub, hU.up, hU.down⟩, ?_, hkv⟩
  · exact P212.next_field c _ i (V := ⊤) _ le_top (P212.next_field c N j (V := ⊤) _ le_top h.field)
  · rcases h1 with h | h
    · left; show (ch N j).mean - c = -1; rw [h]; ring
    · right; show (ch N j).mean - c = 1; rw [h]; ring

variable {P : Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (sg b) (baseField J W s)).trace)
include hP hA

theorem st_all (n : ℕ) : ∀ a : List ℕ, a.length = 2 * n →
    (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true →
    (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true →
    St (walls true J) (sideNode J W s) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) (baseMean W s)
      (restartSign (sideWindow W s) (baseMean W s) (sg b) (baseField J W s) a) (liftAtWall J W) := by
  induction n with
  | zero =>
    intro a ha _ _
    obtain rfl := List.length_eq_zero_iff.1 ha
    refine ⟨rfl, hJ.2, rfl, under_refl _, ?_, ?_⟩
    · show (if ([] : List ℕ) = [] then sg b else _) = _ ∨ _
      rw [ite_eq_left rfl]; exact sg_cases b
    · have h1 := root_kv C hW hJ hP hA
      show KV _ _ (if ([] : List ℕ) = [] then sg b else _)
      rw [ite_eq_left rfl]; exact h1
  | succ n ih =>
    intro a ha hp hact
    rcases List.eq_nil_or_concat a with rfl | ⟨a₁, i, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat a₁ with rfl | ⟨a₀, j, rfl⟩
    · simp at ha; omega
    simp only [List.concat_eq_append] at ha hp hact ⊢
    have hlen : a₀.length = 2 * n := by simp at ha; omega
    have e1 : sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (a₀ ++ [j]) = nextHalf (baseMean W s)
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a₀) j := P214.sweepNode_append_singleton _ _ _ _ _
    have e2 := P214.sweepNode_append_singleton (sideWindow W s) (baseMean W s) (baseField J W s) (a₀ ++ [j]) i
    have hsgn : restartSign (sideWindow W s) (baseMean W s) (sg b) (baseField J W s) (a₀ ++ [j] ++ [i]) =
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (a₀ ++ [j])).mean - baseMean W s := by
      unfold restartSign
      rw [ite_eq_right (by simp), List.dropLast_concat]
    rw [hsgn]
    have hp' := hp
    have ha' := hact
    rw [e2] at hp' ha' ⊢
    obtain ⟨hp1, ha1, -⟩ := next_index hp'
    have hH := C.nice false W hW s hJ (a₀ ++ [j]) hp1 ha1
    rw [e1] at hp' ha' ⊢
    rw [e1] at hp1
    obtain ⟨hp0, ha0, -⟩ := next_index hp1
    have hN := C.nice false W hW s hJ a₀ hp0 ha0
    have hH' : Nice (nextHalf (baseMean W s) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a₀) j) := by
      rw [← e1]; exact hH
    exact st_step C hW hN (ih a₀ hlen hp0 ha0) hp' ha' hH'

/-- The first clause: the drawn half-layers lie on the carpet. -/
theorem drawn_sub (n : ℕ) : pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) n ⊆
    sideCarpet (walls false J) W s := by
  have hN : Nice (sideNode J W s) := C.nice false W hW s hJ [] rfl rfl
  have hsub : drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) n ⊆ (FF (sideNode J W s)).trace := by
    refine closure_minimal (union_subset hN.two.F.frontier (iUnion_subset fun a => iUnion_subset fun _ =>
      iUnion_subset fun hl => ?_)) (FF (sideNode J W s)).closed.isClosed
    obtain ⟨m, hm⟩ := Nat.even_or_odd' a.length
    rcases hm with hm | hm
    · have hS := st_all C hW hJ hP hA m a hm hl.1 hl.2
      have hNa := C.nice false W hW s hJ a hl.1 hl.2
      exact (half_sub_full hNa.comp).trans hS.under.sub
    · rcases List.eq_nil_or_concat a with h0 | ⟨a₀, j, h0⟩
      · rw [h0] at hm; simp at hm
      rw [List.concat_eq_append] at h0
      subst h0
      have hlen : a₀.length = 2 * m := by simp at hm; omega
      have e1 : sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (a₀ ++ [j]) = nextHalf (baseMean W s)
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a₀) j := P214.sweepNode_append_singleton _ _ _ _ _
      have hl1 := hl.1
      rw [e1] at hl1
      obtain ⟨hp0, ha0, hj⟩ := next_index hl1
      have hS := st_all C hW hJ hP hA m a₀ hlen hp0 ha0
      have hNa := C.nice false W hW s hJ a₀ hp0 ha0
      have key : (HL (nextHalf (baseMean W s) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a₀) j)).trace ⊆
        (FF (sideNode J W s)).trace := (child_sub_full hNa.comp hj).trans hS.under.sub
      rw [← e1] at key
      exact key
  refine (image_mono hsub).trans ?_
  rw [C.car false W hW s]
  exact sdiff_subset
end

/-- The three clauses at one live even node. -/
theorem node_clauses {J : AuxiliaryField} (C : Ctx J) {W : Wall} (hW : Occurs (walls false J) W) {s : Side}
    (hJ : IsJordanWindow (sideWindow W s)) {N : HalfNode} (hN : Nice N) {c τ : ℝ} {T : PlaneField}
    (h : St (walls true J) (sideNode J W s) N c τ T) (hp : N.present = true) (ha : N.active = true)
    (hnice : ∀ j, (nextHalf c N j).present = true → (nextHalf c N j).active = true → Nice (nextHalf c N j))
    (hnice2 : ∀ j i, (nextHalf c (nextHalf c N j) i).present = true → (nextHalf c (nextHalf c N j) i).active = true →
      Nice (nextHalf c (nextHalf c N j) i)) :
    (∀ i, (nextHalf c N i).present = true → (nextHalf c N i).mean = c - τ →
      ∃ V, Occurs (walls true J) V ∧ V.loop.trace = frontier (onSphere (nextHalf c N i).domain) ∧
        (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty) ∧
    (∀ b, CanonicalCrosscut N b → ∃ V, Occurs (walls true J) V ∧ b.trace ⊆ V.loop.trace) ∧
    ∀ V, DirectChild (walls false J) W s V → (HitByCanonicalCrosscut N V ↔
      ∃ i j, ((nextHalf c (nextHalf c N i) j).present = true ∧ (nextHalf c (nextHalf c N i) j).active = false) ∧
        V.loop.trace = frontier (onSphere (nextHalf c (nextHalf c N i) j).domain)) := by
  have hS1 := C.val true
  have hS0 := C.val false
  have hWv := P202.valid_of hS0 hW
  obtain ⟨b, hb⟩ : ∃ b, sg b = -τ := by
    rcases h.sign with h | h
    · exact ⟨true, by rw [h]; simp [sg]⟩
    · exact ⟨false, by rw [h]; simp [sg]⟩
  have hE : ∀ i, CellIndex N.domain (HL N) i → (ch N i).mean = N.mean + sg b → EW (walls true J) (ch N i).domain :=
    fun i hi hm => (h.kv i hi).1 (by rw [hm, hb]; ring)
  refine ⟨fun i hpi hm => ?_, fun a ha => crosscut_wall hS1 hN.two hN.link h.bdd hE ha, fun V hV => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, hi⟩ := next_index hpi
    obtain ⟨V, hV, q, he⟩ := (h.kv i hi).1 (by rw [h.mean]; exact hm)
    have ht := trace_of_side' (P202.valid_of hS1 hV) he
    refine ⟨V, hV, ht, ?_⟩
    obtain ⟨u, hu, huN⟩ := not_subset.1 (hN.reach i hi)
    have hsub : points (ch N i).domain ⊆ points N.domain := P202.cell_le' _ _ _
    refine ⟨pt u, ?_, P212.frontier_pt (mem_front (closure_mono hsub hu) huN)⟩
    rw [ht]; exact P212.frontier_pt (mem_front hu fun h => huN (hsub h))
  · rintro ⟨a, hac, x, ⟨hxa, hxV⟩, hxN⟩
    obtain ⟨z, hz, rfl⟩ := hxN
    have hzA : z ∈ (HL N).trace := pt_mem.1 (hac.2 hxa)
    have hVv := P202.valid_of hS0 hV.1
    obtain ⟨t, ht⟩ := exists_inner hS0 hWv hV
    obtain ⟨m, hm, e⟩ := child_cell hS0 hWv hJ.2 (C.car false W hW s) hV ht
    have hVe : V.side t = onSphere (cell (sideWindow W s) (FF (sideNode J W s)) m) := by
      rw [← e, side_eq_onSphere hVv (bounded_no_pole hWv hJ.2) ht]
    set E := cell (sideWindow W s) (FF (sideNode J W s)) m with hEdef
    have hbE : Bornology.IsBounded (points E) := hJ.2.subset (P202.cell_le' _ _ _)
    have hzE : z ∈ closure (points E) := by
      rw [trace_of_side hVv hbE hVe] at hxV
      exact frontier_subset_closure (pt_mem.1 hxV)
    have hEoff : points E ⊆ (sideWindow W s : Set ℂ) \ (FF (sideNode J W s)).trace := P214.cell_subset _ _ _
    -- the cell lies in the node
    have hEN : points E ⊆ points N.domain := by
      by_contra hne
      obtain ⟨w, hw, hwN⟩ := not_subset.1 hne
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hzE _ (N.domain.isOpen.mem_nhds hz)
      obtain ⟨y, hy, hy'⟩ := meets_frontier (cell_preconn _ _ m) N.domain.isOpen ⟨v, hv', hv⟩ ⟨w, hw, hwN⟩
      exact (hEoff hy).2 (h.under.sub (hN.two.F.frontier hy'))
    obtain ⟨n, hn, e1⟩ := h.under.down m hm hEN
    have e1' : E = cell N.domain (FF N) n := e1
    rw [e1'] at hEN hzE hVe
    obtain ⟨j, i, hj, hi, hs⟩ := locate hN.comp hn
    have hl := live_one hp ha h.mean hN.two hj
    have hpi : (nextHalf c (nextHalf c N j) i).present = true := decide_eq_true ⟨hl.1, hl.2, hi⟩
    by_cases hmi : (ch (ch N j) i).mean = N.mean
    · exfalso
      obtain ⟨l, hl1, e2⟩ := in_ret hN.comp hN.kids hj hi hmi hn hs
      have hact : (nextHalf c (nextHalf c N j) i).active = true := by
        have hmi' : (nextHalf c (nextHalf c N j) i).mean = c := hmi.trans h.mean
        refine decide_eq_true ⟨⟨hl.1, hl.2, hi⟩, fun h => ?_, fun h => ?_⟩
        · have h' : (nextHalf c (nextHalf c N j) i).mean = c - 2 := h
          rw [hmi'] at h'; linarith
        · have h' : (nextHalf c (nextHalf c N j) i).mean = c + 2 := h
          rw [hmi'] at h'; linarith
      have hr := (hnice2 j i hpi hact).rim l hl1
      have h3 : z ∈ points (ch (ch N j) i).domain := hr (by rw [e2] at hzE; exact hzE)
      have h4 : z ∈ points (ch N j).domain := P202.cell_le' _ _ _ h3
      exact (P214.cell_subset N.domain (HL N) j h4).2 hzA
    · refine ⟨j, i, ⟨hpi, ?_⟩, ?_⟩
      · by_contra hact
        rw [Bool.not_eq_false] at hact
        have h3 := (of_decide_eq_true hact : _ ∧ _ ∧ _).2
        have h3a : (ch (ch N j) i).mean ≠ c - 2 := h3.1
        have h3b : (ch (ch N j) i).mean ≠ c + 2 := h3.2
        have h1 := ch_mean hN.two hj
        have h2 := ch_mean (hN.kids j hj).1 hi
        rw [h.mean] at h1 hmi
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
        · exact h3a (by rw [h2]; ring)
        · exact hmi (by rw [h2]; ring)
        · exact hmi (by rw [h2]; ring)
        · exact h3b (by rw [h2]; ring)
      · rw [in_term hN.comp hN.kids hj hi hmi hn hs] at hVe
        exact trace_of_side' hVv hVe
  · rintro ⟨j, i, ⟨hpi, hai⟩, ht⟩
    obtain ⟨hp1, ha1, hi⟩ := next_index hpi
    obtain ⟨-, -, hj⟩ := next_index hp1
    have hmi : (ch (ch N j) i).mean ≠ N.mean := fun hm => by
      have hm' : (nextHalf c (nextHalf c N j) i).mean = c := hm.trans h.mean
      have : (nextHalf c (nextHalf c N j) i).active = true := by
        refine decide_eq_true ⟨⟨hp1, ha1, hi⟩, fun h => ?_, fun h => ?_⟩
        · have h' : (nextHalf c (nextHalf c N j) i).mean = c - 2 := h
          rw [hm'] at h'; linarith
        · have h' : (nextHalf c (nextHalf c N j) i).mean = c + 2 := h
          rw [hm'] at h'; linarith
      rw [this] at hai; exact Bool.noConfusion hai
    obtain ⟨n, hn, e⟩ := term_cell hN.comp hN.kids hj hi hmi
    have hrim : closure (points (ch (ch N j) i).domain) ⊆ points N.domain := by rw [e]; exact hN.rim n hn
    obtain ⟨u, hu, huH⟩ := not_subset.1 ((hnice j hp1 ha1).reach i hi)
    have hu' : u ∈ closure (points (ch (ch N j) i).domain) := hu
    have huH' : u ∉ points (ch N j).domain := huH
    have hsub : points (ch (ch N j) i).domain ⊆ points (ch N j).domain := P202.cell_le' _ _ _
    have huA : u ∈ (HL N).trace := frontier_cell hN.two.A.frontier j (mem_front (closure_mono hsub hu') huH')
    obtain ⟨a, hac, hua⟩ := exists_canonical hS1 hN.two hN.link h.bdd hE (hrim hu') huA
    refine ⟨a, hac, pt u, ⟨hua, ?_⟩, ⟨u, hrim hu', rfl⟩⟩
    rw [ht]
    exact P212.frontier_pt (W := (ch (ch N j) i).domain) (mem_front hu' fun h => huH' (hsub h))

end CriticalFK.P211
