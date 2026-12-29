import CriticalFK.P211SweepFresh

/-! P211: `D6_6_kernel` from U6.1a and U6.2a. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

variable {U : Window} {c : ℝ} {h : Fld U}

theorem present_split {a : List ℕ} {i : ℕ} (hp : (sweepNode U c h (a ++ [i])).present = true) :
    h ∈ alv U c a ∧ CellIndex (dom U c a h) (rec' U c a h) i ∧
      (sweepNode U c h (a ++ [i])).domain = cell (dom U c a h) (rec' U c a h) i ∧
      (sweepNode U c h (a ++ [i])).mean = (rec' U c a h).label i / heightGap := by
  rw [P214.sweepNode_append_singleton] at hp ⊢
  have ha : h ∈ alv U c a := P214.nextHalf_present_parent _ _ _ hp
  rw [dom, rec', ite_eq_left ha, ite_eq_left ha]
  simp only [nextHalf, decide_eq_true_eq] at hp ⊢
  exact ⟨ha, hp.2.2, trivial, trivial⟩

theorem prefix_alv {a b : List ℕ} (hb : b ≠ []) (hp : (sweepNode U c h (a ++ b)).present = true) : h ∈ alv U c a := by
  induction b using List.reverseRecOn with
  | nil => exact absurd rfl hb
  | append_singleton b i ih =>
    rw [← List.append_assoc] at hp
    have h1 := (present_split hp).1
    rcases eq_or_ne b [] with rfl | hb'
    · simpa using h1
    · exact ih hb' h1.1

theorem closure_disj {X : Type} [TopologicalSpace X] {A B : Set X} (hA : IsOpen A) (h : Disjoint A B) :
    Disjoint A (closure B) := h.closure_right hA

/-- The frontier of a cell lies in the layer. -/
theorem frontier_cell {V : Window} {A : Layer} (hA : frontier (points V) ⊆ A.trace) (i : ℕ) :
    frontier (points (cell V A i)) ⊆ A.trace := by
  intro z hz
  by_contra hzA
  have hzV : z ∈ closure (points V) := closure_mono (P202.cell_le' V A i) (frontier_subset_closure hz)
  by_cases hV : z ∈ points V
  · obtain ⟨j, hj⟩ := P202.exists_cell ⟨hV, hzA⟩
    obtain ⟨w, hw, hwi⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ (cell V A j).isOpen hj
    have hij := P202.cell_unique hw hwi
    subst hij
    exact hz.2 ((cell V A j).isOpen.interior_eq.symm ▸ hj)
  · exact hzA (hA ⟨hzV, fun hi => hV (interior_subset hi)⟩)

theorem cell_nonempty {V : Window} {A : Layer} {i : ℕ} (hi : CellIndex V A i) :
    rationalPoint i ∈ points (cell V A i) := by
  have hm : rationalPoint i ∈ points (P202.offL V A) := by rw [P202.points_offL]; exact hi.1
  rw [P202.cell_of_index hi]; exact MoT.S05M2.mem_cpt hm

theorem cell_preconn (V : Window) (A : Layer) (i : ℕ) : IsPreconnected (points (cell V A i)) := by
  by_cases hi : CellIndex V A i
  · rw [P202.cell_of_index hi]; exact isPreconnected_connectedComponentIn
  · rw [P202.cell_of_not hi]; exact isPreconnected_empty

/-- An open connected set off the layer, with frontier in the layer, is a cell. -/
theorem is_cell {V : Window} {A : Layer} {E : Window} (hE : (points E).Nonempty) (hc : IsPreconnected (points E))
    (hEV : points E ⊆ points V) (hd : Disjoint (points E) A.trace) (hf : frontier (points E) ⊆ A.trace) :
    ∃ n, CellIndex V A n ∧ E = cell V A n := by
  obtain ⟨x, hx⟩ := hE
  have hxo : ∀ y ∈ points E, y ∈ points V \ A.trace := fun y hy => ⟨hEV hy, disjoint_left.1 hd hy⟩
  obtain ⟨n, hn⟩ := P202.exists_cell (hxo x hx)
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, TopologicalSpace.Opens.ext (Subset.antisymm ?_ ?_)⟩
  · have h1 : points E ⊆ connectedComponentIn (points (P202.offL V A)) x :=
      hc.subset_connectedComponentIn hx fun y hy => by rw [P202.points_offL]; exact hxo y hy
    have hn' := hn
    rw [P202.cell_of_index hi] at hn' ⊢
    have h2 : connectedComponentIn (points (P202.offL V A)) (rationalPoint n) =
        connectedComponentIn (points (P202.offL V A)) x := connectedComponentIn_eq hn'
    show points E ⊆ connectedComponentIn (points (P202.offL V A)) (rationalPoint n)
    rw [h2]; exact h1
  · intro y hy
    by_contra hyE
    obtain ⟨w, hw, hwf⟩ := meets_frontier (cell_preconn V A n) E.isOpen ⟨x, hn, hx⟩ ⟨y, hy, hyE⟩
    exact (P214.cell_subset V A n hw).2 (hf hwf)

theorem rec_subset_full (hid : closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace) {a : List ℕ}
    (ha : h ∈ alv U c a) : (rec' U c a h).trace ⊆ (fullLayer U c h).trace := by
  rw [← hid, rec', ite_eq_left ha]
  intro z hz
  refine subset_closure (mem_iUnion.2 ⟨a.length + 1, subset_closure (Or.inr ?_)⟩)
  exact mem_iUnion₂.2 ⟨a, Nat.lt_succ_self _, mem_iUnion.2 ⟨ha, hz⟩⟩

/-- A terminal domain misses every layer of the sweep. -/
theorem terminal_disj (hg : ∀ a : List ℕ, h ∈ alv U c a →
      DW (dom U c a h) ∧ Good (dom U c a h) (rec' U c a h) (men U c a h) heightGap heightGap)
    {a : List ℕ} (ha : IsTerminal U c h a) {e : List ℕ} (he : h ∈ alv U c e) :
    Disjoint (points (sweepNode U c h a).domain) (rec' U c e h).trace := by
  have hde : dom U c e h = (sweepNode U c h e).domain := ite_eq_left he
  have hcl : (rec' U c e h).trace ⊆ closure (points (sweepNode U c h e).domain) := hde ▸ (hg e he).2.closure
  have hna : h ∉ alv U c a := fun hc => by have := hc.2; rw [ha.2] at this; exact Bool.false_ne_true this
  suffices hs : Disjoint (points (sweepNode U c h a).domain) (points (sweepNode U c h e).domain) ∨
      Disjoint (points (sweepNode U c h a).domain) (rec' U c e h).trace by
    rcases hs with hs | hs
    · exact (closure_disj (sweepNode U c h a).domain.isOpen hs).mono_right hcl
    · exact hs
  rcases le_or_gt a.length e.length with hl | hl
  · left
    have h1 : e = e.take a.length ++ e.drop a.length := (List.take_append_drop _ _).symm
    have hlen : (e.take a.length).length = a.length := by simp [hl]
    have hp' : (sweepNode U c h (e.take a.length)).present = true := by
      rcases eq_or_ne (e.drop a.length) [] with h0 | h0
      · rw [h0, List.append_nil] at h1; rw [← h1]; exact he.1
      · exact (prefix_alv h0 (h1 ▸ he.1)).1
    have hne : a ≠ e.take a.length := fun hc => by
      rcases eq_or_ne (e.drop a.length) [] with h0 | h0
      · rw [h0, List.append_nil, ← hc] at h1; exact hna (h1 ▸ he)
      · exact hna (hc ▸ prefix_alv h0 (h1 ▸ he.1))
    have hsub : points (sweepNode U c h e).domain ⊆ points (sweepNode U c h (e.take a.length)).domain := by
      conv_lhs => rw [h1]
      exact P214.sweepNode_domain_subset U c h _ _
    exact disjoint_left.2 fun z hz hz' => hne
      (P214.sweepNode_address_unique U c h _ _ hlen.symm ha.1 hp' z hz (hsub hz'))
  · obtain ⟨j, r, hjr⟩ : ∃ j r, a.drop e.length = j :: r := List.exists_cons_of_ne_nil (by simp [hl])
    have h1 : a = a.take e.length ++ (j :: r) := by rw [← hjr]; exact (List.take_append_drop _ _).symm
    have hlen : (a.take e.length).length = e.length := by simp [hl.le]
    have hp' := prefix_alv (a := a.take e.length) (b := j :: r) (by simp) (h1 ▸ ha.1)
    by_cases heq : a.take e.length = e
    · right
      have h2 : a = (e ++ [j]) ++ r := by rw [heq] at h1; simpa using h1
      have hpj : (sweepNode U c h (e ++ [j])).present = true := by
        rcases eq_or_ne r [] with h0 | h0
        · rw [h0, List.append_nil] at h2; rw [← h2]; exact ha.1
        · exact (prefix_alv h0 (h2 ▸ ha.1)).1
      have h3 := (present_split hpj).2.2.1
      have hsub : points (sweepNode U c h a).domain ⊆ points (sweepNode U c h (e ++ [j])).domain := by
        conv_lhs => rw [h2]
        exact P214.sweepNode_domain_subset U c h _ _
      refine disjoint_left.2 fun z hz hz' => ?_
      have h4 := hsub hz
      rw [h3] at h4
      exact (P214.cell_subset _ _ _ h4).2 hz'
    · left
      have hsub : points (sweepNode U c h a).domain ⊆ points (sweepNode U c h (a.take e.length)).domain := by
        conv_lhs => rw [h1]
        exact P214.sweepNode_domain_subset U c h _ _
      exact disjoint_left.2 fun z hz hz' => heq
        (P214.sweepNode_address_unique U c h _ _ hlen hp'.1 he.1 z (hsub hz) hz')

theorem terminal_cell (hg : ∀ a : List ℕ, h ∈ alv U c a →
      DW (dom U c a h) ∧ Good (dom U c a h) (rec' U c a h) (men U c a h) heightGap heightGap)
    (hid : closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace)
    {a : List ℕ} (ha : IsTerminal U c h a) :
    ∃ n, CellIndex U (fullLayer U c h) n ∧ (sweepNode U c h a).domain = cell U (fullLayer U c h) n := by
  obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := by
    rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
    · subst h0; exact absurd ha.2 (by simp [sweepNode, rootNode])
    · exact ⟨b, i, by simpa using h0⟩
  obtain ⟨hb, hi, hd, -⟩ := present_split ha.1
  have hO : IsOpen (points (sweepNode U c h (b ++ [i])).domain) := (sweepNode U c h (b ++ [i])).domain.isOpen
  have hU := P214.sweepNode_domain_subset_root U c h (b ++ [i])
  have h1 : Disjoint (points (sweepNode U c h (b ++ [i])).domain) (fullLayer U c h).trace := by
    rw [← hid]
    refine closure_disj hO (disjoint_iUnion_right.2 fun n => closure_disj hO (disjoint_union_right.2 ⟨?_, ?_⟩))
    · refine disjoint_left.2 fun z hz hz' => hz'.2 ?_
      exact U.isOpen.interior_eq.symm ▸ hU hz
    · refine disjoint_iUnion_right.2 fun e => disjoint_iUnion_right.2 fun _ => disjoint_iUnion_right.2 fun he => ?_
      have h2 := terminal_disj hg ha (e := e) he
      rwa [rec', ite_eq_left (show h ∈ alv U c e from he)] at h2
  refine is_cell ?_ ?_ hU h1 ?_
  · rw [hd]; exact ⟨_, cell_nonempty hi⟩
  · rw [hd]; exact cell_preconn _ _ _
  · rw [hd]
    exact (frontier_cell (hg b hb).2.frontier i).trans (rec_subset_full hid hb)

theorem labels (hg : ∀ a : List ℕ, h ∈ alv U c a →
      DW (dom U c a h) ∧ Good (dom U c a h) (rec' U c a h) (men U c a h) heightGap heightGap) (a : List ℕ) (i : ℕ)
    (hp : (sweepNode U c h (a ++ [i])).present = true) :
    (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean - 1 ∨
      (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean + 1 := by
  obtain ⟨ha, hi, -, hm⟩ := present_split hp
  have h1 := (hg a ha).2.lab i hi
  have h2 : men U c a h = (sweepNode U c h a).mean * heightGap := ite_eq_left ha
  have hg0 := gap_pos.ne'
  rw [hm]
  rcases h1 with h1 | h1
  · left; rw [h1, h2]; field_simp
  · right; rw [h1, h2]; field_simp

theorem parity (hl : ∀ a i, (sweepNode U c h (a ++ [i])).present = true →
      (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean - 1 ∨
      (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean + 1) (a : List ℕ) (ha : h ∈ alv U c a) :
    (Even a.length → (sweepNode U c h a).mean = c) ∧
      (¬ Even a.length → (sweepNode U c h a).mean = c - 1 ∨ (sweepNode U c h a).mean = c + 1) := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun h0 => absurd (by simp) h0⟩
  | append_singleton a i ih =>
    obtain ⟨hb, h2, h3, h4⟩ := mem_alv_succ.1 ha
    have hm := (present_split ha.1).2.2.2
    rw [← hm] at h3 h4
    obtain ⟨i1, i2⟩ := ih hb
    have hlen : (a ++ [i]).length = a.length + 1 := by simp
    rw [hlen, Nat.even_add_one]
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rcases i2 h0 with h5 | h5 <;> rcases hl a i ha.1 with h6 | h6 <;> rw [h5] at h6
      · exact absurd (h6.trans (by ring)) h3
      · rw [h6]; ring
      · rw [h6]; ring
      · exact absurd (h6.trans (by ring)) h4
    · have h5 := hl a i ha.1; rwa [i1 (not_not.1 h0)] at h5

/-- **D6.6, labels and fresh kernels.** From U6.1a only the first clause (`TwoValuedFamilySpec`), from
U6.2a only the last one (the closed union of the drawn half-layers is the full layer). -/
theorem D6_6_kernel_of (h1 : S10.U6_1a) (h2 : S10.U6_2a) : S10.D6_6_kernel := by
  intro U hU c
  have hD := dw_of_jordan hU
  refine ⟨sweepFresh_of h1.1 hD, ?_⟩
  filter_upwards [nodes_good (c := c) h1.1 hD, h2 U hU c _ Measure.AbsolutelyContinuous.rfl] with h hg hh
  have hl := labels hg
  exact ⟨hl, fun a ha => terminal_cell hg hh.2.2 ha, fun a he hp ha => (parity hl a ⟨hp, ha⟩).1 he⟩

end CriticalFK.P211
#print axioms CriticalFK.P211.D6_6_kernel_of
