import CriticalFK.P2111Jump
import CriticalFK.P1996Plan

/-! P2080: `P1996.Gap3`, different spots show different sets. One good sample (`P2111.Ok`), all addresses and all times.
A child b of a has positive nodes m of any depth below it; the inner part of the limit cell of m is not empty and does not meet the limit cell of a caller which is not
comparable to m (`P2111.off_limit`). So, if the closure of children of a' covers the cell of b, one of these children is an initial piece of m. With two children of a this gives that a' is an
initial piece of a, and by symmetry a = a'; then the two sets of children are equal. Births are dense and each child has one time of birth, so the times are equal. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2080
open I01 S08 S48 P1587 P1761 P2111 P1153
open P598 (core rest kid BornAt nodeAt lifeOf)
open P2036 (nd)
open P1822 (Node)
open P1996 (Spot IsSpan IsRest span)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The inner part of the cell of a positive node m does not meet the cell of a caller which has no dart of m. -/
theorem inner_apart (O : Ok x ω) {m b : S12.Address} (hm : Node (x.primary.limit ω).tree m) (hp : Parted b m) :
    Disjoint (interior (rawCore (surfaceInput x ω) m)) (rawCore (surfaceInput x ω) b) := by
  have H := O.sound
  refine disjoint_left.2 fun z hz h1 => ?_
  rw [← P1473.limit_core H b] at h1
  refine disjoint_left.1 (off_limit H hm (A := fun j => ((finiteCaller (x.primary.finite j ω) b).map (·.disk.cell)).getD ∅) ?_) hz ?_
  · filter_upwards [ringed_ev H hm, H.fine.full b] with j ⟨c, L, hc, hL⟩ ⟨d, hd, hpos⟩ c' hc'
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    rw [hd]
    exact off_of hL (hp _ _ _ hd hc) fun h0 => absurd h0 hpos.ne'
  · refine (upper_congr (.of_forall fun j => ?_)).subset h1
    unfold finitePrimaryCell
    cases finiteCaller (x.primary.finite j ω) b <;> simp

/-- A positive node of any depth below (s,l). -/
theorem deep_node (O : Ok x ω) (s : Bool) (l : List ℕ) (N : ℕ) : ∃ e : List ℕ, N ≤ e.length ∧ Node (x.primary.limit ω).tree (sideAddress s (l ++ e)) := by
  obtain ⟨n, w, h1, h2⟩ := O.fit.sam.kid (sideAddress s (l ++ List.replicate N 0))
  rw [P1479.child_address, List.append_assoc] at h1
  refine ⟨List.replicate N 0 ++ [n], by simp, ?_, ?_, w, h1, h2⟩ <;> cases s <;> cases l <;> cases N <;> simp [sideAddress, List.replicate_succ]

/-- **Cover.** If children of (s',l') cover the cell of (s,l), then one of them is an initial piece of a descendant of (s,l). -/
theorem cover (O : Ok x ω) {s s' : Bool} {l l' : List ℕ} {T : Set ℕ}
    (h : rawCore (surfaceInput x ω) (sideAddress s l) ⊆ closure (⋃ i ∈ T, rawCore (surfaceInput x ω) (sideAddress s' (l' ++ [i])))) :
    s' = s ∧ ∃ e, ∃ i ∈ T, l' ++ [i] <+: l ++ e := by
  obtain ⟨e, he, hm⟩ := deep_node O s l (l'.length + 1)
  obtain ⟨z, hz⟩ := inner_ne O.sound hm
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h (core_sub O.sound s l e (interior_subset hz))) _ isOpen_interior hz
  obtain ⟨i, hi, hy'⟩ := mem_iUnion₂.1 hy'
  by_cases hc : (s', (l' ++ [i]).take (l'.length + 1)) = (s, (l ++ e).take (l'.length + 1))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
    refine ⟨h1, e, i, hi, ?_⟩
    have h2 : (l' ++ [i]).take (l'.length + 1) = (l ++ e).take (l'.length + 1) := h2
    rw [List.take_of_length_le (by simp)] at h2
    rw [h2]; exact List.take_prefix _ _
  · exact (disjoint_left.1 (inner_apart O hm (parted_of (l'.length + 1) (by simp) (by simp; omega) hc)) hy hy').elim

/-- The cells of the children with numbers in T. -/
def cells (x : RawSurfaceData Ω) (ω : Ω) (s : Bool) (l : List ℕ) (T : Set ℕ) : Set ST1.Sphere :=
  closure (⋃ i ∈ T, rawCore (surfaceInput x ω) (sideAddress s (l ++ [i])))

theorem cells_prefix (O : Ok x ω) {s s' : Bool} {l l' : List ℕ} {T T' : Set ℕ} (hT : T.Nontrivial) (h : cells x ω s l T ⊆ cells x ω s' l' T') : s' = s ∧ l' <+: l := by
  have hin : ∀ i ∈ T, rawCore (surfaceInput x ω) (sideAddress s (l ++ [i])) ⊆ cells x ω s' l' T' := fun i hi =>
    ((subset_biUnion_of_mem (u := fun i => rawCore (surfaceInput x ω) (sideAddress s (l ++ [i]))) hi).trans subset_closure).trans h
  obtain ⟨i, hi, j, hj, hij⟩ := hT
  obtain ⟨hs, e, i', -, h1⟩ := cover O (hin i hi)
  obtain ⟨-, f, j', -, h2⟩ := cover O (hin j hj)
  refine ⟨hs, ?_⟩
  have h1 := (List.prefix_append l' [i']).trans h1
  have h2 := (List.prefix_append l' [j']).trans h2
  by_cases hl : l'.length ≤ l.length
  · rw [List.append_assoc] at h1
    exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hl
  · have h3 : l ++ [i] <+: l' := List.prefix_of_prefix_length_le (List.prefix_append _ e) h1 (by simp; omega)
    have h4 := h3.trans h2
    rw [List.append_assoc, List.prefix_append_right_inj] at h4
    exact absurd (by simpa using h4) hij

/-- **Different sets of children show different sets.** -/
theorem cells_inj (O : Ok x ω) {s s' : Bool} {l l' : List ℕ} {T T' : Set ℕ} (hT : T.Nontrivial) (hT' : T'.Nontrivial) (h : cells x ω s l T = cells x ω s' l' T') :
    s = s' ∧ l = l' ∧ T = T' := by
  obtain ⟨rfl, h1⟩ := cells_prefix O hT h.subset
  obtain ⟨-, h2⟩ := cells_prefix O hT' h.symm.subset
  obtain rfl := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
  have key : ∀ {T T' : Set ℕ}, cells x ω s' l T ⊆ cells x ω s' l T' → T ⊆ T' := fun {T T'} h i hi => by
    obtain ⟨-, e, j, hj, h3⟩ := cover O (((subset_biUnion_of_mem (u := fun i => rawCore (surfaceInput x ω) (sideAddress s' (l ++ [i]))) hi).trans subset_closure).trans h)
    rw [List.append_assoc, List.prefix_append_right_inj] at h3
    obtain rfl : j = i := by simpa using h3
    exact hj
  exact ⟨rfl, rfl, (key h.subset).antisymm (key h.symm.subset)⟩

/-! ### Times -/

/-- The children of a which are born at a time in Q. -/
def born (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (Q : ℝ≥0 → Prop) : Set ℕ := {i | ∃ k τ, BornAt (surfaceInput x ω) a i k τ ∧ Q τ}

/-- Births are dense. -/
theorem birth (O : Ok x ω) (a : S12.Address) {u w : ℝ≥0} (h : u < w) (hw : (w : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a)) :
    ∃ i k τ, BornAt (surfaceInput x ω) a i k τ ∧ u < τ ∧ τ < w := by
  have F := P2066.facts_of O.fit
  have h1 : (w : ℝ) ≤ (lifeOf (nd (surfaceInput x ω) a)).toReal := by
    rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono (F.tree.top a) hw.le
  obtain ⟨σ, h2, h0, -⟩ := O.both a _ (tree_at O a) true u w h h1
  obtain ⟨i, hi⟩ := F.tree.jump a σ h0
  obtain ⟨k, hk⟩ := F.born_of h0 hi
  exact ⟨i, k, σ, hk, h2.1, h2.2⟩

/-- A child is born once. -/
theorem once (O : Ok x ω) {a : S12.Address} {i : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0} (h : BornAt (surfaceInput x ω) a i k τ) (h' : BornAt (surfaceInput x ω) a i k' τ') : τ = τ' := by
  have F := P2066.facts_of O.fit
  exact F.tree.ties a τ τ' (F.jump_of h).1 ((F.jump_of h).2.symm.trans (F.jump_of h').2)

theorem born_nontrivial (O : Ok x ω) (a : S12.Address) {Q : ℝ≥0 → Prop} {u w : ℝ≥0} (h : u < w) (hw : (w : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a))
    (hQ : ∀ τ, u < τ → τ < w → Q τ) : (born x ω a Q).Nontrivial := by
  obtain ⟨i, k, τ, h1, h2, h3⟩ := birth O a h hw
  obtain ⟨i', k', τ', h4, h5, h6⟩ := birth O a h2 ((ENNReal.coe_lt_coe.2 h3).trans hw)
  refine ⟨i, ⟨k, τ, h1, hQ τ h2 h3⟩, i', ⟨k', τ', h4, hQ τ' h5 (h6.trans h3)⟩, ?_⟩
  rintro rfl
  exact h6.ne (once O h4 h1)

theorem born_times (O : Ok x ω) {a : S12.Address} {Q Q' : ℝ≥0 → Prop} (h : born x ω a Q ⊆ born x ω a Q') {i k τ} (hb : BornAt (surfaceInput x ω) a i k τ) (hq : Q τ) : Q' τ := by
  obtain ⟨k', τ', h1, h2⟩ := h ⟨k, τ, hb, hq⟩
  rwa [once O hb h1]

/-- The first time is seen from the children. -/
theorem start_le (O : Ok x ω) {a : S12.Address} {Q Q' : ℝ≥0 → Prop} {s s' t : ℝ≥0} (h : born x ω a Q ⊆ born x ω a Q') (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a))
    (hQ : ∀ τ, s < τ → τ < t → Q τ) (hQ' : ∀ τ, Q' τ → s' < τ) : s' ≤ s := by
  by_contra hs
  obtain ⟨i, k, τ, h1, h2, h3⟩ := birth O a (lt_min hst (not_le.1 hs)) ((ENNReal.coe_le_coe.2 (min_le_left t s')).trans_lt ht)
  exact ((hQ' τ (born_times O h h1 (hQ τ h2 (h3.trans_le (min_le_left _ _))))).trans (h3.trans_le (min_le_right _ _))).false

/-- The second time is seen from the children. -/
theorem stop_le (O : Ok x ω) {a : S12.Address} {Q Q' : ℝ≥0 → Prop} {s t t' : ℝ≥0} (h : born x ω a Q ⊆ born x ω a Q') (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) a))
    (hQ : ∀ τ, s < τ → τ < t → Q τ) (hQ' : ∀ τ, Q' τ → τ < t') : t ≤ t' := by
  by_contra hs
  obtain ⟨i, k, τ, h1, h2, h3⟩ := birth O a (max_lt hst (not_le.1 hs)) ht
  exact (((le_max_right s t').trans_lt h2).trans (hQ' τ (born_times O h h1 (hQ τ ((le_max_left _ _).trans_lt h2) h3)))).false

/-! ### Spots -/

/-- The set of children of a with births in Q, in the chart `marks`, shows a and the children. -/
theorem shown_inj (O : Ok x ω) {a a' : S12.Address} {Q Q' : ℝ≥0 → Prop} (hT : (born x ω a Q).Nontrivial) (hT' : (born x ω a' Q').Nontrivial)
    (h : closure (⋃ i ∈ born x ω a Q, core .marks (surfaceInput x ω) (kid a i)) = closure (⋃ i ∈ born x ω a' Q', core .marks (surfaceInput x ω) (kid a' i))) :
    a = a' ∧ born x ω a Q = born x ω a' Q' := by
  have e : ∀ (a : S12.Address) (T : Set ℕ), closure (⋃ i ∈ T, core .marks (surfaceInput x ω) (kid a i)) =
      gaugeMap .marks (surfaceInput x ω).2.1.1.1 '' cells x ω (P661.sideOf a).1 (P661.sideOf a).2 T := fun a T => by
    unfold cells
    rw [Homeomorph.image_closure, image_iUnion₂]
    simp only [core_eq, P2066.kid_child, ← P1479.child_address, P661.sideAddress_sideOf]
  rw [e, e] at h
  obtain ⟨h1, h2, h3⟩ := cells_inj O hT hT' ((gaugeMap .marks (surfaceInput x ω).2.1.1.1).injective.image_injective h)
  exact ⟨by rw [← P661.sideAddress_sideOf a, h1, h2, P661.sideAddress_sideOf], h3⟩

theorem node_nd (O : Ok x ω) {a : S12.Address} {p} (h : nodeAt (surfaceInput x ω) a = some p) : p = nd (surfaceInput x ω) a :=
  Option.some.inj (h.symm.trans ((P2066.facts_of O.fit).node_at a))

/-- **One good sample.** -/
theorem unique_of (O : Ok x ω) : P1996.Unique (surfaceInput x ω) := by
  constructor
  · rintro ⟨a, s, t⟩ ⟨a', s', t'⟩ ⟨p, h1, h2, h3⟩ ⟨p', h1', h2', h3'⟩ h
    obtain rfl := node_nd O h1
    obtain rfl := node_nd O h1'
    dsimp only at h1 h2 h3 h1' h2' h3' h
    obtain ⟨rfl, h4⟩ := shown_inj O (Q := fun τ => s < τ ∧ τ < t) (Q' := fun τ => s' < τ ∧ τ < t')
      (born_nontrivial O a h2 h3 fun _ h h' => ⟨h, h'⟩) (born_nontrivial O a' h2' h3' fun _ h h' => ⟨h, h'⟩) h
    have e1 := (start_le O h4.symm.subset h2' h3' (fun _ h h' => ⟨h, h'⟩) fun _ h => h.1).antisymm (start_le O h4.subset h2 h3 (fun _ h h' => ⟨h, h'⟩) fun _ h => h.1)
    have e2 := (stop_le O h4.subset h2 h3 (fun _ h h' => ⟨h, h'⟩) fun _ h => h.2).antisymm (stop_le O h4.symm.subset h2' h3' (fun _ h h' => ⟨h, h'⟩) fun _ h => h.2)
    rw [e1, e2]
  · rintro ⟨a, s, t⟩ ⟨a', s', t'⟩ ⟨p, h1, h2⟩ ⟨p', h1', h2'⟩ h
    obtain rfl := node_nd O h1
    obtain rfl := node_nd O h1'
    dsimp only at h1 h2 h1' h2' h ⊢
    obtain ⟨u, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
    obtain ⟨u', h3', h4'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2'
    have h3 := ENNReal.coe_lt_coe.1 h3
    have h3' := ENNReal.coe_lt_coe.1 h3'
    obtain ⟨rfl, h5⟩ := shown_inj O (Q := fun τ => s < τ) (Q' := fun τ => s' < τ) (born_nontrivial O a h3 h4 fun _ h _ => h) (born_nontrivial O a' h3' h4' fun _ h _ => h) h
    exact ⟨rfl, (start_le O h5.symm.subset h3' h4' (fun _ h _ => h) fun _ h => h).antisymm (start_le O h5.subset h3 h4 (fun _ h _ => h) fun _ h => h)⟩

/-- **`P1996.Gap3`.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1996.Gap3 := by
  intro κ Ω _ x hx
  filter_upwards [ok_ae hT hF hC h9 hx] with ω O using unique_of O

end CriticalFK.P2080
#print axioms CriticalFK.P2080.Gap3_of
