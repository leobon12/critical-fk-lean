import CriticalFK.P2111Off
import CriticalFK.P1473Side
import CriticalFK.P1479

/-! P2111, part 3 (one good sample): different addresses of the tree have different limit cells (`core_inj`), and disks which are off a positive disk m do not come into the inner part of the limit cell of m (`off_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2111
open I01 S03 S08 S48 P1587 P1761
open P1822 (Node limitCell)

/-- Disjoint darts at two addresses of the tree, in every map. -/
def Parted (a b : S12.Address) : Prop := ∀ (x : PalmSample) c d, finiteCaller x a = some c → finiteCaller x b = some d → Disjoint (range c.disk.dart) (range d.disk.dart)

theorem parted_of {s s' : Bool} {l l' : List ℕ} (k : ℕ) (hk : k ≤ l.length) (hk' : k ≤ l'.length) (h : (s,l.take k) ≠ (s',l'.take k)) : Parted (sideAddress s l) (sideAddress s' l') := by
  have up : ∀ {x : PalmSample} {s : Bool} {l : List ℕ} {c}, finiteCaller x (sideAddress s l) = some c →
      ∃ c', finiteCaller x (sideAddress s (l.take k)) = some c' ∧ range c.disk.dart ⊆ range c'.disk.dart := by
    intro x s l c hc
    obtain ⟨pair, hp, hc'⟩ := P1702.side_caller hc
    rw [← List.take_append_drop k l, P910.descend_append] at hc'
    obtain ⟨d, hd, hdc⟩ := Option.bind_eq_some_iff.1 hc'
    refine ⟨d, ?_, P913.descend_subset _ hdc⟩
    unfold finiteCaller
    rw [hp]
    cases s with
    | false => 
      cases ht : l.take k with
      | nil => rw [ht] at hd; exact hd
      | cons i t => rw [ht] at hd; exact hd
    | true => exact hd
  intro x c d hc hd
  obtain ⟨c', h1, h2⟩ := up hc
  obtain ⟨d', h3, h4⟩ := up hd
  exact (P1702.caller_apart (by simp [hk, hk']) h h1 h3).mono h2 h4

section sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem ringed_ev (H : Sound x ω) {m : S12.Address} (hm : Node (x.primary.limit ω).tree m) :
    ∀ᶠ j in atTop, ∃ c L, finiteCaller (x.primary.finite j ω) m = some c ∧ Ringed c.disk L := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := hm
  filter_upwards [H.fine.full m, signs_ev hv (H.labels m)] with j ⟨c, hc, hp⟩ h
  obtain ⟨L, hL⟩ := caller_ringed (H.bit j) h1 h2 hc ((h c hc).1.trans hv2) hp
  exact ⟨c, L, hc, hL⟩

/-- **Disks off m stay out of the inner part of the limit cell of m.** -/
theorem off_limit (H : Sound x ω) {m : S12.Address} (hm : Node (x.primary.limit ω).tree m) {A : ∀ j, Set (ST1.FlagSphere (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val)}
    (h : ∀ᶠ j in atTop, ∀ c, finiteCaller (x.primary.finite j ω) m = some c → ∀ y ∈ A j, ∃ u, ¬ InD c.disk u ∧ y ∈ range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val u)) :
    Disjoint (interior (rawCore (surfaceInput x ω) m)) (spatialUpperLimit fun j => x.primary.placement ω j '' A j) := by
  obtain ⟨h1, h2, v, hv, hv2⟩ := id hm
  refine (outside_at H.fine H.bit H.fill H.labels H.spatial H.sphere H.central h1 h2 hv hv2).mono_right (upper_mono ?_)
  filter_upwards [h, H.fine.full m] with j hj ⟨c, hc, _⟩
  refine image_mono fun y hy => ?_
  obtain ⟨u, h3, h4⟩ := hj c hc y hy
  refine mem_iUnion₂.2 ⟨u, ⟨c, hc, fun hsub => h3 ?_⟩, h4⟩
  have hu : u ∈ P1160.flags (x.primary.finite j ω) m := by
    by_contra hu
    obtain ⟨t, ⟨c', hc', ht⟩, p, hp⟩ := mem_iUnion₂.1 (outside_centre hc hu)
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, rfl⟩ := P874.centre_flag hp.symm
    exact ht hsub
  simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨d, hd, a, ha⟩ := hu
  obtain rfl := Option.some.inj (hc.symm.trans hd)
  exact ⟨a, ha⟩

theorem core_ne (H : Sound x ω) (a : S12.Address) : (rawCore (surfaceInput x ω) a).Nonempty :=
  nonempty_of_measure_ne_zero (core_mass H.fine H.spatial H.upper (fun _ => isClosed_iInter fun _ => isClosed_closure) a).ne'

theorem inner_ne (H : Sound x ω) {m : S12.Address} (hm : Node (x.primary.limit ω).tree m) : (interior (rawCore (surfaceInput x ω) m)).Nonempty := by
  obtain ⟨U, hU, e⟩ := P1473.core_open H hm
  have h := core_ne H m
  rw [e] at h ⊢
  exact (closure_nonempty_iff.1 h).mono (interior_maximal subset_closure hU)

/-- The cell of a descendant is smaller. -/
theorem core_sub (H : Sound x ω) (s : Bool) (l e : List ℕ) : rawCore (surfaceInput x ω) (sideAddress s (l ++ e)) ⊆ rawCore (surfaceInput x ω) (sideAddress s l) := by
  rw [← P1473.limit_core H, ← P1473.limit_core H]
  refine upper_mono ?_
  filter_upwards [H.fine.full (sideAddress s (l ++ e)), H.fine.full (sideAddress s l)] with j ⟨c, hc, _⟩ ⟨d, hd, _⟩
  unfold finitePrimaryCell
  rw [hc, hd]
  exact image_mono (P1374.cell_descend (s := s) (l := l) (m := e) hd hc)

/-- A positive node which lies below one of two addresses and has no dart of the other. -/
theorem apart_node (hk : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true) {s s' : Bool} {l l' : List ℕ} (h : (s,l) ≠ (s',l')) :
    ∃ m, Node (x.primary.limit ω).tree m ∧ ((∃ e, m = sideAddress s (l ++ e)) ∧ Parted (sideAddress s' l') m ∨ (∃ e, m = sideAddress s' (l' ++ e)) ∧ Parted (sideAddress s l) m) := by
  have node : ∀ s l, ∃ n, Node (x.primary.limit ω).tree (sideAddress s (l ++ [n])) := fun s l => by
    obtain ⟨n, w, h1, h2⟩ := hk (sideAddress s l)
    rw [P1479.child_address] at h1
    refine ⟨n, ?_, ?_, w, h1, h2⟩ <;> cases s <;> cases l <;> simp [sideAddress]
  by_cases hs : s = s'
  swap
  · obtain ⟨n, hn⟩ := node s l
    exact ⟨_, hn, .inl ⟨⟨_, rfl⟩, parted_of 0 (Nat.zero_le _) (Nat.zero_le _) (by simpa using Ne.symm hs)⟩⟩
  subst hs
  have hl : l ≠ l' := fun e => h (by rw [e])
  by_cases h1 : l <+: l'
  · obtain ⟨_ | ⟨i, t⟩, rfl⟩ := h1
    · simp at hl
    obtain ⟨n, hn⟩ := node s (l ++ [i + 1])
    rw [List.append_assoc] at hn
    refine ⟨_, hn, .inl ⟨⟨_, rfl⟩, parted_of (l.length + 1) (by simp) (by simp) ?_⟩⟩
    simp [List.take_append]
  by_cases h2 : l' <+: l
  · obtain ⟨_ | ⟨i, t⟩, rfl⟩ := h2
    · simp at hl
    obtain ⟨n, hn⟩ := node s (l' ++ [i + 1])
    rw [List.append_assoc] at hn
    refine ⟨_, hn, .inr ⟨⟨_, rfl⟩, parted_of (l'.length + 1) (by simp) (by simp) ?_⟩⟩
    simp [List.take_append]
  obtain ⟨n, hn⟩ := node s l
  refine ⟨_, hn, .inl ⟨⟨_, rfl⟩, parted_of (min l.length l'.length) (by simp) (by simp) fun e => ?_⟩⟩
  have e := (Prod.ext_iff.1 e).2
  simp only [List.take_append_of_le_length (min_le_left l.length l'.length)] at e
  rcases le_total l.length l'.length with h3 | h3
  · rw [min_eq_left h3, List.take_length] at e
    exact h1 (e ▸ List.take_prefix _ _)
  · rw [min_eq_right h3, List.take_length] at e
    exact h2 (e ▸ List.take_prefix _ _)

/-- **Different addresses have different limit cells.** -/
theorem core_inj (H : Sound x ω) (hk : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true) {a b : S12.Address}
    (h : rawCore (surfaceInput x ω) a = rawCore (surfaceInput x ω) b) : a = b := by
  have key : ∀ {m b : S12.Address}, Node (x.primary.limit ω).tree m → Parted b m → ¬ rawCore (surfaceInput x ω) m ⊆ rawCore (surfaceInput x ω) b := by
    intro m b hm hp hs
    obtain ⟨z, hz⟩ := inner_ne H hm
    have h1 := hs (interior_subset hz)
    rw [← P1473.limit_core H b] at h1
    refine disjoint_left.1 (off_limit H hm (A := fun j => ((finiteCaller (x.primary.finite j ω) b).map (·.disk.cell)).getD ∅) ?_) hz ?_
    · filter_upwards [ringed_ev H hm, H.fine.full b] with j ⟨c, L, hc, hL⟩ ⟨d, hd, hpos⟩ c' hc'
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      rw [hd]
      exact off_of hL (hp _ _ _ hd hc) fun h0 => absurd h0 hpos.ne'
    · refine (upper_congr (.of_forall fun j => ?_)).subset h1
      unfold finitePrimaryCell
      cases finiteCaller (x.primary.finite j ω) b <;> simp
  rw [← P661.sideAddress_sideOf a, ← P661.sideAddress_sideOf b] at h ⊢
  by_contra hne
  obtain ⟨m, hm, ⟨⟨e, rfl⟩, h1⟩ | ⟨⟨e, rfl⟩, h1⟩⟩ := apart_node hk (s := (P661.sideOf a).1) (s' := (P661.sideOf b).1) (l := (P661.sideOf a).2) (l' := (P661.sideOf b).2)
    fun e => hne (by rw [(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2])
  · exact key hm h1 ((core_sub H _ _ _).trans h.subset)
  · exact key hm h1 ((core_sub H _ _ _).trans h.symm.subset)

end sample
end CriticalFK.P2111
