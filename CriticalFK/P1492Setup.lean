import CriticalFK.P1492Curve
import CriticalFK.P1492Nums
import CriticalFK.P1492Fitted

/-! P1492: a drawn trace is a walk; from the pieces of the near and far set and the numbers to `Two`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

section Draw
variable {T0 : EmbeddedDisk M} {tr : SegmentTrace}

theorem drawn_walk (hT : DiskGeometry T0) (hR : Runs T0.filling tr.steps tr.survivor) (hp : tr.perimeter = T0.filling.1) :
    Walk M tr.steps.length (drawTrace tr T0).state (drawTrace tr T0).child (stp tr) tr.height tr.floor ∧
      (drawTrace tr T0).state 0 = T0 ∧ (drawTrace tr T0).last = (drawTrace tr T0).state tr.steps.length ∧
      (∀ u x, tr.steps[u]? = some x → ((drawTrace tr T0).child u).filling = x.2) ∧ Drawn (drawTrace tr T0) := by
  obtain ⟨h1, h2, h3, h4⟩ := run_facts tr.steps T0 tr.survivor tr hT hR
  change (drawTrace tr T0).states.length = _ at h1
  change (drawTrace tr T0).state 0 = T0 at h2
  change DiskGeometry ((drawTrace tr T0).state _) at h3
  change ∀ u x, tr.steps[u]? = some x → DiskGeometry ((drawTrace tr T0).state u) ∧
    ((drawTrace tr T0).child u).filling = x.2 ∧ EmbeddedStep ((drawTrace tr T0).state u) x.1
      ((drawTrace tr T0).child u) ((drawTrace tr T0).state (u+1)) at h4
  refine ⟨mkWalk (by rw [h2, hp]) (fun u hu => ?_) fun u x hx => (h4 u x hx).2.2, h2, ?_, fun u x hx => (h4 u x hx).2.1, ?_⟩
  · rcases hu.lt_or_eq with h | rfl
    · exact (h4 u _ (List.getElem?_eq_getElem h)).1
    · exact h3
  · unfold DrawnTrace.state; rw [List.getElem?_eq_none h1.le]; rfl
  · have := drawn_of hT hR
    rwa [← hp] at this

end Draw

/-- The near and far set contain the pieces of a sample without helper. -/
structure NF (G : DrawnTrace M) (h f : ℕ → ℤ) (W t o₁ o₂ i : ℕ) (κ : ℤ) (Win : ℤ → Prop) (near far : Set (FlagSphere M.1.val)) : Prop where
  gap : ∀ u, t - i ≤ u → u < t + i → G.exposed u ∪ (G.child u).cell ⊆ near
  out : ∀ u, u < t - o₁ ∨ t + o₂ ≤ u ∧ u < W → G.exposed u ∪ (G.child u).cell ⊆ far
  last : G.last.cell ⊆ far
  band : ∀ u, u = t - i ∨ u = t + i → ∀ k : ℕ, 1 ≤ k → k < (G.state u).filling.1 →
    |h u - k - h t| ≤ κ ∨ |h u - k - f t| ≤ κ → (G.state u).slotTrace k ⊆ near
  rim : ∀ k < (G.state 0).filling.1, ¬ Win (h 0 - k) → (G.state 0).slotTrace k ⊆ far
  disj : Disjoint near far

section Sides
variable {G : DrawnTrace M} {T : SegmentTrace} {g : ℕ → F14.Step} {near far : Set (FlagSphere M.1.val)} {t o₁ o₂ i : ℕ} {κ : ℤ} {Win : ℤ → Prop}

theorem own_expo {W : ℕ} {h f : ℕ → ℤ} (w : Walk M W G.state G.child g h f) {u : ℕ} (hu : u < W) {t : Flag n} (ht : Own (G.state u) (G.state (u+1)) t) :
    range (flagInclusion M.1.val t) ⊆ G.exposed u ∪ (G.child u).cell := by
  by_cases h : t ∈ (G.child u).flags
  · exact (flag_cell h).trans subset_union_right
  · refine Subset.trans ?_ subset_union_left
    intro x hx
    refine .inl (.inl (mem_iUnion₂.2 ⟨t, ⟨(inl_flags (w.geo u hu.le)).2 ht.1, ?_⟩, hx⟩))
    rintro (h1 | h1)
    exacts [h h1, ht.2 ((inl_flags (w.geo (u+1) hu)).1 h1)]

theorem state_far (hD : Drawn G) {W : ℕ} (hW : G.trace.steps.length = W) (hl : G.last = G.state W) (N : ∀ u, t + o₂ ≤ u ∧ u < W → G.exposed u ∪ (G.child u).cell ⊆ far)
    (h2 : G.last.cell ⊆ far) (ho : t + o₂ ≤ W) : (G.state (t+o₂)).cell ⊆ far := by
  have key : ∀ k, t + o₂ + k = W → (G.state (t+o₂)).cell ⊆ far := by
    intro k hk
    have : ∀ j ≤ k, (G.state (W - j)).cell ⊆ far := by
      intro j
      induction j with
      | zero => intro _; rw [Nat.sub_zero, ← hl]; exact h2
      | succ j ih =>
        intro hj
        have e := hD.2.2.2.1 (W - (j+1)) (by omega)
        rw [e]
        refine union_subset (N _ ⟨by omega, by omega⟩) ?_
        rw [show W - (j+1) + 1 = W - j by omega]
        exact ih (by omega)
    have := this k le_rfl
    rwa [show W - k = t + o₂ by omega] at this
  exact key (W - (t+o₂)) (by omega)

end Sides

theorem hgt (T : SegmentTrace) (u : ℕ) : T.height u = T.path u 0 := rfl
theorem flr (T : SegmentTrace) (u : ℕ) : T.floor u = -T.path u 1 - ((T.perimeter : ℤ) - 1) := rfl

section TwoOf
variable {T T' : SegmentTrace} {G : DrawnTrace M} {S' C' : ℕ → EmbeddedDisk M'} {near far : Set (FlagSphere M.1.val)}
  {a a' n₁ n₂ i : ℕ} {Λ κ : ℤ} {Win : ℤ → Prop} {δ : ℤ}

theorem two_of (w : Walk M T.steps.length G.state G.child (stp T) T.height T.floor)
    (w' : Walk M' T'.steps.length S' C' (stp T') T'.height T'.floor)
    (hl : G.last = G.state T.steps.length) (hD : Drawn G) (hGT : G.trace = T)
    (hc : ∀ u x, T.steps[u]? = some x → (G.child u).filling = x.2) (hc' : ∀ u x, T'.steps[u]? = some x → (C' u).filling = x.2)
    (N : Nums T T' (a+n₁+i) (a'+n₁+i) (n₁+i) (n₂+i) i Λ κ)
    (F : NF G T.height T.floor T.steps.length (a+n₁+i) (n₁+i) (n₂+i) i κ Win near far) (hi : 1 ≤ i) (hb : (G.state 0).blue = (S' 0).blue)
    (hw : ∀ L, Win L → (∀ x ≤ a, T.floor x ≤ L ∧ L < T.height x) ∧ (∀ x ≤ a', T'.floor x ≤ L + δ ∧ L + δ < T'.height x) ∧
      (T.height (a+n₁+i) - Λ ≤ L ∧ δ = T'.height (a'+n₁+i) - T.height (a+n₁+i) ∨
        L < T.floor (a+n₁+i) + Λ ∧ δ = T'.floor (a'+n₁+i) - T.floor (a+n₁+i))) :
    Two w w' a a' n₁ (2*i) n₂ (T.height (a+n₁+i) - Λ) (T'.height (a'+n₁+i) - Λ) (T.floor (a+n₁+i) + Λ) (T'.floor (a'+n₁+i) + Λ)
      (T.height (a+n₁+i) - κ) (T.floor (a+n₁+i) + κ) Win δ near far := by
  have c1 := N.cut
  have c2 := N.cut'
  have A : ∀ x : ℕ, x + n₁ + i - (n₁ + i) = x := fun x => by omega
  have B : ∀ x : ℕ, x + n₁ + i - i = x + n₁ := fun x => by omega
  have E : ∀ x k : ℕ, x + n₁ + 2*i + k = x + n₁ + i + i + k := fun x k => by omega
  have E0 : ∀ x : ℕ, x + n₁ + 2*i = x + n₁ + i + i := fun x => by omega
  have s1 := N.steps₁; have s2 := N.steps₂; have p1 := N.path₁; have p2 := N.path₂; have l1 := N.lab₁; have l2 := N.lab₂
  have o1 := N.osc; have o2 := N.osc'
  simp only [Nat.add_sub_cancel, A, B] at s1 s2 p1 p2 l1 l2 o1 o2
  have kl := N.kl
  have sp := N.sep; have sp' := N.sep'
  have fg := F.gap; have fo := F.out; have fb := F.band
  simp only [A, B] at fg fo fb
  have o1' := o1; have o2' := o2
  have stepeq : ∀ {u u'}, u < T.steps.length → T'.steps[u']? = T.steps[u]? → stp T' u' = stp T u ∧ (G.child u).filling = (C' u').filling := by
    intro u u' hu he
    have h1 := List.getElem?_eq_getElem hu
    exact ⟨by unfold stp; rw [he], (hc u _ h1).trans (hc' u' _ (he.trans h1)).symm⟩
  have near0 : ∀ u, u = a + n₁ ∨ u = a + n₁ + i + i → (G.state u).slotTrace 0 ⊆ near := by
    rintro u (rfl | rfl)
    · exact Subset.trans (fun x hx => .inl (.inl (.inr hx))) (fg (a+n₁) le_rfl (by omega))
    · have := fg (a+n₁+i+i-1) (by omega) (by omega)
      refine Subset.trans (fun x hx => .inl (.inr ?_)) this
      rwa [show a+n₁+i+i-1+1 = a+n₁+i+i by omega]
  have nearS : ∀ u, u = a + n₁ ∨ u = a + n₁ + i + i → ∀ k < (G.state u).filling.1,
      (T.height (a+n₁+i) - κ ≤ T.height u - k ∨ T.height u - k < T.floor (a+n₁+i) + κ) → (G.state u).slotTrace k ⊆ near := by
    intro u hu k hk hL
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact near0 u hu
    · have q0 := abs_le.1 (o1 u (by omega) (by omega) 0)
      have q1 := abs_le.1 (o1 u (by omega) (by omega) 1)
      have pr := w.per u (by omega)
      refine fb u hu k hk0 hk ?_
      simp only [abs_le, hgt, flr] at *
      omega
  exact {
    blue := hb
    len := by omega
    len' := by omega
    sep := sp
    sep' := sp'
    step₁ := fun k hk => stepeq (by omega) (s1 k hk)
    step₂ := fun k hk => by rw [E, E]; exact stepeq (by omega) (s2 k hk)
    lab₁ := fun k hk => by
      have q0 := abs_le.1 (l1 k hk 0); have q1 := abs_le.1 (l1 k hk 1); have r0 := p1 k hk 0; have r1 := p1 k hk 1
      simp only [hgt, flr] at *
      omega
    lab₂ := fun k hk => by
      rw [E, E]
      have q0 := abs_le.1 (l2 k hk 0); have q1 := abs_le.1 (l2 k hk 1); have r0 := p2 k hk 0; have r1 := p2 k hk 1
      simp only [hgt, flr] at *
      omega
    band := by omega
    low := fun x h1 h2 => by
      have q0 := abs_le.1 (o1 x h1 (by omega) 0); have q1 := abs_le.1 (o1 x h1 (by omega) 1)
      simp only [hgt, flr] at *
      omega
    low' := fun x h1 h2 => by
      have q0 := abs_le.1 (o2 x h1 (by omega) 0); have q1 := abs_le.1 (o2 x h1 (by omega) 1)
      simp only [hgt, flr] at *
      omega
    win := fun L hL => by
      obtain ⟨h1, h2, h3⟩ := hw L hL
      refine ⟨h1, h2, ?_⟩
      omega
    disj := F.disj
    nearSlot₁ := nearS _ (.inl rfl)
    nearSlot₂ := by rw [E0]; exact nearS _ (.inr rfl)
    gapNear := fun x h1 h2 t ht => (own_expo w (by omega) ht).trans (fg x h1 (by omega))
    outFar := fun x hx t ht => (own_expo w (by omega) ht).trans (fo x (by omega))
    lastFar := fun t ht => (flag_cell ((inl_flags (w.geo _ le_rfl)).2 ht)).trans (hl ▸ F.last)
    endFar := fun s hs => by
      obtain ⟨b, rfl⟩ := hs
      refine (trace_cell _ b).trans ?_
      have h1 := state_far (t := a+n₁+i) (o₂ := n₂+i) (far := far) hD (W := T.steps.length) (by rw [hGT]) hl (fun u hu => fo u (.inr hu)) F.last (by omega)
      rwa [show a + n₁ + 2*i + n₂ = a + n₁ + i + (n₂ + i) by omega]
    rimFar := F.rim }

end TwoOf

end CriticalFK.P1492
