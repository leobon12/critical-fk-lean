import CriticalFK.P1159Owner
import CriticalFK.P1159Sweep

/-! P1159: at one realized sample: the piece which owns a disk of the tree; the terminal which owns it is determined by the
addresses; whether the disk is a hole is read from its owner. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153 S48 P872 P865 P594 P873

/-- The request number i has the caller at the address ad i; no request starts at l or below; the disks above l are cut off
by steps. -/
def Names (x : PalmSample) (q : MosaicRequests) (l : S12.Address) (ad : ℕ → S12.Address) : Prop :=
  ∀ (i : ℕ) r, q[i]? = some r → mosaicCaller x r.address = finiteCaller x (ad i) ∧ ¬ Under l (ad i) ∧
    ∀ k, Under (P873.child (ad i) k) l → ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (K : _),
      (mosaicTrace x r.address)[s]? = some e ∧ finiteCaller x (P873.child (ad i) k) = some K ∧ K.disk = e.child

/-- The terminal number i contains the disk. -/
def Kept (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) (i : ℕ) : Prop :=
  ∃ n u, q[i]? = some (.terminal n u) ∧ range D.dart ⊆ (readMosaicPiece x P q m i (.terminal n u)).ownedDarts

section
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {l : S12.Address} {ad : ℕ → S12.Address}
  {d : FanCaller (ST1.representative x.2.1.1.1)}

local notation "Q" => mosaicRequests c.key.requests

theorem stop_state {q : MosaicRequests} {i : ℕ} {n : S12.Address} {u : MosaicTime}
    (hv : (readMosaicPiece x P q m i (.terminal n u)).Valid P q m) :
    ∃ z, mosaicState x n (readMosaicPiece x P q m i (.terminal n u)).first = some z ∧
      (readMosaicPiece x P q m i (.terminal n u)).after = some z ∧
      (readMosaicPiece x P q m i (.terminal n u)).ownedDarts = range z.disk.dart ∧
      (readMosaicPiece x P q m i (.terminal n u)).cell = z.disk.cell := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  refine ⟨z, hz, hz, ?_, ?_⟩
  · change (((readMosaicPiece x P q m i (.terminal n u)).after).map fun z => range z.disk.dart).getD ∅ = _
    rw [hz]; rfl
  · change (((readMosaicPiece x P q m i (.terminal n u)).after).map (·.disk.cell)).getD ∅ = _
    rw [hz]; rfl

/-- **A disk with a triangle belongs to a sweep or to a terminal.** -/
theorem owner_exists (hR : c.Realized x P m) (hN : Names x Q l ad) (hd : finiteCaller x l = some d) {t} (ht : Sum.inl t ∈ range d.disk.dart) :
    (∃ i, Owned c P l i (x, m)) ∨ ∃ i, Kept x P Q m d.disk i ∧ Under (ad i) l := by
  have A := adm_of hR.1
  obtain ⟨i, r, hr, hct⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hr
  have hroot : ¬ IsCentral r := by
    rintro ⟨u, v, rfl⟩
    rw [← P661.sideAddress_sideOf l] at hd
    obtain ⟨pair, hp, h1⟩ := P1483.finite_root hd
    have h2 := P913.descend_subset _ h1 ht
    refine (P874.central_split x hp).2.2.2 _ _ t hct ?_
    revert h2
    generalize (P661.sideOf l).1 = s
    intro h2
    cases s
    · exact Or.inl h2
    · exact Or.inr h2
  obtain ⟨C, hC⟩ := caller_of hv hroot
  obtain ⟨n1, n2, n3⟩ := hN i r hr
  have hC' := n1.symm.trans hC
  have hcase := centre_cases hv hroot hct
  have hin : Sum.inl t ∈ range C.disk.dart := by
    rw [← nameDarts_eq hC]
    rcases hcase with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hC _ (at_sub _ h)
    · exact st_sub hC _ h
    · exact st_sub hC _ (at_sub _ h)
  have hu : Under (ad i) l := by
    by_contra hu
    exact Set.disjoint_left.1 (apart_of hC' hd hu n2) hin ht
  obtain ⟨k, hk⟩ := strict_child hu n2
  obtain ⟨s, e, K, h1, h2, h3⟩ := n3 k hk
  have h4 : range d.disk.dart ⊆ range e.child.dart := by rw [← h3]; exact sub_of_under hd h2 hk
  have h5 := h4.trans (child_at hC h1)
  rcases hcase with ⟨⟨u, v, hs⟩, l', h6, h7, h⟩ | ⟨⟨u, hs⟩, h⟩ | ⟨-, e1, h6, h⟩
  · left
    have h8 : l' = s := by
      by_contra hne
      exact Set.disjoint_left.1 (at_disj hC hne) h (h5 ht)
    subst h8
    refine ⟨i, d, _, hd, piece_at hr, ?_, e, ?_, h4⟩
    · rw [P562.readMosaicPiece_request, hs]; rfl
    · obtain ⟨n, rfl⟩ : ∃ n, n = r.address := ⟨_, rfl⟩
      rw [hs] at h6 h7 ⊢
      change e ∈ ((mosaicTrace x r.address).drop (readMosaicPiece x P Q m i (.sweep r.address u v)).first).take
        ((readMosaicPiece x P Q m i (.sweep r.address u v)).last - (readMosaicPiece x P Q m i (.sweep r.address u v)).first)
      refine List.mem_of_getElem? (i := l' - (readMosaicPiece x P Q m i (.sweep r.address u v)).first) ?_
      rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h6]
      exact h1
  · right
    refine ⟨i, ⟨r.address, u, hs ▸ hr, ?_⟩, hu⟩
    rw [hs] at h hv
    obtain ⟨z, g1, -, g3, -⟩ := stop_state hv
    rw [g3]
    set f := (readMosaicPiece x P Q m i (.terminal r.address u)).first
    have hfs : f ≤ s := by
      by_contra hlt
      exact Set.disjoint_left.1 (at_st hC (not_le.1 hlt)) (h5 ht) h
    intro y hy
    obtain ⟨w, w1, w2⟩ := at_sub s (h5 hy)
    exact (state_anti hC hfs g1 w1).2 w2
  · exfalso
    have h8 : (readMosaicPiece x P Q m i r).first = s := by
      by_contra hne
      exact Set.disjoint_left.1 (at_disj hC hne) h.1 (h5 ht)
    rw [h8] at h6
    cases h1.symm.trans h6
    exact h.2 (h4 ht)

/-- **Two terminals above one disk**: the lower one can not contain it if the upper one does. -/
theorem kept_unique (hR : c.Realized x P m) (hN : Names x Q l ad) (hd : finiteCaller x l = some d)
    (h0 : 0 < d.disk.filling.1) {i i' : ℕ} (h : Kept x P Q m d.disk i) {n' u'} (hr' : (Q)[i']? = some (.terminal n' u'))
    (h1 : Under (ad i) (ad i')) (h2 : Under (ad i') l) : i = i' := by
  have A := adm_of hR.1
  obtain ⟨n, u, hr, hown⟩ := h
  have hv := A.valid i _ hr
  have hv' := A.valid i' _ hr'
  obtain ⟨C, hC⟩ := caller_of hv (by rintro ⟨_, _, h⟩; cases h)
  obtain ⟨C', hC'⟩ := caller_of hv' (by rintro ⟨_, _, h⟩; cases h)
  change mosaicCaller x n = some C at hC
  change mosaicCaller x n' = some C' at hC'
  obtain ⟨p1, -, p3⟩ := hN i _ hr
  obtain ⟨p1', -, -⟩ := hN i' _ hr'
  change mosaicCaller x n = _ at p1
  change mosaicCaller x n' = _ at p1'
  by_contra hne
  by_cases h3 : Under (ad i') (ad i)
  · have h4 := h1.eq h3
    have h5 : C = C' := by
      rw [← h4, ← p1, hC] at p1'
      exact Option.some.inj (p1'.symm.trans hC')
    have h6 : n = n' := A.unique n n' ⟨_, List.mem_of_getElem? hr, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
      ⟨_, List.mem_of_getElem? hr', (by rintro ⟨_, _, h⟩; cases h), .refl⟩ C C' hC hC' (by rw [h5])
    exact A.separate i _ i' _ hr hr' hne h6
  · obtain ⟨k, hk⟩ := strict_child h1 h3
    obtain ⟨s, e, K, q1, q2, q3⟩ := p3 k (hk.trans h2)
    change (mosaicTrace x n)[s]? = some e at q1
    have h4 : range C'.disk.dart ⊆ range e.child.dart := by rw [← q3]; exact sub_of_under (p1'.symm.trans hC') q2 hk
    have h5 : range d.disk.dart ⊆ range e.child.dart := by rw [← q3]; exact sub_of_under hd q2 (hk.trans h2)
    obtain ⟨z, g1, -, g3, -⟩ := stop_state hv
    obtain ⟨z', g1', g2', g3', -⟩ := stop_state hv'
    obtain ⟨z'', g4, g5⟩ := A.alive i' n' u' hr'
    cases g2'.symm.trans g4
    rw [g3] at hown
    have hdn : ∃ y, y ∈ range d.disk.dart := by
      by_contra hn
      push Not at hn
      exact P874.key_ne_of_disjoint h0 (Set.disjoint_left.2 fun y hy => absurd hy (hn y)) rfl
    obtain ⟨y, hy⟩ := hdn
    have hfs : (readMosaicPiece x P Q m i (.terminal n u)).first ≤ s := by
      by_contra hlt
      exact Set.disjoint_left.1 (at_st hC (not_le.1 hlt)) (child_at hC q1 (h5 hy)) ⟨z, g1, hown hy⟩
    have h6 : range z'.disk.dart ⊆ range z.disk.dart := by
      intro y hy
      have h7 := st_sub hC' _ ⟨z', g1', hy⟩
      rw [nameDarts_eq hC'] at h7
      obtain ⟨w, w1, w2⟩ := at_sub s (child_at hC q1 (h4 h7))
      exact (state_anti hC hfs g1 w1).2 w2
    have h7 := (A.apart i _ i' _ hr hr' hne).1
    rw [g3, g3'] at h7
    exact P874.key_ne_of_disjoint g5 (h7.mono_left h6) rfl

/-- **A disk is a hole exactly if it was cut off by a step, no request starts in it, and its owner belongs to no block.** -/
theorem hole_iff (hR : c.Realized x P m) (h0 : 0 < d.disk.filling.1) {i : ℕ}
    (h : Owned c P l i (x, m) ∨ Kept x P Q m d.disk i) (hd : finiteCaller x l = some d) :
    IsHole c P l (x, m) ↔ CutAway x l ∧
      (∀ q ∈ Q, ∀ e, mosaicCaller x q.address = some e → ¬ range e.disk.dart ⊆ range d.disk.dart) ∧ ∀ g ∈ c.groups, i ∉ g := by
  have A := adm_of hR.1
  obtain ⟨r, hr, h1⟩ : ∃ r, (Q)[i]? = some r ∧ range d.disk.dart ⊆ (readMosaicPiece x P Q m i r).ownedDarts := by
    rcases h with ⟨d', p, h1, h2, h3, e, he, h4⟩ | ⟨n, u, hr, hown⟩
    · cases hd.symm.trans h1
      obtain ⟨r, hr, rfl⟩ := piece_request h2
      refine ⟨r, hr, fun y hy => ?_⟩
      rw [P562.readMosaicPiece_request] at h3
      cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h3
      exact ⟨e, he, h4 hy⟩
    · exact ⟨_, hr, hown⟩
  constructor
  · rintro ⟨h2, d', h3, h4, i', p', hp', h5, h6⟩
    cases hd.symm.trans h3
    refine ⟨h2, h4, ?_⟩
    obtain ⟨r', hr', rfl⟩ := piece_request hp'
    have hi : i = i' := by
      by_contra hne
      exact P874.key_ne_of_disjoint h0 (Disjoint.mono h1 h6 (A.apart i r i' r' hr hr' hne).1) rfl
    exact hi ▸ h5
  · rintro ⟨h2, h4, h5⟩
    exact ⟨h2, d, hd, h4, i, _, piece_at hr, h5, h1⟩

end
end CriticalFK.P1159
#print axioms CriticalFK.P1159.owner_exists
#print axioms CriticalFK.P1159.kept_unique
#print axioms CriticalFK.P1159.hole_iff
