import CriticalFK.P1824Cover
import CriticalFK.P1160Step

/-! P1824: if the child of one step of a caller with requests contains the centre of a flag, then this step lies in a sweep,
after a stop, or cuts off a caller with requests; or the whole caller lies in one disk (`step_served`). Exact, one chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1824
open I01 S03 S08 P872 P873 P1374
open P865 (Occurs Adm Under)
open ST1 (flagInclusion representative)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

/-- The centre of a flag of a caller lies in a piece which is not central. -/
theorem owner_side (A : Adm x P q m) {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {y}
    (hy : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ nameDarts x n) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ ¬ IsCentral r ∧ P865.centreOf x y ∈ (readMosaicPiece x P q m i r).cell := by
  obtain ⟨i, r, hr, hmem⟩ := A.cover (P865.centreOf x y)
  refine ⟨i, r, hr, ?_, hmem⟩
  rintro ⟨t, u, rfl⟩
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  have hb : (readMosaicPiece x P q m i (.central t u)).outerStop ≤ palmBlue x := (A.valid i _ hr).2.2.2.2.2.2.2.2.2.2
  have ht : y ∈ (centralPanel x).sliceFlags (readMosaicPiece x P q m i (.central t u)).outerStart
    (readMosaicPiece x P q m i (.central t u)).outerStop := slice_centre hmem
  have hk : 0 < palmBlue x := by
    obtain ⟨j, -, h, -⟩ := ht
    omega
  have hring : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ ringStuff x := by
    refine ⟨y, fun z hz => P865.slice_mono _ (Nat.zero_le _) hb (mem_iUnion₂.2 ⟨y, ht, hz⟩), rfl⟩
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := roots_split ⟨pair, hp⟩ hk
  rcases P865.in_roots hp hc hy with h | h
  · exact disjoint_left.1 h1 hring ((P865.root_darts hp).1 ▸ h)
  · exact disjoint_left.1 h2 hring ((P865.root_darts hp).2 ▸ h)

theorem step_served (A : Adm x P q m) (hF : ∀ n, Occurs q n → ∃ a, mosaicCaller x n = finiteCaller x a)
    {n : S12.Address} (hn : Occurs q n) {c} (hc : mosaicCaller x n = some c) {l : ℕ} {e}
    (he : (mosaicTrace x n)[l]? = some e) {y} (hy : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ range e.child.dart) :
    Inside x P m q n ∨ ServedAt x P m q n l := by
  have hyl := child_at hc he hy
  have hyn := st_sub hc l (at_sub l hyl)
  obtain ⟨i, r, hr, hcen, hmem⟩ := owner_side A hc hyn
  have hv := A.valid i r hr
  obtain ⟨c', hc'⟩ := P865.caller_of hv hcen
  have hr' : Occurs q r.address := ⟨r, List.mem_of_getElem? hr, hcen, .refl⟩
  have cases := P865.centre_cases hv hcen hmem
  have hy' : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases cases with ⟨-, l, -, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h⟩
    · exact st_sub hc' l (at_sub l h)
    · exact st_sub hc' _ h
    · exact st_sub hc' _ (at_sub _ h.1)
  have same : n = r.address → ServedAt x P m q n l := by
    rintro rfl
    rcases cases with ⟨⟨u, v, h⟩, l', h1, h2, h3⟩ | ⟨⟨u, h⟩, h3⟩ | ⟨-, e', h1, h2, h3⟩
    · obtain rfl : l = l' := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc hne) hyl h3
      rw [h] at hr h1 h2
      exact .inl ⟨i, u, v, hr, h1, h2⟩
    · have h4 : (readMosaicPiece x P q m i r).first ≤ l := by
        by_contra hne
        exact disjoint_left.1 (at_st hc (not_le.1 hne)) hyl h3
      rw [h] at hr h4
      exact .inr (.inl ⟨i, u, hr, h4⟩)
    · obtain h4 : l = (readMosaicPiece x P q m i r).first := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc hne) hyl h2
      rw [← h4, he] at h1
      cases h1
      exact (h3 hy).elim
  rcases P865.nest A.unique hn hr' hc hc' with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨s, rfl⟩, h⟩
    · exact .inr (same h)
    · obtain ⟨d, hd, hsub⟩ := P865.under_some h hc'
      obtain ⟨l', e', he', hde, hnd, hat⟩ := P865.child_darts hd
      have h1 := hat (hnd ▸ hsub hy')
      obtain rfl : l = l' := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc hne) hyl h1
      exact .inr (.inr (.inr ⟨s, d, e', hr'.up h, hd, he', hde⟩))
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨s, rfl⟩, h⟩
    · exact .inr (same h.symm)
    left
    obtain ⟨d, hd, hsub⟩ := P865.under_some h hc
    obtain ⟨l', e', he', hde, hnd, hat⟩ := P865.child_darts hd
    have h1 := hat (hnd ▸ hsub hyn)
    obtain ⟨a, ha⟩ := hF _ hr'
    have hte : (requestTrace x a)[l']? = some e' := by rw [← P1374.trace_same ha]; exact he'
    rcases cases with ⟨⟨u, v, h⟩, l'', h2, h3, h4⟩ | ⟨⟨u, h⟩, h3⟩ | ⟨-, e'', h2, h3, h4⟩
    · obtain rfl : l' = l'' := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc' hne) h1 h4
      have hsol : Solid r := by rw [h]; trivial
      refine ⟨i, r, hr, hsol, e'.child, ?_, hnd ▸ hsub⟩
      rw [h] at h2 h3 ⊢
      rw [sweep_eq ha]
      exact fun y hy => ⟨l', e', h2, h3, hte, .inl hy⟩
    · have hsol : Solid r := by rw [h]; trivial
      refine ⟨i, r, hr, hsol, e'.child, ?_, hnd ▸ hsub⟩
      have h4 : (readMosaicPiece x P q m i r).first ≤ l' := by
        by_contra hne
        exact disjoint_left.1 (at_st hc' (not_le.1 hne)) h1 h3
      obtain ⟨z, hz, -⟩ := h3
      rw [h] at h4 hz ⊢
      change mosaicState x r.address (requestStep x P q m r.address u) = some z at hz
      have hz' := hz
      rw [P873.state_same ha] at hz'
      obtain ⟨w, -, h6, h7⟩ := P1484.child_sub ha h4 hz' hte
      change _ ⊆ ((mosaicState x r.address (requestStep x P q m r.address u)).map
        (fun z : PeelState (representative x.2.1.1.1) => z.disk.cell)).getD ∅
      rw [hz]
      exact h6.trans h7
    · obtain h5 : l' = (readMosaicPiece x P q m i r).first := by
        by_contra hne
        exact disjoint_left.1 (at_disj hc' hne) h1 h3
      rw [← h5, he'] at h2
      cases h2
      exact (h4 (hnd ▸ hsub hyn)).elim
  · exact (disjoint_left.1 h hyn hy').elim

/-- A root which contains the centre of a flag has requests. -/
theorem root_occurs (A : Adm x P q m) {ρ : S12.Address} (hρ : ρ = [] ∨ ρ = [0]) {c} (hc : mosaicCaller x ρ = some c) {y}
    (hy : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ range c.disk.dart) : Occurs q ρ := by
  rw [← P865.nameDarts_eq hc] at hy
  obtain ⟨i, r, hr, hcen, hmem⟩ := owner_side A hc hy
  have hv := A.valid i r hr
  obtain ⟨c', hc'⟩ := P865.caller_of hv hcen
  have hy' : (.inl y : TutteSide (representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases P865.centre_cases hv hcen hmem with ⟨-, l, -, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h⟩
    · exact st_sub hc' l (at_sub l h)
    · exact st_sub hc' _ h
    · exact st_sub hc' _ (at_sub _ h.1)
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(P865.root_darts hp).1, (P865.root_darts hp).2]; exact (P874.central_split x hp).1
  refine ⟨r, List.mem_of_getElem? hr, hcen, ?_⟩
  rcases P865.under_root r.address with h | h <;> rcases hρ with rfl | rfl
  · exact h
  · exact (disjoint_left.1 hroot ((P865.under_some h hc').choose_spec.2 hy') hy).elim
  · exact (disjoint_left.1 hroot hy ((P865.under_some h hc').choose_spec.2 hy')).elim
  · exact h

end CriticalFK.P1824
#print axioms CriticalFK.P1824.step_served
#print axioms CriticalFK.P1824.root_occurs
