import CriticalFK.P1404Clash

/-! P1404: no exposed ring and no active slot of a needed caller lies in a retained disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Where a retained disk lies, seen from a needed caller. -/
theorem place_cases (A : Alive x P q m) {a l' i r} (hN : Needs x P q m a l' i r) {i' D} (hD : Kept x P q m i' D) :
    Disjoint (range D.dart) (nameDarts x a) ∨
      (∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), (mosaicTrace x a)[l]? = some e ∧ range D.dart ⊆ range e.child.dart) ∨
      ∃ (L : ℕ) (z : _), l' < L ∧ mosaicState x a L = some z ∧ range D.dart = range z.disk.dart := by
  obtain ⟨c, hc, -⟩ := hN.core_sub A
  obtain ⟨r', hi', hp', hsub⟩ := hD.sub A
  obtain ⟨c', hc'⟩ := caller_of (A.valid i' r' hi') hp'.1
  by_cases ha : a = r'.address
  · obtain ⟨-, r1, hi1, h1⟩ := id hD
    obtain rfl := Option.some.inj (hi'.symm.trans hi1)
    rcases h1 with ⟨b, t, z, rfl, hz, hz'⟩ | ⟨b, t, u, l1, e1, rfl, -, -, he1, rfl⟩
    · obtain rfl : a = b := ha
      exact .inr (.inr ⟨_, z, not_le.1 fun h => stop_clash A hN hD hi' hz hz' h, hz, hz'⟩)
    · obtain rfl : a = b := ha
      exact .inr (.inl ⟨l1, e1, he1, subset_rfl⟩)
  rcases nest A.unique hN.occurs.2 ⟨r', List.mem_of_getElem? hi', hp'.1, .refl⟩ hc hc' with h | h | h
  · obtain ⟨s, hs⟩ := (split_under h).resolve_left ha
    obtain ⟨c1, hc1, h1⟩ := under_some hs hc'
    obtain ⟨l1, e1, he1, -, hn, -⟩ := child_darts hc1
    exact .inr (.inl ⟨l1, e1, he1, hsub.trans (h1.trans hn.le)⟩)
  · obtain ⟨s, hs⟩ := (split_under h).resolve_left (Ne.symm ha)
    exact .inl (above_clash A hN hD hi' hs)
  · exact .inl (h.symm.mono_left hsub)

/-- **No ring which the chart exposes lies in a retained disk.** -/
theorem off_ring (A : Alive x P q m) {a l l' i r} (hl : l ≤ l') (hN : Needs x P q m a l' i r)
    {e} (he : (mosaicTrace x a)[l]? = some e) {d} (hd : d ∈ At x a l) (hd' : d ∉ range e.child.dart)
    {i' D} (hD : Kept x P q m i' D) : d ∉ range D.dart := by
  intro hdD
  obtain ⟨c, hc, -⟩ := hN.core_sub A
  rcases place_cases A hN hD with h | ⟨l1, e1, he1, h⟩ | ⟨L, z, hL, hz, h⟩
  · exact disjoint_left.mp h hdD (st_sub hc l (at_sub l hd))
  · have : l = l1 := by
      by_contra hne
      exact disjoint_left.mp (at_disj hc hne) hd (child_at hc he1 (h hdD))
    subst this
    obtain rfl := Option.some.inj (he.symm.trans he1)
    exact hd' (h hdD)
  · exact disjoint_left.mp (at_st hc (hl.trans_lt hL)) hd ⟨z, hz, h ▸ hdD⟩

/-- After the first step the active slot of the start is gone. -/
theorem state_misses {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {L : ℕ} (hL : 0 < L) {z}
    (hz : mosaicState x a L = some z) : Misses x a (range z.disk.dart) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hz1 := hz
  rw [P874.requestState_eq hc] at hz1
  simp only [P874.stateAt, Nat.succ_eq_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz1
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hz1
  obtain ⟨e0, he0⟩ : ∃ e0, (mosaicTrace x a)[0]? = some e0 :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp he).1; omega)⟩
  obtain ⟨z0, hz0, hv0, -, hs0, h1⟩ := step_data hc he0
  rw [P874.requestState_zero hc] at hz0
  cases hz0
  exact ⟨c, hc, (P874.start x c).frame.active, P874.active_boundary hv0.1, fun d hd =>
    hs0.slot d (Or.inr ((state_anti hc (by omega) h1 hz).2 hd))⟩

/-- **A retained disk misses a boundary slot of every needed caller.** -/
theorem off_slot (A : Alive x P q m) {a l' i r} (hN : Needs x P q m a l' i r) (hs : ((mosaicTrace x a)[l']?).isSome)
    {i' D} (hD : Kept x P q m i' D) : Misses x a (range D.dart) := by
  obtain ⟨c, hc, -⟩ := hN.core_sub A
  rcases place_cases A hN hD with h | ⟨l1, e1, he1, h⟩ | ⟨L, z, hL, hz, h⟩
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨c0, hc0, k, hk, -⟩ := child_misses hc he
    obtain rfl := Option.some.inj (hc.symm.trans hc0)
    refine ⟨c, hc, k, hk, fun d hd hdk => ?_⟩
    obtain ⟨d', hd', hk'⟩ := boundary_dart hk
    obtain rfl := P656.sideNumber_injective (hdk.trans hk'.symm)
    exact disjoint_left.mp h hd (by rwa [nameDarts_eq hc])
  · obtain ⟨c0, hc0, k, hk, h2⟩ := child_misses hc he1
    exact ⟨c0, hc0, k, hk, fun d hd => h2 d (h hd)⟩
  · exact h ▸ state_misses hc (Nat.zero_lt_of_lt hL) hz

end CriticalFK.P1404
