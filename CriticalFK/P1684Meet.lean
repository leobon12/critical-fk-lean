import CriticalFK.P1684Use
import CriticalFK.P1648New

/-! P1684: a slot which is created somewhere and consumed somewhere: the two places are near. The consumer is at the same caller later, or below. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {l T v : ℕ} {U X : Crd}

/-- Depth for the way from a source to a consumer. -/
def far (c : FiniteChartCode) (a : S12.Address) : ℕ := lev c * (2 * a.length + 1) + 3

theorem lev_le (a : S12.Address) : lev c ≤ lev c * (2 * a.length + 1) := Nat.le_mul_of_pos_right _ (by omega)

/-- A place on the rim of the caller which consumes. -/
theorem meet_own (N : Nice c x P m) (hC : Cons c x P m v X a T) {d r} (hd : mosaicCaller x a = some d) (hr : d.disk.boundary[r]? = some v) :
    Near c x P m (lev c) X (crn d.disk.boundary r) := by
  obtain ⟨H, hb, z, hz, hv, ⟨hK, U', hU', G⟩ | ⟨-, d', r', hd', hr', rfl⟩⟩ := hC
  · obtain ⟨z0, U0, hz0, -, hU0, G0⟩ := slot_first N hb hK hd hr
    obtain ⟨U1, hU1, G1⟩ := slot_along N (here_zero N H) H (Nat.zero_le _) hz0 hz hU0 hv
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    obtain rfl := hU1.unique vz hU'
    have h1 : 0 < dep c := by unfold dep; omega
    have G2 : Near c x P m (dep c + 4) X U0 := (G.mono (Nat.zero_le _)).trans G1
    exact ((G2.mono (show _ ≤ dep c + (reqs c).length + 5 by omega)).trans (G0.mono (by omega))).mono (by unfold lev; omega)
  · obtain rfl := Option.some.inj (hd.symm.trans hd')
    rw [(List.getElem?_inj (List.getElem?_eq_some_iff.1 hr).1 (P656.boundary_nodup _ (P1647.mosaic_valid hd).1)).1 (hr.trans hr'.symm)]
    exact Near.refl _

/-- **From a state of a caller above, or of the caller itself.** -/
theorem meet_state (N : Nice c x P m) (H : Here c x P m n l) {z} (hz : mosaicState x n l = some z) (hU : Slot z v U) (hC : Cons c x P m v X a T)
    (hl : (a = n ∧ l ≤ T ∧ 0 < l) ∨ ∃ s, Under (child n s) a ∧ l ≤ birthStep x n s) : Near c x P m (far c a) X U := by
  obtain ⟨HT, hb, w, hw, hv, hX⟩ := id hC
  obtain ⟨z', hz', vz, -⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rcases hl with ⟨rfl, h1, h2⟩ | ⟨s, hu, h1⟩
  · rcases hX with ⟨-, U', hU', G⟩ | ⟨rfl, -⟩
    · obtain ⟨U1, hU1, G1⟩ := slot_along N H HT h1 hz hw hU hv
      obtain ⟨w', hw', vw, -⟩ := here_state N HT
      obtain rfl := Option.some.inj (hw.symm.trans hw')
      obtain rfl := hU1.unique vw hU'
      have := lev_le (c := c) a
      exact ((G.mono (Nat.zero_le _)).trans G1).mono (by unfold far lev at *; omega)
    · omega
  · -- below
    obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
    obtain ⟨d0, hd0, -⟩ := under_some hu hda
    have O1 : P799.OldBoundary z.disk.boundary da.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N H hz h1 hy)
      refine P1648.old_down hd0 ?_ hu hda
      rw [hde, P505.detachedCaller_disk]; exact O
    have hsub : range w.disk.dart ⊆ range da.disk.dart := by
      rw [← nameDarts_eq hda]
      exact fun d hd => st_sub hda T ⟨w, hw, hd⟩
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub (hU.mem vz) hv)
    have G1 := slot_down N H hz hU hu hb h1 hda hr
    exact (((meet_own N hC hda hr).mono (lev_le a)).trans G1).mono (by unfold far; omega)

/-- **From the rim of a caller above, or of the caller itself.** -/
theorem meet_rim (N : Nice c x P m) {d r} (hd : mosaicCaller x n = some d) (hr : d.disk.boundary[r]? = some v) (hC : Cons c x P m v X a T)
    (hu : Under n a) : Near c x P m (far c a) X (crn d.disk.boundary r) := by
  rcases under_strict hu with rfl | ⟨s, hs⟩
  · exact (meet_own N hC hd hr).mono ((lev_le n).trans (by unfold far; omega))
  · have hbs : Busy c (child n s) := by
      obtain ⟨j, r, h1, h2, h3, h4⟩ := hC.2.1
      exact ⟨j, r, h1, h2, h3, hs.trans h4⟩
    obtain ⟨z0, U0, hz0, -, hU0, G0⟩ := slot_first N hbs.up (known_child N hbs) hd hr
    obtain ⟨T0, H0⟩ := hbs.up.here N
    -- the state 0 is measured, and the child is born later
    obtain ⟨HT, hb, w, hw, hv, hX⟩ := id hC
    obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
    obtain ⟨d0, hd0, -⟩ := under_some hs hda
    obtain ⟨z', hz', vz, -⟩ := here_state N (here_zero N H0)
    obtain rfl := Option.some.inj (hz0.symm.trans hz')
    have O1 : P799.OldBoundary z0.disk.boundary da.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N (here_zero N H0) hz0 (Nat.zero_le _) hy)
      refine P1648.old_down hd0 ?_ hs hda
      rw [hde, P505.detachedCaller_disk]; exact O
    have hsub : range w.disk.dart ⊆ range da.disk.dart := by
      rw [← nameDarts_eq hda]
      exact fun d hd => st_sub hda T ⟨w, hw, hd⟩
    obtain ⟨r1, hr1⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub (hU0.mem vz) hv)
    have G1 := slot_down N (here_zero N H0) hz0 hU0 hs hb (Nat.zero_le _) hda hr1
    have G2 := ((meet_own N hC hda hr1).mono (lev_le a)).trans G1
    exact (G2.trans (G0.mono (le_trans (by unfold lev; omega) ((lev_le a).trans (Nat.le_succ _))))).mono (by unfold far; omega)

/-- **Where a new slot is consumed.** `v` is a slot of the state `l` of `n` and not of an earlier state `i0`. -/
theorem where_new (N : Nice c x P m) (hn : Named (reqs c) n) {i0} (hi : i0 ≤ l) {y z} (hy : mosaicState x n i0 = some y) (hz : mosaicState x n l = some z)
    (h1 : v ∈ z.disk.boundary) (h2 : v ∉ y.disk.boundary) (hC : Cons c x P m v X a T) :
    (a = n ∧ i0 < T) ∨ ∃ s, Under (child n s) a ∧ l ≤ birthStep x n s := by
  obtain ⟨HT, hb, w, hw, hv, -⟩ := hC
  obtain ⟨d, hd, -⟩ := trace_pos N hn
  obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
  obtain ⟨t, h3, rfl⟩ := P1647.slot_of h1
  have h4 : t ∈ range y.disk.dart := (state_anti hd hi hy hz).2 h3
  rcases P1648.new_seen N.sit (births_of N.sit N.adm.unique) hn (here_named HT) hy h4 h2 hw hv with h | ⟨s, hs⟩
  · exact .inl h
  · refine .inr ⟨s, hs, ?_⟩
    by_contra hlt
    obtain ⟨e, d', hd', he, k1, k2⟩ := below_birth hs hda
    have h5 : t ∈ nameDarts x a := by
      obtain ⟨t', h6, h7⟩ := P1647.slot_of hv
      rw [← P656.sideNumber_injective h7]
      exact st_sub hda T ⟨w, hw, h6⟩
    have h6 := k2 (k1 h5)
    obtain ⟨y1, hy1, -, -, -, hy2⟩ := step_data hd he
    obtain ⟨y2, e2, -, he2, -, h7⟩ := h6
    obtain rfl := Option.some.inj (he.symm.trans he2)
    exact h7 ((state_anti hd (by omega) hy2 hz).2 h3)

end CriticalFK.P1684
