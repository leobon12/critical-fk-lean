import CriticalFK.P1684Rim

/-! P1684: one slot followed from a state of a caller down to the rim of any disk below it. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}

theorem old_at (N : Nice c x P m) (H : Here c x P m n l) {z} (hz : mosaicState x n l = some z) {l'} (hl : l ≤ l') {y}
    (hy : mosaicState x n l' = some y) : P799.OldBoundary z.disk.boundary y.disk := by
  obtain ⟨d, hd, -⟩ := trace_pos N (here_named H)
  obtain ⟨z', hz', vz, -⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  exact P1647.old_state hd hl hz hy (P799.oldBoundary_of_subset vz.1 fun _ h => h)

theorem old_slot {E : List ℕ} {D D' : EmbeddedDisk (ST1.representative x.2.1.1.1)} (h : P799.OldBoundary E D) (hs : range D'.dart ⊆ range D.dart) {v : ℕ}
    (hv : v ∈ E) (hv' : v ∈ D'.boundary) : v ∈ D.boundary := by
  obtain ⟨d, h1, rfl⟩ := P1647.slot_of hv'
  exact P1647.old_mem h hv ⟨_, hs h1, rfl⟩

/-- Depth for one level. -/
def lev (c : FiniteChartCode) : ℕ := dep c + (reqs c).length + 9

/-- **One level down.** -/
theorem slot_birth (N : Nice c x P m) (H : Here c x P m n l) {z v U} (hz : mosaicState x n l = some z) (hU : Slot z v U) {s}
    (hb : Busy c (child n s)) (hl : l ≤ birthStep x n s) {d} (hd : mosaicCaller x (child n s) = some d) {r : ℕ} (hr : d.disk.boundary[r]? = some v) :
    Near c x P m (lev c) (crn d.disk.boundary r) U := by
  obtain ⟨k, r', hk, rfl, hj, hf⟩ := hb.birth N
  have H' := jump_here (x := x) (P := P) (m := m) hk hj
  obtain ⟨y, hy, vy, ay⟩ := here_state N H'
  obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd
  have hdd : d.disk = e.child := by rw [hde, P505.detachedCaller_disk]
  rw [hf] at H' hy
  obtain ⟨y', hy', hpe, -⟩ := step_data hc' he
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  rw [hdd] at hr ⊢
  have hvz : v ∈ z.disk.boundary := by
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact hU.mem vz
  have O := old_at N H hz hl hy
  have hvy : v ∈ y.disk.boundary := by
    obtain ⟨f, hf, h1⟩ := (P659.event_sub hpe).1
    refine old_slot O (D' := e.child) ?_ hvz (List.mem_of_getElem? hr)
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (h1 a).symm⟩
  obtain ⟨U1, hU1, G1⟩ := slot_along N H H' hl hz hy hU hvy
  cases hs : e.step with
  | face t runs => exact (P961.face_child_new hpe O hs v (List.mem_of_getElem? hr) hvz).elim
  | bridge t j =>
    have hj' : Fair c x P m ((reqs c).length + 2) (full e.child.boundary) := by
      refine (fair_good ((jump_change N.adm hk rfl hj).2 e (hf ▸ he))).congr (by simp [full, P656.boundary_length]) fun w _ => rfl
    have G2 := slot_child hpe hs hj' (fun w hw => (ay w hw).1) hU1 hr
    exact ((G2.mono (by unfold dep; omega)).trans G1).mono (by unfold lev; omega)

/-- What is known of a slot of a state on the rim of every disk below. -/
theorem slot_down (N : Nice c x P m) (H : Here c x P m n l) {z v U} (hz : mosaicState x n l = some z) (hU : Slot z v U) {s a}
    (hu : Under (child n s) a) (hb : Busy c a) (hl : l ≤ birthStep x n s) {d} (hd : mosaicCaller x a = some d) {r : ℕ}
    (hr : d.disk.boundary[r]? = some v) : Near c x P m (lev c * (2 * a.length + 1)) (crn d.disk.boundary r) U := by
  have hlev : 0 < lev c := by unfold lev; omega
  have hvz : v ∈ z.disk.boundary := by
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact hU.mem vz
  induction hu generalizing d r with
  | refl => exact (slot_birth N H hz hU hb hl hd hr).mono (Nat.le_mul_of_pos_right _ (by omega))
  | @tail b a hub ha ih =>
    obtain ⟨t, rfl⟩ := ha
    have hbb := hb.up
    obtain ⟨d1, hd1, hsub⟩ := under_some (.single ⟨t, rfl⟩) hd
    -- the slot is on the rim of `b`
    have hs : Busy c (child n s) := by
      obtain ⟨j, r, h1, h2, h3, h4⟩ := hbb
      exact ⟨j, r, h1, h2, h3, hub.trans h4⟩
    obtain ⟨d0, hd0, -⟩ := under_some hub hd1
    have O1 : P799.OldBoundary z.disk.boundary d1.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N H hz hl hy)
      refine P1648.old_down hd0 ?_ hub hd1
      rw [hde, P505.detachedCaller_disk]; exact O
    rw [nameDarts_eq hd, nameDarts_eq hd1] at hsub
    obtain ⟨r1, hr1⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub hvz (List.mem_of_getElem? hr))
    have G1 := ih hbb hd1 hr1
    obtain ⟨z0, U0, hz0, -, hU0, G2⟩ := slot_first N hbb (known_child N hb) hd1 hr1
    obtain ⟨T, HT⟩ := hbb.here N
    have G3 := slot_birth N (here_zero N HT) hz0 hU0 hb (Nat.zero_le _) hd hr
    have hlen := child_length b t
    have h1 : lev c * (2 * b.length + 1) + 2 ≤ lev c * (2 * (child b t).length + 1) := by
      rw [hlen]
      have : lev c * (2 * (b.length + 1) + 1) = lev c * (2 * b.length + 1) + 2 * lev c := by ring
      omega
    have h2 : lev c ≤ lev c * (2 * b.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (((G3.mono h2).trans (G2.mono (le_trans (by unfold lev; omega) h2))).trans (G1.mono (Nat.le_succ _))).mono h1

end CriticalFK.P1684
