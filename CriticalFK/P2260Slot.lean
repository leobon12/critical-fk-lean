import CriticalFK.P2253Tree
import CriticalFK.P2220Ring

/-! P2260, part 1 (one finite map): one label on the sides of the callers of the tree. In one caller a label stands on one side at one height, at all steps (`sit_one`); a label which is new at a step of g was on no side of a caller above g
(`nev_new`, `nev_face`); a label which a bridge of g has consumed is on no side of g after it, nor of a caller below g (`nev_after`, `nev_below`); incomparable callers have no common label (`nev_apart`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2260
open I01 S08 S03 P799 P965 P872 P1647
open P873 (child)
open P2253 (Nice Born Way names side_bd side_nodup)

variable {x : PalmSample} {w : ℕ} {a g : S12.Address} {v : ℕ}

/-- The label v stands on the side s of the caller a, at the height h above the target, at the step N. -/
def Sit (x : PalmSample) (a : S12.Address) (N : ℕ) (s : F14.Side) (h v : ℕ) : Prop := ∃ z, requestState x a N = some z ∧ (z.frame.sideList s)[h]? = some v

/-- The label v is never on a side of a. -/
def Nev (x : PalmSample) (a : S12.Address) (v : ℕ) : Prop := ∀ N s h, ¬ Sit x a N s h v

/-- **One side and one height.** -/
theorem sit_one (H : Nice x w a) {N N' : ℕ} {s s' : F14.Side} {h h' : ℕ} (h1 : Sit x a N s h v) (h2 : Sit x a N' s' h' v) : s = s' ∧ h = h' := by
  wlog hN : N ≤ N' generalizing N N' s s' h h'
  · obtain ⟨e, e'⟩ := this h2 h1 (by omega)
    exact ⟨e.symm, e'.symm⟩
  obtain ⟨n, c, c1, c2, h0, -⟩ := H
  obtain ⟨z, hz, k1⟩ := h1
  obtain ⟨z', hz', k2⟩ := h2
  rw [← P873.state_same (names c1 c2)] at hz hz'
  have vz := valid_state c1 h0 hz
  obtain ⟨q1, q2⟩ := side_old c1 h0 hN hz hz' k2
  exact side_unique vz.2.1 k1 (q2 (q1.1 (side_bd vz (List.mem_of_getElem? k1))))

/-- A label of a side, as a label of the rim at the same step. -/
theorem sit_bd (H : Nice x w a) {N : ℕ} {s : F14.Side} {h : ℕ} {z} (hz : requestState x a N = some z) (h1 : Sit x a N s h v) : v ∈ z.disk.boundary := by
  obtain ⟨n, c, c1, c2, h0, -⟩ := H
  obtain ⟨z', hz', k⟩ := h1
  cases hz.symm.trans hz'
  rw [← P873.state_same (names c1 c2)] at hz
  exact side_bd (valid_state c1 h0 hz) (List.mem_of_getElem? k)

/-- **A label of a side which lies in a disk further down is on its rim.** -/
theorem old_down (H : Nice x w a) {i : ℕ} (B : Born x a i) (W : Way x w (child a i) g) (H' : Nice x w g) {N M : ℕ} {s : F14.Side} {h : ℕ} (h1 : Sit x a N s h v) {z} (hz : requestState x g M = some z)
    (hd : ∃ d ∈ range z.disk.dart, sideNumber d = v) : v ∈ z.disk.boundary := by
  obtain ⟨z0, hz0, k⟩ := h1
  exact old_mem ((P2253.Carry.way (P2253.Carry.start H hz0 s B) W).side H' hz).1 (List.mem_of_getElem? k) hd

/-- **New labels were on no side above.** -/
theorem nev_new (H : Nice x w a) {i : ℕ} (B : Born x a i) (W : Way x w (child a i) g) (H' : Nice x w g) {M : ℕ} {z} (hz : requestState x g M = some z) (hd : ∃ d ∈ range z.disk.dart, sideNumber d = v) (hn : v ∉ z.disk.boundary) : Nev x a v :=
  fun _ _ _ h => hn (old_down H B W H' h hz hd)

/-- The data of a step. -/
theorem step_at (H : Nice x w g) {I : ℕ} {e} (he : (requestTrace x g)[I]? = some e) : ∃ z n c, mosaicCaller x n = some c ∧ finiteCaller x g = some c ∧ 0 < (mosaicTrace x n).length ∧ requestState x g I = some z ∧ requestState x g (I + 1) = some e.after ∧
    (∀ i, mosaicState x n i = requestState x g i) ∧ (mosaicTrace x n)[I]? = some e ∧ IsPeelEvent x.2.1 z e ∧ P874.Split z e.child e.after.disk (exposedOperation x.2.1 z e) := by
  obtain ⟨n, c, c1, c2, h0, -⟩ := H
  have hf := names c1 c2
  have he' := he
  rw [← P873.trace_same hf] at he'
  obtain ⟨z, hz, hv, -, hsp, hn⟩ := step_data c1 he'
  exact ⟨z, n, c, c1, c2, h0, P873.state_same hf I ▸ hz, P873.state_same hf _ ▸ hn, fun i => P873.state_same hf i, he', hv, hsp⟩

/-- **A label on the rim of a positive child** is new, and on no side of the mother. -/
theorem nev_face (H : Nice x w g) {I : ℕ} {e} (he : (requestTrace x g)[I]? = some e) {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) (hv : v ∈ e.child.boundary) {z} (hz : requestState x g I = some z) :
    Nev x g v ∧ (∃ d ∈ range z.disk.dart, sideNumber d = v) ∧ v ∉ z.disk.boundary := by
  obtain ⟨z', n, c, c1, c2, h0, k1, k2, k3, k4, k5, k6⟩ := step_at H he
  cases hz.symm.trans k1
  obtain ⟨d, hd, hdv⟩ := slot_of hv
  obtain ⟨f, hf, hfe⟩ := (P659.event_sub k5).1
  have hdz : d ∈ range z.disk.dart := by
    obtain ⟨t, rfl⟩ := hd
    exact ⟨f t, (hfe t).symm⟩
  have hn : v ∉ z.disk.boundary := P961.face_child_new k5 (oldBoundary_of_subset k5.1.1 fun _ h => h) hs v hv
  refine ⟨fun N s' h h1 => ?_, ⟨d, hdz, hdv⟩, hn⟩
  obtain ⟨y, hy, k⟩ := id h1
  rcases le_or_gt N I with hN | hN
  · refine hn (old_mem (P2253.side_later H hN hy hz s').1 (List.mem_of_getElem? k) ⟨d, hdz, hdv⟩)
  · obtain ⟨d', hd', e'⟩ := slot_of (sit_bd H hy h1)
    obtain rfl := P656.sideNumber_injective (e'.trans hdv.symm)
    rw [← k3] at hy k2
    exact Set.disjoint_left.1 k6.disj hd ((state_anti c1 (show I + 1 ≤ N by omega) k2 hy).2 hd')

/-- Darts along a line of children. -/
theorem way_dart {b : S12.Address} (W : Way x w b g) {c c'} (h : finiteCaller x b = some c) (h' : finiteCaller x g = some c') : range c'.disk.dart ⊆ range c.disk.dart := by
  induction W generalizing c' with
  | refl => cases h.symm.trans h'; exact subset_rfl
  | tail _ hs ih =>
    obtain ⟨H, i, rfl, d, e, I, b1, b2, b3⟩ := hs
    cases h'.symm.trans b3
    refine Subset.trans ?_ (ih b1)
    obtain ⟨z, n, c₁, c1, c2, h0, k1, k2, k3, k4, k5, k6⟩ := step_at H b2
    cases c2.symm.trans b1
    obtain ⟨f, hf, hfe⟩ := (P659.event_sub k5).1
    rw [P505.detachedCaller_disk]
    rintro _ ⟨t, rfl⟩
    refine (state_anti c1 (Nat.zero_le _) (P874.requestState_zero c1) (k3 I ▸ k1)).2 ⟨f t, (hfe t).symm⟩

/-- A label of a side is a label of the disk. -/
theorem sit_dart (H : Nice x w a) {N : ℕ} {s : F14.Side} {h : ℕ} (h1 : Sit x a N s h v) : ∃ c, finiteCaller x a = some c ∧ ∃ d ∈ range c.disk.dart, sideNumber d = v := by
  obtain ⟨z, hz, k⟩ := h1
  obtain ⟨c, hc, h2⟩ := P2253.Place.dart H (.inr ⟨N, z, s, hz, rfl⟩)
  exact ⟨c, hc, h2 v (List.mem_of_getElem? k)⟩

section consumed
variable (H : Nice x w g) {I : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : (requestTrace x g)[I]? = some e) {s : F14.Side} {h : ℕ} (h1 : Sit x g I s h v) (hn : v ∉ e.after.disk.boundary ++ e.child.boundary)
include H he h1 hn

/-- **After it was consumed** the label is on no side. -/
theorem nev_after {N : ℕ} (hN : I < N) (s' : F14.Side) (h' : ℕ) : ¬ Sit x g N s' h' v := fun h2 => by
  obtain ⟨z, n, c, c1, c2, h0, k1, k2, k3, k4, k5, k6⟩ := step_at H he
  obtain ⟨z0, hz0, k⟩ := id h1
  cases k1.symm.trans hz0
  obtain ⟨y, hy, k'⟩ := id h2
  obtain ⟨d, hd, hdv⟩ := slot_of (sit_bd H hy h2)
  rw [← k3] at hy
  have hd' := (state_anti c1 (show I + 1 ≤ N by omega) (k3 (I + 1) ▸ k2) hy).2 hd
  exact hn (List.mem_append_left _ (old_mem (P2253.side_later H (Nat.le_succ I) k1 k2 s).1 (List.mem_of_getElem? k) ⟨d, hd', hdv⟩))

/-- It is on no side below. -/
theorem nev_below {i : ℕ} (B : Born x g i) (W : Way x w (child g i) a) (H' : Nice x w a) : Nev x a v := fun N s' h' h2 => by
  obtain ⟨c', hc', d, hd, hdv⟩ := sit_dart H' h2
  obtain ⟨c, e', I', b1, b2, b3⟩ := id B
  have hd1 := way_dart W b3 hc' hd
  rw [P505.detachedCaller_disk] at hd1
  obtain ⟨z, n, c₁, c1, c2, h0, k1, k2, k3, k4, k5, k6⟩ := step_at H he
  obtain ⟨z', n', c₁', c1', c2', h0', k1', k2', k3', k4', k5', k6'⟩ := step_at H b2
  obtain ⟨z0, hz0, k⟩ := id h1
  cases k1.symm.trans hz0
  have hdz' : d ∈ range z'.disk.dart := by
    obtain ⟨f, hf, hfe⟩ := (P659.event_sub k5').1
    obtain ⟨t, rfl⟩ := hd1
    exact ⟨f t, (hfe t).symm⟩
  rcases lt_trichotomy I' I with hI | rfl | hI
  · -- the child was cut off before
    obtain ⟨d', q1, q2⟩ := slot_of (sit_bd H k1 h1)
    obtain rfl := P656.sideNumber_injective (q2.trans hdv.symm)
    exact Set.disjoint_left.1 k6'.disj hd1 ((state_anti c1' (show I' + 1 ≤ I by omega) (k3' (I' + 1) ▸ k2') (k3' I ▸ k1)).2 q1)
  · cases he.symm.trans b2
    cases k1.symm.trans k1'
    obtain ⟨f, hf, hfe⟩ := (P659.event_sub k5).1
    have hS : OldBoundary (z.frame.sideList s) z.disk := (P2253.side_later H le_rfl k1 k1 s).1
    exact hn (List.mem_append_right _ (old_mem (oldBoundary_sub hS hf hfe) (List.mem_of_getElem? k) ⟨d, hd1, hdv⟩))
  · have hd' := (state_anti c1 (show I + 1 ≤ I' by omega) (k3 (I + 1) ▸ k2) (k3 I' ▸ k1')).2 hdz'
    exact hn (List.mem_append_left _ (old_mem (P2253.side_later H (Nat.le_succ I) k1 k2 s).1 (List.mem_of_getElem? k) ⟨d, hd', hdv⟩))
end consumed

/-- **Incomparable callers.** -/
theorem nev_apart (H : Nice x w a) (H' : Nice x w g) (h1 : a ≠ g) (h2 : ¬ P594.Above a g) (h3 : ¬ P594.Above g a) {N : ℕ} {s : F14.Side} {h : ℕ} (hv : Sit x g N s h v) : Nev x a v := fun N' s' h' h4 => by
  obtain ⟨c, hc, d, hd, e⟩ := sit_dart H h4
  obtain ⟨c', hc', d', hd', e'⟩ := sit_dart H' hv
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  have D : Disjoint (range c.disk.dart) (range c'.disk.dart) := by
    by_cases h : g <+: a
    · by_cases h' : a <+: g
      · exact absurd (h'.eq_of_length_le h.length_le) h1
      · exact (P1158.callers_apart hc' hc h' h3).symm
    · exact P1158.callers_apart hc hc' h h2
  exact Set.disjoint_left.1 D hd hd'

/-- **A label above all heights of the step I** is new after it. -/
theorem new_high (H : Nice x w g) {I M : ℕ} {k : Fin 2} {h : ℕ} (hIM : I ≤ M) (h1 : Sit x g M (P1798.sg k) h v) {z} (hz : requestState x g I = some z) (hh : (z.frame.sideList (P1798.sg k)).length ≤ h) :
    v ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, sideNumber d = v := by
  obtain ⟨y, hy, k1⟩ := id h1
  have hb := sit_bd H hy h1
  obtain ⟨n, c, c1, c2, h0, -⟩ := H
  rw [← P873.state_same (names c1 c2)] at hz hy
  obtain ⟨q1, q2⟩ := side_old c1 h0 hIM hz hy k1
  obtain ⟨d, hd, e⟩ := slot_of hb
  refine ⟨fun hm => ?_, d, (state_anti c1 hIM hz hy).2 hd, e⟩
  have := (List.getElem?_eq_some_iff.1 (q2 (q1.1 hm))).1
  omega

end CriticalFK.P2260
#print axioms CriticalFK.P2260.nev_below
#print axioms CriticalFK.P2260.new_high
