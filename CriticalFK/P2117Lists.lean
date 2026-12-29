import CriticalFK.P1649Slice
import CriticalFK.P1649Arcs

/-! P2117: the four interfaces which slices create, as relations between labels and numbers: an arc of a rim read forwards (`straight_rel`) or backwards (`turned_rel`), and slots of the side of the step just after the jump
(`outer_rel`). One finite map. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2117
open I01 S08 P965 P872 P865 P1514 P1649

variable {x : PalmSample} {n : S12.Address}

theorem mem_zip {l : List ℕ} {v d : ℕ} : (v,d) ∈ l.zipIdx ↔ l[d]? = some v := by
  rw [List.mem_zipIdx_iff_getElem?]

/-- An arc read forwards. -/
theorem straight_rel {c} (hc : mosaicCaller x n = some c) {lo hi : ℕ} (hh : hi ≤ c.disk.boundary.length) (v d : ℕ) :
    (v,d) ∈ (P965.arc c.disk.boundary id lo hi).zipIdx ↔ ∃ p : ℕ, Rim x n p v ∧ lo ≤ p ∧ p < hi ∧ (d : ℤ) = p - lo := by
  rw [mem_zip]
  constructor
  · intro h
    have hk := (List.getElem?_eq_some_iff.1 h).1
    simp only [P965.arc, List.length_map, List.length_range'] at hk
    have hl : lo + d < c.disk.boundary.length := by omega
    refine ⟨lo + d,⟨c,hc,?_⟩,by omega,by omega,by push_cast; ring⟩
    simp only [P965.arc, List.getElem?_map, List.getElem?_range' hk, Option.map_some, Nat.one_mul, id, List.getElem?_eq_getElem hl, Option.getD_some] at h
    rw [List.getElem?_eq_getElem hl]; exact h
  · rintro ⟨p,⟨c',h1,h2⟩,h3,h4,h5⟩
    cases hc.symm.trans h1
    have hk : d < hi - lo := by omega
    have e : lo + d = p := by omega
    simp only [P965.arc, List.getElem?_map, List.getElem?_range' hk, Option.map_some, Nat.one_mul, id, e, h2, Option.getD_some]

/-- An arc read backwards from the root. -/
theorem turned_rel {c} (hc : mosaicCaller x n = some c) {R lo hi : ℕ} (hR : c.disk.boundary.length = R) (hh : hi ≤ R) (v d : ℕ) :
    (v,d) ∈ (P965.arc c.disk.boundary (fun r => (R - r) % R) lo hi).zipIdx ↔
      ∃ p : ℕ, Rim x n p v ∧ ((1 ≤ p ∧ (R : ℤ) - hi < p ∧ (p : ℤ) ≤ R - lo ∧ (d : ℤ) = R - lo - p) ∨ (p = 0 ∧ lo = 0 ∧ 0 < hi ∧ d = 0)) := by
  rw [mem_zip]
  constructor
  · intro h
    have hk := (List.getElem?_eq_some_iff.1 h).1
    simp only [P965.arc, List.length_map, List.length_range'] at hk
    have hl : (R - (lo + d)) % R < c.disk.boundary.length := by rw [hR]; exact Nat.mod_lt _ (by omega)
    refine ⟨(R - (lo + d)) % R,⟨c,hc,?_⟩,?_⟩
    · simp only [P965.arc, List.getElem?_map, List.getElem?_range' hk, Option.map_some, Nat.one_mul, List.getElem?_eq_getElem hl, Option.getD_some] at h
      rw [List.getElem?_eq_getElem hl]; exact h
    · by_cases h0 : lo + d = 0
      · right; rw [h0, Nat.sub_zero, Nat.mod_self]; omega
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨p,⟨c',h1,h2⟩,h3⟩
    cases hc.symm.trans h1
    have hp := (List.getElem?_eq_some_iff.1 h2).1
    have hk : d < hi - lo := by omega
    have e : (R - (lo + d)) % R = p := by
      rcases h3 with h3 | ⟨rfl,h3,h4,h5⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [h3, h5]; simp
    simp only [P965.arc, List.getElem?_map, List.getElem?_range' hk, Option.map_some, Nat.one_mul, e, h2, Option.getD_some]

/-- **The outer side of a slice of a designated ring**: d is linear in the depth y below the active slot, on the side of the step. -/
theorem outer_rel {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m)
    {c} (hc : mosaicCaller x r.address = some c) (h0 : 0 < (mosaicTrace x r.address).length) {z e s runs} (hz : jumpAt x P h m r.address i z e) (hs : e.step = .face s runs) (h2 : 3 ≤ runs.length)
    (hw : e.after.Valid) (hpe : IsPeelEvent x.2.1 z e) {l : ℕ} (hl : mosaicState x r.address l = some e.after) {lo hi' : ℕ} (e1 : lo = ⌊(runs.length : ℝ) * (cuts m r).1⌋₊) (e2 : hi' = ⌊(runs.length : ℝ) * (cuts m r).2⌋₊) :
    lo ≤ hi' ∧ hi' ≤ runs.length ∧ sideLen x r.address l s + 2 = (z.frame.sideList s).length + runs.length ∧
    (∀ v d, (v,d) ∈ chartInterface x P h m (i,true,0) ↔ ∃ y : ℤ, 0 ≤ y ∧ Dep x r.address l s y v ∧
      if s = .left then (lo : ℤ) ≤ y + 1 ∧ y + 1 < hi' ∧ (d : ℤ) = y + 1 - lo else (lo : ℤ) ≤ y ∧ y < hi' ∧ y ≤ runs.length - 2 ∧ (d : ℤ) = hi' - 1 - y) ∧
    ∀ v d, (v,d) ∈ chartInterface x P h m (i,true,0) → v ∈ e.after.disk.boundary ∧ v ∉ z.disk.boundary := by
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := P1648.outer_one hi hr hv hc h0 hz hs (by omega) hw hpe
  rw [← e1, ← e2] at k1 k5
  rw [← e2] at k2
  obtain ⟨-,f1,-⟩ := P1647.face_eats hc h0 hz.1 hz.2 hs (by omega)
  have hlen : sideLen x r.address l s + 2 = (z.frame.sideList s).length + runs.length := by rw [P1647.sideLen_eq hl]; omega
  have hB : e.after.disk.boundary.length = e.after.frame.left.length + e.after.frame.right.length + 2 := (P1648.slot_place hw k3).1
  have hsd : (e.after.frame.sideList s).length = sideLen x r.address l s := (P1647.sideLen_eq hl s).symm
  have k6' : ∀ v d, (v,d) ∈ chartInterface x P h m (i,true,0) → v ∈ e.after.disk.boundary ∧ v ∉ z.disk.boundary := fun v d hvd => k6 v (List.mem_map.2 ⟨_,hvd,rfl⟩)
  -- the boundary number k and the depth y
  have at' : ∀ {k : ℕ} {v : ℕ} {y : ℤ}, 0 ≤ y → y ≤ sideLen x r.address l s → (k : ℤ) = P1648.act0 s runs.length - P1648.sg s * y → e.after.disk.boundary[k]? = some v → Dep x r.address l s y v :=
    fun a b c d => side_place hl hw k3 s a b c d
  refine ⟨k1,k2,hlen,fun v d => ⟨fun hvd => ?_,?_⟩,k6'⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.1 (k6' v d hvd).1
    have hR := (k5 k d).1 ⟨k,v,d,rfl,rfl,hk,hvd⟩
    cases s with
    | left =>
      simp only [P1648.low0, ite_true] at hR
      refine ⟨k,by omega,at' (by omega) (by omega) (by simp [P1648.act0, P1648.sg]) hk,?_⟩
      rw [ite_eq_left rfl]; omega
    | right =>
      simp only [P1648.low0, reduceCtorEq, ite_false] at hR
      refine ⟨runs.length - 2 - k,by omega,at' (by omega) (by omega) (by simp only [P1648.act0, P1648.sg, reduceCtorEq, ite_false]; omega) hk,?_⟩
      rw [ite_eq_right (by simp)]; omega
  · rintro ⟨y,h3,h4,h5⟩
    obtain ⟨k,hk⟩ : ∃ k : ℕ, (k : ℤ) = P1648.act0 s runs.length - P1648.sg s * y := by
      refine ⟨_,Int.toNat_of_nonneg ?_⟩
      cases s with
      | left => simp only [P1648.act0, P1648.sg, ite_true]; omega
      | right => simp only [P1648.act0, P1648.sg, reduceCtorEq, ite_false]; rw [ite_eq_right (by simp)] at h5; omega
    have hb : k < e.after.disk.boundary.length ∧ y ≤ sideLen x r.address l s := by
      cases s with
      | left => simp only [P1648.act0, P1648.sg, ite_true, SlotFrame.sideList] at *; omega
      | right => simp only [P1648.act0, P1648.sg, reduceCtorEq, ite_false, SlotFrame.sideList] at *; omega
    have hv' := List.getElem?_eq_getElem hb.1
    obtain rfl := h4.val (at' h3 hb.2 hk hv')
    obtain ⟨k',w,d',a1,a2,h6,h7⟩ := (k5 k d).2 (by
      cases s with
      | left => simp only [P1648.act0, P1648.sg, P1648.low0, ite_true] at *; omega
      | right => simp only [P1648.act0, P1648.sg, P1648.low0, reduceCtorEq, ite_false] at *; omega)
    obtain rfl : k' = k := by exact_mod_cast a1
    obtain rfl : d' = d := by exact_mod_cast a2
    cases hv'.symm.trans h6
    exact h7

end CriticalFK.P2117
#print axioms CriticalFK.P2117.outer_rel
