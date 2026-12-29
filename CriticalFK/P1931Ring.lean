import CriticalFK.P1931Word
import CriticalFK.P1927Stage

/-! P1931: a ring in one map, its triangles numbered by their places in the word of the runs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P1487 P1492 P1488 P1927

variable {n : ℕ+} {M : ST1.Decorated n}

/-- A ring of `T` with the child `C` and the next polygon `E`: `lk i b` are the two sides of triangle `i` in the ring, `bse i` its base. -/
structure RingD (T C E : EmbeddedDisk M) (side : F14.Side) (runs l : List ℕ) (lk : ℕ → Bool → TutteSide M) (bse : ℕ → TutteSide M)
    (rt : Bool → TutteSide M) : Prop where
  hl : l = if side = .left then runs else runs.reverse
  one : 0 < l.length
  sum : l.sum = C.filling.1
  per : E.filling.1 + 2 = T.filling.1 + l.length
  rt0 : Rt T rt
  flag : ∀ {i b u}, P1488.RingFlag T C side runs i b u ↔ i < (wd l).length ∧ lk i b = .inl u
  inl : ∀ i < (wd l).length, ∀ b, ∃ t, lk i b = .inl t
  tri : ∀ {i b t}, i < (wd l).length → lk i b = .inl t → lk i (!b) = .inl (seam M t) ∧ bs M t = bse i
  bit : ∀ {i b t c}, (wd l)[i]? = some c → lk i b = .inl t → ((t.2 = decide (¬ P84.Occ M t)) ↔ b = c)
  occ : ∀ {i b t c}, (wd l)[i]? = some c → lk i b = .inl t → decide (P84.Occ M t) = bif c then T.blue else !T.blue
  flip1 : ∀ i, i + 1 < (wd l).length → tutteFlip M (lk i true) = lk (i+1) false
  wrap : tutteFlip M (lk ((wd l).length - 1) true) = lk 0 false
  root : bse 0 = rt true
  outer : ∀ m, 1 ≤ m → m < l.length → ∃ j < E.filling.1, sd E j = some (bse (basePos l m)) ∧ (side = .left → j + 1 = m) ∧
    (side = .right → j = 0 ∧ m + 1 = l.length ∨ j + l.length = E.filling.1 + m + 1 ∧ m + 1 < l.length)
  inner : ∀ m (h : m < l.length), ∀ t < l[m], sd C ((C.filling.1 - (pre l m + t)) % C.filling.1) = some (bse (basePos l m + 1 + t))
  lkT : ∀ i < (wd l).length, ∀ b, lk i b ∈ range T.dart
  lkC : ∀ i < (wd l).length, ∀ b, lk i b ∉ range C.dart
  lkE : ∀ i < (wd l).length, ∀ b, lk i b ∉ range E.dart
  bC : C.blue = !T.blue
  bE : E.blue = T.blue

theorem runWord_wd (side : F14.Side) (runs : List ℕ) : runWord side runs = wd (if side = .left then runs else runs.reverse) := rfl

theorem ct_all_false (l : List ℕ) : ct (wd l) false (wd l).length = l.sum := by
  have h := P490.run_false .left l
  rwa [runWord_wd] at h

theorem ringD_of {T C E : EmbeddedDisk M} {side : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (h : EmbeddedStep T (.face side runs) C E) :
    ∃ lk bse rt, RingD T C E side runs (if side = .left then runs else runs.reverse) lk bse rt := by
  obtain ⟨D, hr, hm⟩ := h
  obtain ⟨rt, lk, h1⟩ := face_at hT hm
  have h2 : ∀ i b u, P1488.RingFlag T C side runs i b u ↔ ∃ hi : i < (runWord side runs).length, lk (⟨i,hi⟩, b) = .inl u :=
    fun i b u => ringFlag_iff hT hm h1
  have gC := (face_cut hT hm).1.gC
  have gD := (face_cut hT hm).1.gE
  obtain ⟨-, -, -, -, -, -, -, bC, bD, -⟩ := hm
  obtain ⟨rE, pE, bE, -⟩ := reroot_sd hr
  have hk : (if side = .left then runs else runs.reverse).length = runs.length := by split_ifs <;> simp
  revert lk
  rw [runWord_wd]
  generalize hle : (if side = .left then runs else runs.reverse) = l at *
  intro lk h1 h2
  have w0 : ∀ {i : ℕ} (hi : i < (wd l).length) {c}, (wd l)[i]? = some c → (wd l)[(⟨i,hi⟩ : Fin (wd l).length)] = c := fun hi c hc => by
    rw [List.getElem?_eq_getElem hi] at hc; exact Option.some.inj hc
  have onw : 0 < l.length := by rw [hk]; exact h1.one
  have cT := h1.countT
  have cF := h1.countF
  have per := h1.per
  have pT : 0 < T.filling.1 := by
    by_contra h0
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h1.root.zero
    have := pos_of_dart a; omega
  have sl : ∀ {m}, m < l.length → basePos l m < (wd l).length := fun hm => by
    rw [← basePos_all l le_rfl]; exact basePos_lt hm hm
  have sr : ∀ {m} (hm : m < l.length) {t}, t < l[m] → basePos l m + 1 + t < (wd l).length := fun {m} hm {t} ht => by
    have a := basePos_mono l (show m + 1 ≤ l.length from hm)
    rw [basePos_all l le_rfl, basePos_eq (show m + 1 ≤ l.length from hm), pre_succ hm] at a
    have b := basePos_eq hm.le
    omega
  have g0 : 0 < (wd l).length := by have := sl onw; omega
  let lk' : ℕ → Bool → TutteSide M := fun i b => if hi : i < (wd l).length then lk (⟨i,hi⟩, b) else rt b
  let bse : ℕ → TutteSide M := fun i => if hi : i < (wd l).length then tutteNext M (lk (⟨i,hi⟩, !(wd l)[(⟨i,hi⟩ : Fin (wd l).length)])) else rt false
  have el : ∀ {i} (hi : i < (wd l).length) (b), lk' i b = lk (⟨i,hi⟩, b) := fun hi b => dite_eq_left hi
  have eb : ∀ {i} (hi : i < (wd l).length), bse i = tutteNext M (lk (⟨i,hi⟩, !(wd l)[(⟨i,hi⟩ : Fin (wd l).length)])) := fun hi => dite_eq_left hi
  refine ⟨lk', bse, rt, {
    hl := hle.symm
    one := onw
    sum := by rw [← cF, ct_all_false]
    per := by omega
    rt0 := h1.root
    flag := fun {i b u} => ?_
    inl := fun i hi b => by rw [el hi]; exact h1.inl _
    tri := fun {i b t} hi ht => ?_
    bit := fun {i b t c} hc ht => ?_
    occ := fun {i b t c} hc ht => ?_
    flip1 := fun i hi => ?_
    wrap := ?_
    root := ?_
    outer := fun m m0 hm => ?_
    inner := fun m hm t ht => ?_
    lkT := fun i hi b => by rw [el hi]; exact h1.lkT _
    lkC := fun i hi b => by rw [el hi]; exact h1.lkC _
    lkE := fun i hi b => by rw [el hi, rE]; exact h1.lkE _
    bC := bC
    bE := bE.trans bD }⟩
  · rw [h2]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, by rw [el hi]; exact h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, by rw [el hi] at h; exact h⟩
  · rw [el hi] at ht ⊢
    obtain ⟨a, b, -⟩ := h1.tri ht
    exact ⟨a, b.symm.trans (eb hi).symm⟩
  · have hi := (List.getElem?_eq_some_iff.1 hc).1
    rw [el hi] at ht
    rw [← P1492.first_iff, (h1.tri ht).2.2, w0 hi hc]
  · have hi := (List.getElem?_eq_some_iff.1 hc).1
    rw [el hi] at ht
    rw [h1.occ gC gD bD ht, w0 hi hc, bC]
  · rw [el (by omega : i < _), el hi, h1.flip1]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hi)
  · rw [el (by omega : (wd l).length - 1 < _), el g0, h1.flip1]
    congr 2
    exact Fin.ext (by change ((wd l).length - 1 + 1) % (wd l).length = 0; rw [Nat.sub_add_cancel g0, Nat.mod_self])
  · obtain ⟨a, b, -⟩ := at_base l 0 onw
    rw [basePos_zero] at a b
    rw [eb g0]; exact h1.base0 _ (w0 g0 a) b
  · obtain ⟨a, b, -⟩ := at_base l m hm
    have c := h1.baseE _ (w0 (sl hm) a) (fun h0 => by have h0 : ct (wd l) true (basePos l m) = 0 := h0; omega)
    change sd D (ct _ _ (basePos l m) - 1) = _ at c
    rw [b, ← eb (sl hm)] at c
    have hk' := hk
    cases side
    · refine ⟨m - 1, by omega, ?_, fun _ => by omega, fun h => (nomatch h)⟩
      obtain ⟨-, -, -, s4⟩ := reroot_sd hr
      rw [s4 (m-1) (by omega)]; simp only [ringRoot, ite_true, Nat.add_zero]; rw [Nat.mod_eq_of_lt (show m - 1 < D.filling.1 by omega)]; exact c
    · by_cases g : m + 1 = l.length
      · refine ⟨0, by omega, ?_, fun h => (nomatch h), fun _ => .inl ⟨rfl, g⟩⟩
        obtain ⟨j, c1, c2⟩ := right_ring_sd h1.one hr (i := 0) (by omega)
        rw [c1, ← c]; congr 1; omega
      · refine ⟨E.filling.1 + m + 1 - l.length, by omega, ?_, fun h => (nomatch h), fun _ => .inr ⟨by omega, by omega⟩⟩
        obtain ⟨j, c1, c2⟩ := right_ring_sd h1.one hr (i := E.filling.1 + m + 1 - l.length) (by omega)
        rw [c1, ← c]; congr 1; omega
  · obtain ⟨a, -, b⟩ := at_run l m hm t ht
    have c := h1.baseC _ (w0 (sr hm ht) a)
    change sd C ((_ - ct _ _ (basePos l m + 1 + t)) % _) = _ at c
    rw [b, ← eb (sr hm ht)] at c
    exact c

end CriticalFK.P1931
