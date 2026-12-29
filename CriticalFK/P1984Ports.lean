import CriticalFK.P1984Frames
import CriticalFK.P1648Read
import CriticalFK.P1681Count
import CriticalFK.P1647Jump
import CriticalFK.P1618Code
import CriticalFK.P1598Sizes

/-! P1984: the interfaces of corresponding pieces are the same up to the names, so the two charts have the same code (`Match.code_eq`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865
open P1302 (callers childStep readsTarget entered)
open P1980 (mapF)
open P1598 (rq pc)
open P1618 (lift)
open P965 (arc innerBefore)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {N L : S12.Address → ℕ}

/-- The two charts have the same places, and the slices have equal sums. -/
structure Match (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) (N L : S12.Address → ℕ) : Prop where
  kin : Kin c x y N L
  nil : [] ∈ callers c
  red : [0] ∈ callers c
  validx : ∀ i r, (rq c)[i]? = some r → (pc c x P m i r).Valid P (rq c) m
  validy : ∀ i r, (rq c)[i]? = some r → (pc c y P m i r).Valid P (rq c) m
  first : ∀ i r, (rq c)[i]? = some r → (pc c y P m i r).first = (pc c x P m i r).first
  last : ∀ i r, (rq c)[i]? = some r → (pc c y P m i r).last = (pc c x P m i r).last
  here : ∀ i r, (rq c)[i]? = some r → (∀ t u, r ≠ .central t u) → r.address ∈ callers c ∧ (pc c x P m i r).first ≤ N r.address ∧
    (pc c x P m i r).last ≤ N r.address
  jump : ∀ i r, (rq c)[i]? = some r → r.isJump = true → (pc c x P m i r).first ∈ entered c x r.address
  ring : ∀ i r, (rq c)[i]? = some r → isRing r = true → ∀ e e' s runs runs', (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e →
    (mosaicTrace y r.address)[(pc c x P m i r).first]? = some e' → e.step = .face s runs → e'.step = .face s runs' →
    (runs'.take ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊).sum = (runs.take ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊).sum ∧
    (runs'.take ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊).sum = (runs.take ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊).sum
  mid : ∀ (i : ℕ) (t u : MosaicTime), (rq c)[i]? = some (MosaicRequest.central t u) →
    ((P1302.centralRuns y).take ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊).sum = ((P1302.centralRuns x).take ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊).sum ∧
    ((P1302.centralRuns y).take ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊).sum = ((P1302.centralRuns x).take ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊).sum
  marks : chartMarkKeys y c.key.requests = chartMarkKeys x c.key.requests

section lists
variable {φ : Equiv.Perm ℕ}

theorem zip_map (l : List ℕ) : (l.map φ).zipIdx = lift φ l.zipIdx := by
  unfold lift; rw [← List.zipIdx_map]

theorem labels_map (b : SlotFrame) (s : F14.Side) : sideLabels (mapF φ b) s = lift φ (sideLabels b s) := by
  unfold sideLabels
  rw [P1980.side_map, ← List.map_reverse]
  exact zip_map (φ := φ) (b.active :: (b.sideList s).reverse)

theorem lift_filter {p q : ℕ → Bool} (l : List (ℕ × ℕ)) (h : ∀ v, q (φ v) = p v) :
    (lift φ l).filter (fun a => q a.1) = lift φ (l.filter fun a => p a.1) := by
  unfold lift
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun a _ => by simp only [Function.comp_apply, Prod.map_fst, h]

theorem fresh_sides {w : PeelState (ST1.representative x.2.1.1.1)} {w' : PeelState (ST1.representative y.2.1.1.1)} (hf : w'.frame = mapF φ w.frame)
    {old old' : List ℕ} (h : ∀ v, φ v ∈ old' ↔ v ∈ old) : w'.freshSides old' = (w.freshSides old).map (lift φ) := by
  unfold PeelState.freshSides
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rw [hf, labels_map]
  exact lift_filter (p := fun v => decide (v ∉ old)) (q := fun v => decide (v ∉ old')) _ fun v => decide_eq_decide.2 (not_congr (h v))

theorem mem_frame {w : PeelState (ST1.representative x.2.1.1.1)} {w' : PeelState (ST1.representative y.2.1.1.1)} (hw : w.Valid) (hw' : w'.Valid)
    (hf : w'.frame = mapF φ w.frame) (v : ℕ) : φ v ∈ w'.disk.boundary ↔ v ∈ w.disk.boundary := by
  rw [P1649.mem_boundary hw, P1649.mem_boundary hw', hf]
  refine or_congr φ.injective.eq_iff (or_congr φ.injective.eq_iff (exists_congr fun s => exists_congr fun h => ?_))
  rw [P1980.side_map, List.getElem?_map]
  constructor
  · intro h1
    obtain ⟨u, h2, h3⟩ := Option.map_eq_some_iff.1 h1
    rw [h2, φ.injective h3]
  · intro h1; rw [h1]; rfl

theorem arc_map (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ) (h : ∀ r, u ≤ r → r < v → f r < B.length) : arc (B.map φ) f u v = (arc B f u v).map φ := by
  unfold arc
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range'_1] at hr
  have h1 := h r (by omega) (by omega)
  simp only [Function.comp_apply, List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some]
end lists

theorem boundary_new {k} (hk : mosaicCaller x a = some k) {t : ℕ} {z e s runs} (hz : mosaicState x a t = some z) (he : (mosaicTrace x a)[t]? = some e)
    (hs : e.step = .face s runs) (i : ℕ) (hi : i + 1 < runs.length) : i < e.after.disk.boundary.length := by
  obtain ⟨xs, h1, -, h3, h4⟩ := face_new hk hz he hs (by omega)
  by_cases h5 : s = .left
  · rcases Nat.eq_zero_or_pos i with rfl | h6
    · have := (List.getElem?_eq_some_iff.1 h3).1
      simp only [newAt, h5, ite_true] at this; omega
    · have := h4 (runs.length - 2 - i) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at this
      have := (List.getElem?_eq_some_iff.1 this.symm).1
      simp only [newAt, h5, ite_true] at this; omega
  · rcases Nat.lt_or_ge i (runs.length - 2) with h6 | h6
    · have := h4 i h6
      rw [List.getElem?_eq_getElem (by omega)] at this
      have := (List.getElem?_eq_some_iff.1 this.symm).1
      simpa only [newAt, h5, ite_false] using this
    · have := (List.getElem?_eq_some_iff.1 h3).1
      simp only [newAt, h5, ite_false] at this; omega

theorem getD_lift {φ : Equiv.Perm ℕ} {l l' : List (List (ℕ × ℕ))} (h : l' = l.map (lift φ)) (k : ℕ) : (l'[k]?).getD [] = lift φ ((l[k]?).getD []) := by
  rw [h, List.getElem?_map]
  cases l[k]? <;> rfl

/-- Inner bases below an outer number in the central ring. -/
theorem inner_mid {x : PalmSample} {p} (hp : embeddedCut (markedLoop x) = some p) {o : ℕ} (ho : o ≤ palmBlue x) :
    innerBefore (centralPanel x) o = ((P1302.centralRuns x).take o).sum := by
  have h1 := P1681.inner_central hp ho
  have h2 := P1117.fibre_sum (centralPanel x) 0 o
  simp only [Nat.zero_add] at h2
  have h3 : (P1302.centralRuns x).take o = (List.range o).map fun k => P1117.fibre (centralPanel x) k - 1 := by
    unfold P1302.centralRuns
    rw [← List.map_take, List.take_range, min_eq_left ho]; rfl
  have h4 := P1117.sum_pred (P1117.fibre (centralPanel x)) o ((P1117.central_fibre x).imp (fun h k hk => h k (by omega)) id)
  rw [h3, h4, ← h2, h1]
  omega

namespace Match
variable (M : Match c P m x y N L) {φ : Equiv.Perm ℕ} (hφ : Carries c x y φ)
include M

theorem uses {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (h1 : ∀ a, r ≠ .terminal a .start) (h2 : ∀ t u, r ≠ .central t u) :
    readsTarget c r.address := ⟨r, List.mem_of_getElem? hi, rfl, h1 _, h2⟩

include hφ

theorem data {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    ∃ z z' e e', (pc c x P m i r).before = some z ∧ (pc c y P m i r).before = some z' ∧ (pc c x P m i r).events = [e] ∧ (pc c y P m i r).events = [e'] ∧
      mosaicState x r.address (pc c x P m i r).first = some z ∧ mosaicState y r.address (pc c x P m i r).first = some z' ∧
      (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧ (mosaicTrace y r.address)[(pc c x P m i r).first]? = some e' ∧
      Alike e.step e'.step ∧ z'.frame = mapF φ z.frame ∧ e'.after.frame = mapF φ e.after.frame ∧ e'.child.boundary = e.child.boundary.map φ ∧
      (∀ s runs, e.step = .face s runs → ∀ i, i + 1 < runs.length → e'.after.disk.boundary[i]? = (e.after.disk.boundary[i]?).map φ) ∧
      z.Valid ∧ z'.Valid ∧ e.after.Valid ∧ e'.after.Valid ∧ e'.step.child = e.step.child := by
  have hc : ∀ t u, r ≠ .central t u := fun t u h => by rw [h] at hj; cases hj
  have ht : ∀ a, r ≠ .terminal a .start := fun a h => by rw [h] at hj; cases hj
  obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hj (M.validx i r hi)
  obtain ⟨z', e', h1', h2', h3', h4'⟩ := jump_before hi hj (M.validy i r hi)
  have hfst : (readMosaicPiece y P (rq c) m i r).first = (readMosaicPiece x P (rq c) m i r).first := M.first i r hi
  rw [hfst] at h1' h2'
  obtain ⟨ha, -, hl⟩ := M.here i r hi hc
  have hl2 := (P1514.jump_first hj hi (M.validx i r hi)).2
  have hlt : (pc c x P m i r).first < N r.address := by
    have : (pc c x P m i r).last = (pc c x P m i r).first + 1 := hl2
    omega
  obtain ⟨w, w', g1, g2, g3⟩ := M.kin.frames hφ ha (.inl (M.uses hi ht hc)) hlt.le
  cases h1.symm.trans g1
  cases h1'.symm.trans g2
  obtain ⟨u, u', k1, k2, k3, k4⟩ := M.kin.step _ ha _ hlt
  cases h2.symm.trans k1
  cases h2'.symm.trans k2
  obtain ⟨d, hd⟩ := M.kin.left.caller _ ha
  obtain ⟨d', hd'⟩ := M.kin.right.caller _ ha
  have hch := k4 (M.jump i r hi hj)
  obtain ⟨s1, s2, s3⟩ := step_rel hφ ha hd hd' h1 h1' h2 h2' k3 g3
  obtain ⟨z1, hz1, hv, -⟩ := step_data hd h2
  obtain ⟨z2, hz2, hv', -⟩ := step_data hd' h2'
  cases h1.symm.trans hz1
  cases h1'.symm.trans hz2
  exact ⟨z, z', e, e', h3, h3', h4, h4', h1, h1', h2, h2', k3, g3, s1, s2 hch, s3, hv.1, hv'.1, hv.2.1, hv'.2.1, hch⟩

/-- What a step leaves of the boundary. -/
theorem mem_rest {e : PeelEvent (ST1.representative x.2.1.1.1)} {e' : PeelEvent (ST1.representative y.2.1.1.1)} (h1 : e.after.Valid) (h2 : e'.after.Valid)
    (h3 : e'.after.frame = mapF φ e.after.frame) (h4 : e'.child.boundary = e.child.boundary.map φ) (v : ℕ) :
    φ v ∈ e'.after.disk.boundary ++ e'.child.boundary ↔ v ∈ e.after.disk.boundary ++ e.child.boundary := by
  rw [List.mem_append, List.mem_append, mem_frame h1 h2 h3, h4, List.mem_map_of_injective φ.injective]

theorem holds {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hr : isRing r = true) :
    (pc c y P m i r).holdsRoot ↔ (pc c x P m i r).holdsRoot := by
  obtain ⟨z, z', e, e', h1, h2, h3, h4, h5, h6, h7, h8, hs, -⟩ := M.data hφ hi (ring_jump hr).1
  have key : ∀ {x : PalmSample} {z e}, (pc c x P m i r).before = some z → (pc c x P m i r).events = [e] → (pc c x P m i r).Valid P (rq c) m →
      mosaicState x r.address (pc c x P m i r).first = some z → (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e →
      ∀ s runs, e.step = .face s runs → ∀ ε t u, r = .chunk r.address ε t u → ((pc c x P m i r).holdsRoot ↔
        ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ≤ (if s = .left then 0 else runs.length - 1) ∧
          (if s = .left then 0 else runs.length - 1) < ⌊(runs.length : ℝ) * mosaicTime m u⌋₊) := by
    intro x z e k1 k2 hv k3 k4 s runs hs ε t u hreq
    obtain ⟨_, _, _, _, runs1, -, g1, -, -, -, g2, g3, g4, -⟩ := ring_read hr hv
    cases k4.symm.trans g1
    cases hs.symm.trans g2
    obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv k4 hs
    rw [hreq] at o1 o2
    simp only [P1514.cuts] at o1 o2
    rw [← hreq] at o1 o2
    have hF := ((P1645.step_lengths k3 k4).2 s runs hs).2.2
    rw [← P1647.root_index hs hF (by omega), ← o1, ← o2]
    have hP : (pc c x P m i r).panel = facePanel x.2.1 z e := by
      unfold MosaicPiece.panel
      rw [show (pc c x P m i r).request = r from request_eq i r, k1, k2, hreq]; rfl
    unfold MosaicPiece.holdsRoot
    rw [show (pc c x P m i r).request = r from request_eq i r, hreq]
    dsimp only
    rw [← hreq, hP]
  cases r with
  | face a ε =>
    unfold MosaicPiece.holdsRoot
    rw [show (pc c x P m i (.face a ε)).request = _ from request_eq i _, show (pc c y P m i (.face a ε)).request = _ from request_eq i _]
  | chunk a ε t u =>
    obtain ⟨-, u1, -, s, runs, -, g1, -, -, -, g2, -⟩ := ring_read hr (M.validx i _ hi)
    cases h7.symm.trans g1
    rw [g2] at hs
    obtain ⟨runs', g3, g4⟩ := hs.child_face
    have hfst : (pc c y P m i (.chunk a ε t u)).first = (pc c x P m i (.chunk a ε t u)).first := M.first i _ hi
    rw [key h1 h3 (M.validx i _ hi) h5 h7 s runs g2 ε t u rfl, key h2 h4 (M.validy i _ hi) (by rw [hfst]; exact h6) (by rw [hfst]; exact h8) s runs' g3 ε t u rfl, g4]
  | _ => cases hr


/-- The slices of a ring step: both interfaces. -/
theorem ring_out {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hr : isRing r = true) (k : ℕ) :
    chartInterface y P c.key.requests m (i, true, k) = lift φ (chartInterface x P c.key.requests m (i, true, k)) := by
  obtain ⟨z, z', e, e', -, -, -, -, h5, h6, h7, h8, hs, -, -, hc, ho, -, -, hv, hv', -⟩ := M.data hφ hi (ring_jump hr).1
  obtain ⟨z1, e1, s, runs, j1, -, g1, g2, g3, ⟨ρ, g4, g5⟩, g6, g7⟩ := P1648.face_read hi hr (M.validx i r hi)
  obtain ⟨z2, e2, s', runs', j1', -, g1', g2', g3', ⟨ρ', g4', g5'⟩, g6', g7'⟩ := P1648.face_read hi hr (M.validy i r hi)
  have t1 : requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) = (pc c x P m i r).first := by
    simp only [requestStep]
    rw [show designatedStep x P (mosaicRequests c.key.requests) m r.address i = _ from (P1514.jump_first (ring_jump hr).1 hi (M.validx i r hi)).1]; rfl
  have t2 : requestStep y P (mosaicRequests c.key.requests) m r.address (.beforeJump i) = (pc c x P m i r).first := by
    simp only [requestStep]
    rw [show designatedStep y P (mosaicRequests c.key.requests) m r.address i = _ from (P1514.jump_first (ring_jump hr).1 hi (M.validy i r hi)).1]
    exact M.first i r hi
  have j2 := j1.1
  have j3 := j1.2
  have j2' := j1'.1
  have j3' := j1'.2
  rw [t1] at j2 j3
  rw [t2] at j2' j3'
  cases h5.symm.trans j2
  cases h7.symm.trans j3
  cases h6.symm.trans j2'
  cases h8.symm.trans j3'
  rw [g1] at hs
  obtain ⟨runs2, g8, hN⟩ := hs.child_face
  cases g1'.symm.trans g8
  have hR := M.ring i r hi hr e e' s runs runs' h7 h8 g1 g1'
  have F := (P1645.step_lengths h5 h7).2 s runs g1
  have F' := (P1645.step_lengths h6 h8).2 s runs' g1'
  have i1 := P1681.inner_face g1 F.2.2 (g2.le.trans g3)
  have i2 := P1681.inner_face g1 F.2.2 g3
  have i1' := P1681.inner_face g1' F'.2.2 (g2'.le.trans g3')
  have i2' := P1681.inner_face g1' F'.2.2 g3'
  have hsum : runs'.sum = runs.sum := by rw [← F.1, ← F'.1, ← P656.boundary_length, ← P656.boundary_length, hc, List.length_map]
  rw [hN] at g5' g6' i1' i2'
  match k with
  | 0 =>
    rw [g5, g5']
    set l := if s = .left then _ else _
    have hmem : ∀ q ∈ l, q - 1 + 1 < runs.length ∨ q = 0 := by
      intro q hq
      by_cases h9 : s = .left
      · simp only [l, h9, ite_true, List.mem_range'_1] at hq; omega
      · simp only [l, h9, ite_false, List.mem_range'_1] at hq; omega
    have hlt : ∀ q, q + 1 < runs.length → ∃ v, e.after.disk.boundary[q]? = some v ∧ e'.after.disk.boundary[q]? = some (φ v) := by
      intro q hq
      have h9 := ho s runs g1 q hq
      cases h10 : e.after.disk.boundary[q]? with
      | some v => exact ⟨v, rfl, by rw [h9, h10]; rfl⟩
      | none =>
        obtain ⟨d, hd⟩ := M.kin.left.caller _ (M.here i r hi fun t u h => by rw [h] at hr; cases hr).1
        exact absurd (boundary_new hd h5 h7 g1 q hq) (by rw [List.getElem?_eq_none_iff] at h10; omega)
    unfold lift
    rw [List.zipIdx_map, List.zipIdx_map, List.filter_map, List.filter_map, List.map_map]
    have hflt : l.zipIdx.filter ((fun q : ℕ × ℕ => decide (q.1 ∈ e'.after.disk.boundary)) ∘ Prod.map (fun r => if r = 0 then ρ' else e'.after.disk.boundary[r - 1]?.getD 0) id) =
        l.zipIdx.filter ((fun q : ℕ × ℕ => decide (q.1 ∈ e.after.disk.boundary)) ∘ Prod.map (fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) id) := by
      refine List.filter_congr fun q hq => ?_
      have hq1 := hmem q.1 (List.fst_mem_of_mem_zipIdx hq)
      simp only [Function.comp_apply, Prod.map_fst]
      by_cases h9 : q.1 = 0
      · simp only [h9, ite_true, g4, g4']
      · obtain ⟨v, h10, h11⟩ := hlt (q.1 - 1) (by omega)
        simp only [h9, ite_false, h10, h11, Option.getD_some, List.mem_of_getElem? h10, List.mem_of_getElem? h11]
    rw [hflt]
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨hq, hq2⟩ := List.mem_filter.1 hq
    have hq1 := hmem q.1 (List.fst_mem_of_mem_zipIdx hq)
    simp only [Function.comp_apply, Prod.map_fst] at hq2 ⊢
    by_cases h9 : q.1 = 0
    · simp only [h9, ite_true, g4, decide_false, Bool.false_eq_true] at hq2
    · obtain ⟨v, h10, h11⟩ := hlt (q.1 - 1) (by omega)
      simp only [Prod.map, h9, ite_false, h10, h11, Option.getD_some, id]
  | 1 =>
    rw [g6, g6', hsum, i1, i2, i1', i2', hR.1, hR.2, hc, arc_map, zip_map]
    intro r h1 h2
    have hlen : e.child.boundary.length = runs.sum := by rw [P656.boundary_length, F.1]
    rw [hlen]
    refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => ?_)
    have : ∀ o, (runs.take o).sum = 0 := fun o => by
      have := congrArg List.sum (List.take_append_drop o runs)
      rw [List.sum_append] at this; omega
    simp only [this, h0] at h2
    split_ifs at h2 <;> omega
  | k + 2 => rw [g7, g7']; rfl

/-- The slices of the central ring. -/
theorem central_out {i : ℕ} {t u} (hi : (rq c)[i]? = some (.central t u)) (h0 : [] ∈ callers c) (h1 : [0] ∈ callers c) (k : ℕ) :
    chartInterface y P c.key.requests m (i, true, k) = lift φ (chartInterface x P c.key.requests m (i, true, k)) := by
  obtain ⟨d, hd⟩ := M.kin.left.caller _ h0
  obtain ⟨d', hd'⟩ := M.kin.right.caller _ h0
  obtain ⟨p, hp, r1, r2⟩ := root_callers hd
  obtain ⟨p', hp', r1', r2'⟩ := root_callers hd'
  have b1 : p'.1.boundary = p.1.boundary.map φ := (M.kin.img hφ h0 r1 r1').rim
  have b2 : p'.2.boundary = p.2.boundary.map φ := (M.kin.img hφ h1 r2 r2').rim
  obtain ⟨-, l1, l2, -⟩ := P874.central_split x hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := P1648.central_read hi (M.validx i _ hi) hp
  obtain ⟨g1', g2', g3', g4', g5'⟩ := P1648.central_read hi (M.validy i _ hi) hp'
  obtain ⟨q1, q2⟩ := M.mid i t u hi
  have i1 := inner_mid hp (g1.le.trans g2)
  have i2 := inner_mid hp g2
  have i1' := inner_mid hp' (g1'.le.trans g2')
  have i2' := inner_mid hp' g2'
  rw [M.kin.blue] at i1' i2' g3' g4'
  match k with
  | 0 =>
    rw [g3, g3', b1, arc_map, zip_map]
    intro r _ h2
    rw [P656.boundary_length, l1]; exact h2.trans_le g2
  | 1 =>
    rw [g4, g4', i1, i2, i1', i2', q1, q2, M.kin.red, b2, arc_map, zip_map]
    intro r h2 h3
    rw [P656.boundary_length, l2]
    refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => ?_)
    have h4 : innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ≤ palmRed x := by
      rw [← (P1646.Gap5_of.1 x p hp).2 M.kin.bx]; exact P1648.inner_mono _ g2
    rw [i2] at h4
    omega
  | k + 2 => rw [g5, g5']; rfl

end Match
end CriticalFK.P1984
