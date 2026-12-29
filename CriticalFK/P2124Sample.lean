import CriticalFK.P2124Defs
import CriticalFK.P1159

/-! P2124: the disk of a bridge step of a sweep at one sample: its freshness and its labels, from the state at the start of the sweep. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open I01 S03 S08 S48 P656 P799 P1230 P1192

theorem kept_take : ∀ (w : List F14.Step) (b n : SideLengths) (i k : ℕ), i ≤ k → kept b n (w.take k) i = kept b n w i
  | w, b, n, 0, k, _ => by
    have e : ∀ w, kept b n w 0 = n := fun w => by cases w <;> rfl
    rw [e, e]
  | [], b, n, i + 1, k, _ => by simp
  | a :: w, b, n, i + 1, 0, h => by omega
  | a :: w, b, n, i + 1, k + 1, h => by
    simp only [List.take_succ_cons, kept]
    cases lengthStep b a with
    | none => rfl
    | some c => exact kept_take w c _ i k (by omega)

theorem lowOf_take {w : List F14.Step} {b : SideLengths} {i k : ℕ} (h : i ≤ k) (s : F14.Side) : lowOf b (w.take k) i s = lowOf b w i s := by
  unfold lowOf; rw [kept_take w b b i k h]

theorem landOf_take {w : List F14.Step} {b : SideLengths} {i k : ℕ} (h : i ≤ k) (j : ℕ) (s : F14.Side) :
    landOf b (w.take k) i j s = landOf b w i j s := by
  unfold landOf; rw [List.take_take, min_eq_left h]

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The parts of a sweep piece. -/
theorem sweep_parts {t : ℕ} {q : MosaicPiece x} (hq : (finiteMosaicPieces x P c.key.requests m)[t]? = some q) {a u v}
    (hr : requestAt c t = some (.sweep a u v)) : q.request = .sweep a u v ∧ q.before = mosaicState x a q.first ∧
      q.events = ((mosaicTrace x a).drop q.first).take (q.last - q.first) := by
  have h1 := P1159.piece_at (x := x) (P := P) (m := m) hr
  obtain rfl := Option.some.inj (hq.symm.trans h1)
  exact ⟨rfl, rfl, rfl⟩

/-- Number of the slot of the old rim which carries the label k. -/
def rimSlot {k : ℕ} (y : FiniteSample k) (d : FanCaller (ST1.representative y.1.1)) (i : ℕ) : ℕ :=
  ((cyclicSlot d.originalRim.length (targetSeed y.2 d.poolKey i)).map Fin.val).getD 0

theorem rimSlot_spec {k : ℕ} {y : FiniteSample k} {d : FanCaller (ST1.representative y.1.1)} (hd : d.originalRim.Nodup) (h0 : 0 < d.originalRim.length)
    (i : ℕ) : rimSlot y d i < d.originalRim.length ∧ (∃ u, d.targetAt y i = some u ∧ d.originalRim[rimSlot y d i]? = some u) ∧
      rimPlace d (d.targetAt y i) = (rimSlot y d i : ℝ) / d.originalRim.length := by
  obtain ⟨q, hq⟩ : ∃ q, cyclicSlot d.originalRim.length (targetSeed y.2 d.poolKey i) = some q := by
    unfold cyclicSlot; rw [dite_eq_left h0]; exact ⟨_, rfl⟩
  have h1 : rimSlot y d i = q.val := by simp [rimSlot, hq]
  have h2 : d.targetAt y i = some d.originalRim[q.val] := by simp [FanCaller.targetAt, hq]
  refine ⟨h1 ▸ q.2, ⟨_, h2, by rw [h1]; exact List.getElem?_eq_getElem q.2⟩, ?_⟩
  rw [h2, h1]
  simp only [rimPlace, Option.map_some, Option.getD_some]
  rw [hd.idxOf_getElem]

/-- **The disk of a bridge step.** α, β: ends of the window on the old rim; γ: shift to the places on the disk. -/
theorem sample_cut (hv : P1291.Visits x.2.1.2) {t : ℕ} {q : MosaicPiece x} (hq : (finiteMosaicPieces x P c.key.requests m)[t]? = some q) {a u v}
    (hr : requestAt c t = some (.sweep a u v)) {d} (hd : mosaicCaller x q.request.address = some d) {z} (hz : q.before = some z)
    {lo n st : ℕ} (h1 : ∀ i a, 0 < i → (pointed z)[i]? = some a → (a ∈ d.eligible ↔ st ≤ i ∧ i < st + n))
    (h2 : ∀ i a, i < n → (pointed z)[st + i]? = some a → d.originalRim.idxOf a = lo + i) (h3 : st + n ≤ (pointed z).length)
    {i : ℕ} {e} (he : q.events[i]? = some e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) :
    let b := z.frame.lengths
    let w := q.events.map (·.step)
    let p0 := max (outOf st n (pointed z).length s) (lowOf b w i s)
    let l := landOf b w i j s
    let α := cutLo lo st (pointed z).length p0 l s
    let β := cutHi lo st (pointed z).length p0 l s
    let γ := cutShift lo st (pointed z).length j l s
    let D := detachedCaller x.2.1 d e
    e.child.filling.1 = j ∧ D.positive = false ∧ (D.fresh = true ↔ β ≤ α) ∧
      (α < β → 0 ≤ α ∧ β ≤ d.originalRim.length ∧ 0 ≤ α + γ ∧ β + γ ≤ j ∧
        (∀ k, (callerMode x.2.1 D).2.2.1 k = .inr (putAt α β γ j (rimSlot x.2.1 d k))) ∧ ∀ i < d.originalRim.length, ∃ k, rimSlot x.2.1 d k = i) := by
  intro b w p0 l α β γ D
  obtain ⟨r1, r2, r3⟩ := sweep_parts hq hr
  rw [r1] at hd
  change mosaicCaller x a = some d at hd
  rw [r2] at hz
  rw [r3, List.getElem?_take] at he
  have hi : i < q.last - q.first := by by_contra h; rw [ite_eq_right h] at he; cases he
  have he' := he
  rw [ite_eq_left hi] at he'
  have hev : (mosaicTrace x a)[q.first + i]? = some e := by rw [← List.getElem?_drop]; exact he'
  obtain ⟨e0, he0⟩ : ∃ e0, (mosaicTrace x a)[q.first]? = some e0 :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hev).1; omega)⟩
  obtain ⟨z1, z2, z3, fuel, z4⟩ := start_state hd hz he0
  have hC := P964.clear_mosaic a hd
  have hw : w = ((peelTrace x.2.1 fuel z).map (·.step)).take (q.last - q.first) := by
    change q.events.map _ = _
    rw [r3, z4, List.map_take]
  have hrim : ∀ u ∈ d.eligible, u ∈ d.originalRim := fun u hu => ((hC.el u).1 hu).1
  rw [z4] at he'
  obtain ⟨c1, c2, c3, c4⟩ := child_cut z1 (fun a ha => z2 a (hrim _ ha)) z3 (rim := d.originalRim) hC.nodup hrim h1 h2 h3 he' hs
  have hl : landOf z.frame.lengths ((peelTrace x.2.1 fuel z).map (·.step)) i j s = l := by
    change _ = landOf b w i j s; rw [hw, landOf_take hi.le]
  have hlow : lowOf z.frame.lengths ((peelTrace x.2.1 fuel z).map (·.step)) i s = lowOf b w i s := by rw [hw, lowOf_take hi.le]
  rw [hl, hlow] at c3 c4
  change ∀ u, u ∈ d.eligible ∧ u ∈ e.child.boundary ↔ ∃ r : ℕ, d.originalRim[r]? = some u ∧ α ≤ r ∧ (r : ℤ) < β ∧ (e.child.boundary.idxOf u : ℤ) = r + γ at c3
  change ∀ r : ℤ, α ≤ r → r < β → ∃ u, u ∈ d.eligible ∧ u ∈ e.child.boundary ∧ d.originalRim[r.toNat]? = some u ∧ 0 ≤ r at c4
  have hmem : e ∈ callerTrace x.2.1 d := by rw [← P874.requestTrace_eq hd]; exact List.mem_of_getElem? hev
  have hCD : P964.Clear x.2.1 D := P964.clear_detached hC hmem
  have hD : D = if d.eligible.filter (· ∈ e.child.boundary) = [] then freshCaller x.2.1 e.child false else
      ⟨e.child, d.poolKey, d.originalRim, d.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
    change detachedCaller _ _ _ = _
    unfold detachedCaller
    rw [hs]
  have hempty : d.eligible.filter (· ∈ e.child.boundary) = [] ↔ β ≤ α := by
    constructor
    · intro h
      by_contra hlt
      obtain ⟨u, u1, u2, -⟩ := c4 α le_rfl (not_le.1 hlt)
      have : u ∈ d.eligible.filter (· ∈ e.child.boundary) := List.mem_filter.2 ⟨u1, by simpa using u2⟩
      rw [h] at this; exact List.not_mem_nil this
    · intro h
      refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
      obtain ⟨u1, u2⟩ := List.mem_filter.1 hu
      obtain ⟨r, -, r2, r3, -⟩ := (c3 u).1 ⟨u1, by simpa using u2⟩
      omega
  refine ⟨c1, ?_, ?_, fun hlt => ?_⟩
  · rw [hD]; split_ifs <;> rfl
  · rw [← hempty, hD]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  have hne : ¬ d.eligible.filter (· ∈ e.child.boundary) = [] := fun h => absurd (hempty.1 h) (not_le.2 hlt)
  rw [ite_eq_right hne] at hD
  obtain ⟨u, u1, u2, u3, u4⟩ := c4 α le_rfl hlt
  obtain ⟨u', v1, v2, v3, v4⟩ := c4 (β - 1) (by omega) (by omega)
  have hlen : e.child.boundary.length = j := by rw [boundary_length, c1]
  have hinj : d.originalRim.Nodup := hC.nodup
  have same : ∀ {r r' : ℕ} {u}, d.originalRim[r]? = some u → d.originalRim[r']? = some u → r = r' := fun h h' => by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 h'
    exact hinj.getElem_inj_iff.1 (q1.trans q2.symm)
  have h0 : 0 < d.originalRim.length := by have := (List.getElem?_eq_some_iff.1 u3).1; omega
  refine ⟨u4, ?_, ?_, ?_, fun k => ?_, fun i hi => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 v3).1; omega
  · obtain ⟨r, r1, -, -, r4⟩ := (c3 u).1 ⟨u1, u2⟩
    have := same r1 u3
    omega
  · obtain ⟨r, r1, -, -, r4⟩ := (c3 u').1 ⟨v1, v2⟩
    have := same r1 v3
    have := List.idxOf_lt_length_iff.2 v2
    omega
  · obtain ⟨q1, ⟨u, q2, q3⟩, -⟩ := rimSlot_spec (y := x.2.1) hinj h0 k
    have ht : D.targetAt x.2.1 k = some u := by rw [hD]; exact q2
    have hf : D.fresh = false := by rw [hD]
    have hj : D.disk = e.child := by rw [hD]
    simp only [callerMode, hf, Bool.false_eq_true, ite_false, callerNode]
    rw [show D.targetAt x.2.1 k = some u from ht]
    simp only [hj, c1]
    congr 1
    unfold putAt
    by_cases hb : u ∈ e.child.boundary
    · have huD : u ∈ D.eligible := (hCD.el u).2 ⟨by rw [hD]; exact List.mem_of_getElem? q3, by rw [hj]; exact hb⟩
      rw [hD] at huD
      obtain ⟨r, r1, r2, r3, r4⟩ := (c3 u).1 ⟨(List.mem_filter.1 huD).1, hb⟩
      obtain rfl := same r1 q3
      rw [ite_eq_left ⟨r2, r3⟩, ← r4]; simp
    · rw [ite_eq_right fun h => hb ?_, List.idxOf_eq_length_iff.2 hb, hlen, div_self]
      · have := List.idxOf_lt_length_iff.2 u2
        exact_mod_cast (by omega : j ≠ 0)
      · obtain ⟨w', w1, w2, w3, -⟩ := c4 _ h.1 h.2
        rw [Int.toNat_natCast, q3] at w3
        rwa [Option.some.inj w3]
  · obtain ⟨k, hk⟩ := hv 2 d.poolKey d.originalRim.length ⟨i, hi⟩
    exact ⟨k, by simp [rimSlot, targetSeed, hk]⟩

end CriticalFK.P2124
