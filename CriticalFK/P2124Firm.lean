import CriticalFK.P2124Fine
import CriticalFK.P2124Child

/-! P2124: a firm sample shows that the bridge disk of a sweep is not degenerate: the distance between the two ends of its window is large, or
largely negative, and a label is far from every new end of the window. No limit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open I01 S03 S08 S48 P656 P799 P1230 P1192
open P2123 (Far Fat heir)

section
variable {k : ℕ} {x : FiniteSample k}

/-- **The gap behind a fresh bridge disk.** -/
theorem fresh_gap {E : List ℕ} {fuel : ℕ} {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) (ho : OldBoundary E z.disk)
    (ht : z.frame.target ∈ E) {n st : ℕ}
    (h1 : ∀ i a, 0 < i → (P1192.pointed z)[i]? = some a → (a ∈ E ↔ st ≤ i ∧ i < st + n)) (h3 : st + n ≤ (P1192.pointed z).length)
    {i : ℕ} {e} (he : (peelTrace x fuel z)[i]? = some e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) {δ : ℝ} (hδ : 2 ≤ δ)
    (hS : Slack δ E e s) :
    let w := (peelTrace x fuel z).map (·.step)
    ((landOf z.frame.lengths w i j s : ℤ) : ℝ) - (max (outOf st n (P1192.pointed z).length s) (lowOf z.frame.lengths w i s) : ℕ) ≤ -δ := by
  intro w
  rw [pointed_rim hz] at h1 h3 ⊢
  have hper : (frameRim z.frame).length = z.frame.left.length + z.frame.right.length + 2 := by rw [frameRim_length]; rfl
  rw [hper] at h3 ⊢
  obtain ⟨a1, a2, a3⟩ := prefix_of_arc h1 ht
  obtain ⟨y, y1, y2, y3, y4⟩ := trace_state E z.frame.sideList _ z _ ho a3 (fun _ _ _ => rfl) i e he
  have hK := kept_min s w z.frame.lengths ⟨z.frame.left.length + 1 - max st 1, min z.frame.right.length (st + n - (z.frame.left.length + 2))⟩ i (fun s => by rw [lengths_get]; exact (a3 s).1)
  have hK0 := (kept_spec w z.frame.lengths z.frame.lengths i (fun _ => le_rfl) s).1
  have hw : (peelTrace x fuel z).map (·.step) = w := rfl
  rw [hw] at y2 y3 y4
  have hland : landOf z.frame.lengths w i j s = z.frame.lengths.get s - ((y.frame.lengths.get s : ℤ) - j) := by
    unfold landOf
    rw [show runLengths z.frame.lengths (w.take i) = some y.frame.lengths from y2]; rfl
  have hlow : lowOf z.frame.lengths w i s = z.frame.lengths.get s - (kept z.frame.lengths z.frame.lengths w i).get s := rfl
  have hlen : (e.after.frame.sideList s).length + j + 2 = (y.frame.lengths.get s) := by
    have h1 := y1.2.2.2.1
    rw [hs] at h1
    simp only [lengthStep] at h1
    split_ifs at h1 with h2
    have h1 := Option.some.inj h1
    rw [← lengths_get, ← h1]
    cases s <;> simp only [SideLengths.set, SideLengths.get] at h2 ⊢ <;> omega
  have y3 := y3 s
  have y4 := y4 s
  generalize (kept z.frame.lengths ⟨z.frame.left.length + 1 - max st 1, min z.frame.right.length (st + n - (z.frame.left.length + 2))⟩
    w i).get s = K at y3 y4 hK
  rw [hland, hlow]
  generalize (kept z.frame.lengths z.frame.lengths w i).get s = K0 at hK hK0
  have hp : z.frame.lengths.get s ≤ max (outOf st n (z.frame.left.length + z.frame.right.length + 2) s) (z.frame.lengths.get s - K0) + K := by
    rw [hK]
    cases s <;> simp only [SideLengths.get, outOf, SlotFrame.lengths] at * <;> omega
  generalize max (outOf st n (z.frame.left.length + z.frame.right.length + 2) s) (z.frame.lengths.get s - K0) = p0 at hp
  generalize z.frame.lengths.get s = Z at hp
  set A := (e.after.frame.sideList s).length with hA
  have hA2 : (2 : ℝ) ≤ A := hδ.trans hS.1
  have hA2 : 2 ≤ A := by exact_mod_cast hA2
  have hend : (K : ℝ) + δ ≤ A + 1 ∨ K = 0 := by
    by_cases h0 : K = 0
    · exact .inr h0
    left
    have hm : min (K - 1) (A - 1) < A := by omega
    have hly : min (K - 1) (A - 1) < (y.frame.sideList s).length := by rw [← lengths_get]; omega
    have h5 : (e.after.frame.sideList s)[min (K - 1) (A - 1)]? = (y.frame.sideList s)[min (K - 1) (A - 1)]? := apply_get y1.2.2.1 s hly hm
    have h6 := (y3.2 _ hly).2 (by omega)
    have h7 := hS.2 _ _ (h5.trans (List.getElem?_eq_getElem hly)) h6
    have h8 : min (K - 1) (A - 1) + 2 ≤ A := by
      have : ((min (K - 1) (A - 1) : ℕ) : ℝ) + 2 ≤ A := by linarith
      exact_mod_cast this
    have h9 : min (K - 1) (A - 1) = K - 1 := by omega
    rw [h9, Nat.cast_sub (by omega)] at h7
    push_cast at h7; linarith
  have hp' : (Z : ℝ) ≤ p0 + K := by exact_mod_cast hp
  have hl' : (A : ℝ) + j + 2 = y.frame.lengths.get s := by exact_mod_cast hlen
  push_cast
  rcases hend with h | h
  · linarith
  · rw [h] at hp'; push_cast at hp'; linarith [hS.1]
end

/-- **The window of a disk**, only lists: B is the boundary of the disk, L the list from the active slot on. -/
theorem window {rim B E L : List ℕ} {α β γ : ℤ} (hr : rim.Nodup) (hB : B.Nodup) (hE : ∀ u ∈ E, u ∈ rim)
    (c3 : ∀ u, u ∈ E ∧ u ∈ B ↔ ∃ r : ℕ, rim[r]? = some u ∧ α ≤ r ∧ (r : ℤ) < β ∧ (B.idxOf u : ℤ) = r + γ)
    (c4 : ∀ r : ℤ, α ≤ r → r < β → ∃ u, u ∈ E ∧ u ∈ B ∧ rim[r.toNat]? = some u ∧ 0 ≤ r) (hαβ : α < β)
    {lo n st : ℕ} (h1 : ∀ i a, 0 < i → L[i]? = some a → (a ∈ E ↔ st ≤ i ∧ i < st + n))
    (h2 : ∀ i a, i < n → L[st + i]? = some a → rim.idxOf a = lo + i) (h3 : st + n ≤ L.length) :
    0 ≤ α ∧ P2123.Strip B rim {a | a ∈ E.filter (· ∈ B)} α.toNat (β - α).toNat (α + γ).toNat ∧
      (lo < α → 1 < st + (α - lo) → α ≤ lo + n → P2123.Cut rim B α.toNat) ∧
      (lo ≤ β → 0 < st + (β - lo) → β < lo + n → P2123.Cut rim B β.toNat) := by
  have hget : ∀ {r : ℕ} {u}, rim[r]? = some u → rim.idxOf u = r := fun h => by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 h
    rw [← q1]; exact hr.idxOf_getElem _ _
  have hbg : ∀ {r : ℕ} {u}, B[r]? = some u → B.idxOf u = r := fun h => by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 h
    rw [← q1]; exact hB.idxOf_getElem _ _
  obtain ⟨u1, a1, a2, a3, a4⟩ := c4 α le_rfl hαβ
  obtain ⟨u2, b1, b2, b3, b4⟩ := c4 (β - 1) (by omega) (by omega)
  have sh : ∀ {r : ℤ} {u}, u ∈ E → u ∈ B → rim[r.toNat]? = some u → 0 ≤ r → (B.idxOf u : ℤ) = r + γ := fun h1 h2 h3 h4 => by
    obtain ⟨r', q1, -, -, q4⟩ := (c3 _).1 ⟨h1, h2⟩
    have := (hget q1).symm.trans (hget h3)
    omega
  have s1 := sh a1 a2 a3 a4
  have s2 := sh b1 b2 b3 b4
  have l2 := List.idxOf_lt_length_iff.2 b2
  have l3 := (List.getElem?_eq_some_iff.1 b3).1
  have hslot : ∀ r : ℕ, lo ≤ r → r < lo + n → 0 < st + (r - lo) → ∃ u, rim[r]? = some u ∧ u ∈ rim ∧ (u ∈ B → α ≤ r ∧ (r : ℤ) < β) := by
    intro r r1 r2 r3
    obtain ⟨u, hu⟩ : ∃ u, L[st + (r - lo)]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have huE : u ∈ E := (h1 _ _ r3 hu).2 ⟨by omega, by omega⟩
    have hidx := h2 (r - lo) u (by omega) hu
    have hr : rim[r]? = some u := by
      have := List.getElem?_idxOf (hE u huE)
      rwa [hidx, show lo + (r - lo) = r by omega] at this
    refine ⟨u, hr, hE u huE, fun hb => ?_⟩
    obtain ⟨r', q1, q2, q3, -⟩ := (c3 u).1 ⟨huE, hb⟩
    have := (hget q1).symm.trans (hget hr)
    omega
  refine ⟨a4, ⟨by omega, by omega, fun i a hi ha => ?_, fun i a hi ha => ?_⟩, fun p1 p2 p3 => ?_, fun p1 p2 p3 => ?_⟩
  · change a ∈ E.filter (· ∈ B) ↔ _
    have ham := List.mem_of_getElem? ha
    constructor
    · intro h
      obtain ⟨r, -, r2, r3, r4⟩ := (c3 a).1 ⟨(List.mem_filter.1 h).1, ham⟩
      rw [hbg ha] at r4; omega
    · intro h
      obtain ⟨u', v1, v2, v3, v4⟩ := c4 (i - γ) (by omega) (by omega)
      have h5 := sh v1 v2 v3 v4
      have h6 : B.idxOf u' = i := by omega
      have h7 := List.getElem?_idxOf v2
      rw [h6, ha] at h7
      obtain rfl := Option.some.inj h7
      exact List.mem_filter.2 ⟨v1, by simpa using v2⟩
  · obtain ⟨u', v1, v2, v3, v4⟩ := c4 (α + i) (by omega) (by omega)
    have h5 := sh v1 v2 v3 v4
    have h6 : B.idxOf u' = (α + γ).toNat + i := by omega
    have h7 := List.getElem?_idxOf v2
    rw [h6, ha] at h7
    obtain rfl := Option.some.inj h7
    rw [hget v3]; omega
  · obtain ⟨u, w1, w2, w3⟩ := hslot (α.toNat - 1) (by omega) (by omega) (by omega)
    refine ⟨u, u1, w2, List.mem_of_getElem? a3, by rw [hget w1]; omega, hget a3, fun hh => ?_⟩
    have := w3 (hh.2 a2); omega
  · obtain ⟨u, w1, w2, w3⟩ := hslot β.toNat (by omega) (by omega) (by omega)
    refine ⟨u2, u, List.mem_of_getElem? b3, w2, by rw [hget b3]; omega, hget w1, fun hh => ?_⟩
    have := w3 (hh.1 b2); omega

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The places of the new ends. -/
theorem places {lo n st A B p0 W : ℕ} {l α β : ℤ} (s : F14.Side) (hp0 : p0 = max (outOf st n (A + B + 2) s) W)
    (hα : α = cutLo lo st (A + B + 2) p0 l s) (hβ : β = cutHi lo st (A + B + 2) p0 l s) (hαβ : α < β)
    (hl : l ≤ (⟨A, B⟩ : SideLengths).get s) (g1 : st ≤ A + 1) (g2 : A + 1 < st + n) (h3 : st + n ≤ A + B + 2) :
    (s = .right ∨ outOf st n (A + B + 2) s < W → lo < α ∧ 1 < st + (α - lo) ∧ α ≤ lo + n) ∧
      (s = .left ∨ outOf st n (A + B + 2) s < W → lo ≤ β ∧ 0 < st + (β - lo) ∧ β < lo + n) := by
  subst hα hβ
  cases s <;> simp only [cutLo, cutHi, outOf, SideLengths.get, reduceCtorEq, false_or, true_or, true_imp_iff] at * <;>
    refine ⟨?_, ?_⟩ <;> intros <;> omega

/-- The claim for one bridge disk. -/
def FirmCut (δ : ℝ) (o : Option ℕ) (rim : List ℕ) (out W p0 : ℕ) (l α β : ℤ) (s : F14.Side) : Prop :=
  (l : ℝ) - p0 ≤ -δ ∨ δ ≤ (l : ℝ) - p0 + 2 ∧ ∃ t, o = some t ∧ t ∈ rim ∧
    (s = .right ∨ out < W → δ < |(α : ℝ) - rim.idxOf t| + 1) ∧ (s = .left ∨ out < W → δ < |(β : ℝ) - rim.idxOf t| + 1)

/-- **A firm bridge disk**, from the state at the start. -/
theorem bridge_firm {d : FanCaller (ST1.representative x.2.1.1.1)} (hC : P964.Clear x.2.1 d) {z : PeelState (ST1.representative x.2.1.1.1)} (z1 : z.Valid)
    (z2 : OldBoundary d.originalRim z.disk) (z3 : z.frame.target ∈ d.eligible) {fuel : ℕ}
    {lo n st : ℕ} (h1 : ∀ i a, 0 < i → (pointed z)[i]? = some a → (a ∈ d.eligible ↔ st ≤ i ∧ i < st + n))
    (h2 : ∀ i a, i < n → (pointed z)[st + i]? = some a → d.originalRim.idxOf a = lo + i) (h3 : st + n ≤ (pointed z).length)
    {i : ℕ} {e} (he : (peelTrace x.2.1 fuel z)[i]? = some e) (hmem : e ∈ callerTrace x.2.1 d) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j)
    {δ : ℝ} (hδ : 2 ≤ δ) {o : Option ℕ} (f1 : d.eligible.filter (· ∈ e.child.boundary) = [] → Slack δ d.eligible e s)
    (f2 : d.eligible.filter (· ∈ e.child.boundary) ≠ [] → (∃ t, o = some t ∧ Far δ (heir d e.child) t) ∧ Fat δ (heir d e.child))
    {W p0 : ℕ} {l α β : ℤ} (hW : W = lowOf z.frame.lengths ((peelTrace x.2.1 fuel z).map (·.step)) i s)
    (hp0 : p0 = max (outOf st n (pointed z).length s) W) (hl : l = landOf z.frame.lengths ((peelTrace x.2.1 fuel z).map (·.step)) i j s)
    (hα : α = cutLo lo st (pointed z).length p0 l s) (hβ : β = cutHi lo st (pointed z).length p0 l s) :
    FirmCut δ o d.originalRim (outOf st n (pointed z).length s) W p0 l α β s := by
  have hrim : ∀ u ∈ d.eligible, u ∈ d.originalRim := fun u hu => ((hC.el u).1 hu).1
  have hoE : OldBoundary d.eligible z.disk := fun a ha => z2 a (hrim _ ha)
  obtain ⟨c1, c2, c3, c4⟩ := child_cut z1 hoE z3 (rim := d.originalRim) hC.nodup hrim h1 h2 h3 he hs
  have hgap := fun h => fresh_gap z1 hoE z3 h1 h3 he hs hδ h
  simp only at c2 c3 c4 hgap
  rw [← hW, ← hp0, ← hl] at c3 c4 hgap
  rw [← hl] at c2
  rw [← hα, ← hβ] at c3 c4
  by_cases hempty : d.eligible.filter (· ∈ e.child.boundary) = []
  · exact .inl (hgap (f1 hempty))
  right
  obtain ⟨⟨t, t1, t2⟩, hfat⟩ := f2 hempty
  have hcd : β - α = l - p0 := by rw [hα, hβ]; exact cut_diff lo st (pointed z).length p0 l s
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hempty
  obtain ⟨r₀, -, k1, k2, -⟩ := (c3 u₀).1 ⟨(List.mem_filter.1 hu₀).1, by simpa using (List.mem_filter.1 hu₀).2⟩
  have hαβ : α < β := by omega
  have hhC : P964.Clear x.2.1 (heir d e.child) := by
    have := P964.clear_detached hC hmem
    rwa [detached_bridge hs, ite_eq_right hempty] at this
  have hnd : e.child.boundary.Nodup := P656.boundary_nodup _ hhC.inj
  obtain ⟨a4, hstrip, cutα, cutβ⟩ := window hC.nodup hnd hrim c3 c4 hαβ h1 h2 h3
  have hcount := P2123.wide_count (d := heir d e.child) (by linarith) hhC hstrip hfat rfl hδ
  have hper : (pointed z).length = z.frame.left.length + z.frame.right.length + 2 := by
    rw [pointed_rim z1, frameRim_length]; rfl
  rw [pointed_rim z1] at h1
  obtain ⟨g1, g2, -⟩ := prefix_of_arc h1 z3
  have cast : ∀ r : ℤ, 0 ≤ r → ((r.toNat : ℕ) : ℝ) = r := fun r hr => by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hr)
  have hcast : (((β - α).toNat : ℕ) : ℝ) = (l : ℝ) - p0 := by
    rw [cast _ (by omega), hcd]; push_cast; rfl
  rw [hper] at hp0 hα hβ h3 ⊢
  have num := places s hp0 hα hβ hαβ c2 g1 g2 h3
  refine ⟨by rw [← hcast]; exact hcount, t, t1, t2.1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n1, n2, n3⟩ := num.1 h
    have := P2123.far_cut t2 rfl (cutα n1 n2 n3)
    rwa [cast _ a4] at this
  · obtain ⟨n1, n2, n3⟩ := num.2 h
    have := P2123.far_cut t2 rfl (cutβ n1 n2 n3)
    rwa [cast _ (by omega)] at this

/-- **A firm bridge disk of a sweep piece.** α, β: ends of the window on the old rim. -/
theorem sample_firm {t : ℕ} {q : MosaicPiece x} (hq : (finiteMosaicPieces x P c.key.requests m)[t]? = some q) {a u v}
    (hr : requestAt c t = some (.sweep a u v)) {d} (hd : mosaicCaller x q.request.address = some d) {z} (hz : q.before = some z)
    {lo n st : ℕ} (h1 : ∀ i a, 0 < i → (pointed z)[i]? = some a → (a ∈ d.eligible ↔ st ≤ i ∧ i < st + n))
    (h2 : ∀ i a, i < n → (pointed z)[st + i]? = some a → d.originalRim.idxOf a = lo + i) (h3 : st + n ≤ (pointed z).length)
    {i : ℕ} {e} (he : q.events[i]? = some e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j)
    {δ η : ℝ} (hδ : 2 ≤ δ) (hη : η ≤ j) {o : Option ℕ} (hF : FirmAt δ η d o (mosaicTrace x a)) :
    let b := z.frame.lengths
    let w := q.events.map (·.step)
    let p0 := max (outOf st n (pointed z).length s) (lowOf b w i s)
    let l := landOf b w i j s
    FirmCut δ o d.originalRim (outOf st n (pointed z).length s) (lowOf b w i s) p0 l (cutLo lo st (pointed z).length p0 l s)
      (cutHi lo st (pointed z).length p0 l s) s := by
  intro b w p0 l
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
  have hw : w = ((peelTrace x.2.1 fuel z).map (·.step)).take (q.last - q.first) := by
    change q.events.map _ = _
    rw [r3, z4, List.map_take]
  rw [z4] at he'
  obtain ⟨f1, f2⟩ := hF _ e hev s j hs hη
  have hmem : e ∈ callerTrace x.2.1 d := by rw [← P874.requestTrace_eq hd]; exact List.mem_of_getElem? hev
  exact bridge_firm (P964.clear_mosaic a hd) z1 z2 z3 h1 h2 h3 he' hmem hs hδ f1 f2 (by rw [hw, lowOf_take hi.le]) rfl
    (by change landOf b w i j s = _; rw [hw, landOf_take hi.le]) rfl rfl

end CriticalFK.P2124
