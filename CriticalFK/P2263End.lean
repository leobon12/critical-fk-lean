import CriticalFK.P2263Chain
import CriticalFK.P2263Broad

/-! P2263, part 5: what a passage (`sweep_long`) or a terminal (`terminal_long`) consumes of the labels of a list which it sees in arcs: arcs again, each empty or long. As in `P2254`, with the rims of
`P2263Chain`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2181 hiding Clear
open P2254 (Clear Wn lw Ext lows_clear)
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

theorem long_none (hT : ∀ᶠ j in atTop, ∀ v b, 0 < b → (v, b) ∈ T j → v ∉ Lb (S j)) : AllLong p.scale S T := by
  refine ⟨1, .inl rfl, .none ?_⟩
  filter_upwards [hT] with j h b d
  rintro ⟨h0, d', b', ⟨v, h1, h2⟩, rfl, rfl⟩
  exact h v b' (by exact_mod_cast h0) h2 (List.mem_map.2 ⟨_, h1, rfl⟩)

theorem has_iff {S : List (ℕ × ℕ)} {v : ℕ} {d : ℕ} : Has S v d ↔ (v, d) ∈ S := by
  constructor
  · rintro ⟨e, h, h1⟩; obtain rfl : e = d := by omega
    exact h1
  · exact fun h => ⟨d, rfl, h⟩

variable (E : Sure p ω h m)
include E

/-- **A consumer which reads the places `k ≥ u` of a side**, with the numbers `length + 1 - k`. -/
theorem side_long {t : MosaicTime} (hl : Live p ω h m n t) (hA : Apart p ω h m S n t ∨ Mine p ω h m S n t) (s : F14.Side) (ht : IsCut h n t) (u : ℕ → ℤ)
    (h1 : ∀ lo hi, QS p ω h m n s lo hi → Clear p.scale fun j => hi j - u j) (h2 : Clear p.scale fun j => lw p ω h m n s t t j + 1 - u j)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ v b : ℕ, 0 < b → ((v, b) ∈ T j ↔
      u j ≤ (z.frame.sideList s).length + 1 - b ∧ (((z.frame.sideList s).length + 1 - b = (0 : ℤ) ∧ v = z.frame.target) ∨
        ∃ k : ℕ, k + b = (z.frame.sideList s).length ∧ (z.frame.sideList s)[k]? = some v))) : AllLong p.scale S T := by
  rcases hA with hA | A
  · refine long_none ?_
    filter_upwards [hA, hl, hT] with j k1 ⟨c, z, k2, k3, k4⟩ k5 v b hb hv hm
    refine k1 z k4 v hm ((mem_boundary (valid_state k2 k3 k4)).2 ?_)
    rcases ((k5 z k4 v b hb).1 hv).2 with ⟨-, h⟩ | ⟨k, -, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨s, k, h⟩)
  · obtain ⟨τ, hτ, a⟩ := A.runs s
    refine ⟨-τ, by omega, (a.bwd (u := fun j => lw p ω h m n s t t j + 1) (v := fun _ => 1) (w := fun j => lw p ω h m n s t t j + 2 - u j) fun lo hi q => ?_).congr ?_⟩
    · exact ((q.len.min E.gen.scale (q.above _ _ (.one ht))).min E.gen.scale ((h1 _ _ q).min E.gen.scale h2)).congr (.of_forall fun j => by dsimp only; omega)
    · filter_upwards [hl, hT] with j ⟨c, z, k2, k3, k4⟩ k5 b d
      rw [AtS.iff k4, lw_len, sideLen_eq k4]
      constructor
      · rintro ⟨⟨k6, k7⟩, k8⟩
        obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
        refine ⟨by omega, ?_⟩
        rcases k6 with ⟨k6, e, k9, k10⟩ | ⟨q, v, e, k6, k9, k10, k11⟩
        · exact ⟨e, b, ⟨_, k10, (k5 z k4 _ b (by omega)).2 ⟨by omega, .inl ⟨k6, rfl⟩⟩⟩, k9, rfl⟩
        · exact ⟨e, b, ⟨v, k11, (k5 z k4 _ b (by omega)).2 ⟨by omega, .inr ⟨q, by omega, k10⟩⟩⟩, k9, rfl⟩
      · rintro ⟨k6, d, b, ⟨v, k7, k8⟩, rfl, rfl⟩
        obtain ⟨k9, k10⟩ := (k5 z k4 v b (by omega)).1 k8
        refine ⟨⟨?_, by omega⟩, by omega⟩
        rcases k10 with ⟨k10, rfl⟩ | ⟨k, k10, k11⟩
        · exact .inl ⟨k10, d, rfl, k7⟩
        · exact .inr ⟨k, v, d, by omega, rfl, k11, k7⟩

/-- **A fresh terminal at the start** reads the rim. -/
theorem rim_long (hA : Apart p ω h m S n .start ∨ Rimmed p ω h m S n)
    (hI : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n 0 = some z ∧ T j = z.disk.boundary.zipIdx) : AllLong p.scale S T := by
  rcases hA with hA | A
  · refine long_none ?_
    filter_upwards [hA, hI] with j k1 ⟨c, z, k2, k3, k4, k5⟩ v b hb hv hm
    rw [k5] at hv
    exact k1 z k4 v hm (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hv))
  · obtain ⟨τ, hτ, R₀, a, hR⟩ := A.runs
    have bd := a.bound (B := fun j k => 0 ≤ k ∧ k ≤ rimLen (p.finite j ω) n) fun lo hi q => by
      filter_upwards [q.lo0, q.hiN] with j h1 h2 k h3 h4; exact ⟨h1.trans h3, by omega⟩
    refine ⟨τ, hτ, (a.fwd (u := fun _ => 0) (v := fun _ => 1) (w := fun j => rimLen (p.finite j ω) n) fun lo hi q => ?_).congr ?_⟩
    · obtain ⟨l, hl, hlim⟩ := rim_limit E.marks.ready A.rim.here
      exact ((q.len.min E.gen.scale (q.top.subc E.gen.scale (a := 1) (by omega))).min E.gen.scale (q.bot.min E.gen.scale (Clear.addc E.gen.scale hl hlim (-1)))).congr (.of_forall fun j => by dsimp only; omega)
    · filter_upwards [hI, hR, bd] with j ⟨c, z, k2, k3, k4, k5⟩ hR hB b d
      obtain ⟨z', R, k6⟩ := rim_of k2 k3
      cases k4.symm.trans R.state
      have k7 := hR c k2 b d
      rw [k5, k6, zero_add]
      constructor
      · rintro ⟨⟨k8, k9⟩, k10⟩
        obtain ⟨q, v, e, rfl, rfl, k11, k12⟩ := k7.2 ⟨⟨by omega, k10⟩, .inl k8⟩
        exact ⟨by omega, e, q, ⟨v, k12, List.mem_zipIdx_iff_getElem?.2 k11⟩, rfl, rfl⟩
      · rintro ⟨k8, d, b, ⟨v, k9, k10⟩, rfl, rfl⟩
        have k11 := List.mem_zipIdx_iff_getElem?.1 k10
        obtain ⟨⟨k12, k13⟩, k14 | k14⟩ := k7.1 ⟨b, v, d, rfl, rfl, k11, k9⟩
        · exact ⟨⟨k14, by omega⟩, k13⟩
        · have := hB _ _ k14; omega

/-- **A later passage.** -/
theorem sweep_long {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k : ℕ} (hk : k < 2)
    (hA : Apart p ω h m S n t ∨ Mine p ω h m S n t) : AllLong p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
      ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
    interval_cases k
    · exact ⟨.left, fun z L => rfl⟩
    · exact ⟨.right, fun z L => rfl⟩
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.gen.env hi
  have ct : IsCut h n t := .sweep_first hm
  have W : Wn p ω h m n t u := ⟨ct, .sweep_last hm, G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩
  have hn : Here p ω n := G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩
  obtain ⟨g, hg⟩ := E.gen.env.tops n t u s ct W.lst
  have hc : (0 : ℤ) ≤ if g then 1 else 0 := by split_ifs <;> omega
  refine side_long E (G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, z, h1, h2, h3⟩) hA s ct (fun j => lw p ω h m n s t u j + 1 + if g then 1 else 0) (fun lo hi q => ?_) ?_ ?_
  · exact ((q.below _ _ W).subc E.gen.scale hc).congr (.of_forall fun j => by ring)
  · exact ((lows_clear (s := s) E.gen hn (.one ct) W).subc E.gen.scale hc).congr (.of_forall fun j => by ring)
  · filter_upwards [G, hg] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h7 z' h8 v b hb
    cases h3.symm.trans h8
    have h9 : ((z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) ↔ g := by
      rw [← h7]
      constructor
      · exact fun h => ⟨z, w, h3, h4, h⟩
      · rintro ⟨z', w', k1, k2, k3⟩
        cases h3.symm.trans k1; cases h4.symm.trans k2; exact k3
    have hlow : lw p ω h m n s t u j = (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) := rfl
    have hle : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s ≤ (w.frame.sideList s).length := by
      rw [← sideLen_eq h4]; exact low_le h5.le le_rfl s
    have hge : g → (w.frame.sideList s).length ≤ low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s := fun hg' => by
      obtain ⟨r, hr⟩ : ∃ r, stp p ω h m n u j = r + 1 := ⟨stp p ω h m n u j - 1, by omega⟩
      have k1 := top_low h1 h2 (k := r) (by omega) h3 (hr ▸ h4) (h9.2 hg')
      rw [hr, low_succ (by omega), sideLen_eq (hr ▸ h4)]
      exact le_min k1.le le_rfl
    rw [e _ _ z w h3 h4, hs, List.mem_filter, mem_sideLabels, decide_eq_true_iff, hlow]
    have keep : ∀ q : ℕ, (z.frame.sideList s)[q]? = some v → (v ∉ w.disk.boundary ↔ (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) + 1 + (if g then 1 else 0) ≤ q + 1) := fun q hq => by
      rw [kept h1 h2 h5 h3 h4 hq, h9]
      by_cases h0 : g
      · have := hge h0
        simp only [h0, true_and, ite_true]; omega
      · simp only [h0, false_and, or_false, ite_false]; omega
    constructor
    · rintro ⟨⟨rfl, -⟩ | ⟨q, h10, h11⟩, h12⟩
      · omega
      · have := (keep q h11).1 h12
        exact ⟨by omega, .inr ⟨q, h10, h11⟩⟩
    · rintro ⟨h10, ⟨h11, -⟩ | ⟨q, h11, h12⟩⟩
      · split_ifs at h10 <;> omega
      · exact ⟨.inr ⟨q, h11, h12⟩, (keep q h12).2 (by omega)⟩

/-- **A later terminal.** -/
theorem terminal_long {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) {k : ℕ} (hk : k < 2) (hl : Live p ω h m n t)
    (hA : Apart p ω h m S n t ∨ (Mine p ω h m S n t ∧ ((∀ᶠ j in atTop, 0 < stp p ω h m n t j) ∨ Rimmed p ω h m S n))) :
    AllLong p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have hc : IsCut h n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  obtain ⟨g, hg⟩ := fresh_fixed E.gen.env (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  have hv := E.gen.env.set.legal.at hi
  by_cases h0 : t = .start ∧ g
  · obtain ⟨rfl, h0⟩ := h0
    have e1 : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
        mosaicState (p.finite j ω) n 0 = some z ∧ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ([z.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      refine ⟨c, z, h1, h2, h3, ?_⟩
      rw [e _ _ z h3, ite_eq_left ⟨rfl, h4.2 h0⟩]
    rcases k with - | k
    · refine rim_long E (hA.imp id fun h => h.2.resolve_left fun h1 => ?_) (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ => ⟨c, z, h1, h2, h3, h4⟩)
      obtain ⟨j, hj⟩ := h1.exists; exact Nat.lt_irrefl _ hj
    · refine long_none (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ v b _ hb => ?_)
      rw [h4] at hb; simp at hb
  · have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) =
        ([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD [] := by
      filter_upwards [hv, hg] with j h1 h2 z h3
      rw [e _ _ z h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      refine h0 ⟨?_, h2.1 h5⟩
      by_contra h6
      have h7 : 0 < stp p ω h m n t j := h1.2.2.2.2 h6
      exact h7.ne' h4
    have hA' := hA.imp id And.left
    have hn := live_here hl
    rcases k with - | - | k
    · refine side_long E hl hA' .left hc (fun _ => 0) (fun lo hi q => q.top.congr (.of_forall fun j => by omega)) ((lw_top E.gen hn .left (.one hc) 1).congr (.of_forall fun j => by omega)) ?_
      filter_upwards [e1] with j h1 z hz v b hb
      have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx =
          sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
        rw [List.zipIdx_append]
        simp [sideLabels, SlotFrame.sideList]
      rw [h1 z hz]
      change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
      rw [this, List.mem_append, List.mem_singleton, mem_sideLabels, Prod.mk.injEq]
      change _ ∨ (v = _ ∧ b = (z.frame.sideList .left).length + 1) ↔ _
      constructor
      · rintro ((⟨rfl, -⟩ | ⟨q, h2, h3⟩) | ⟨h2, h3⟩)
        · omega
        · exact ⟨by omega, .inr ⟨q, h2, h3⟩⟩
        · exact ⟨by omega, .inl ⟨by omega, h2⟩⟩
      · rintro ⟨-, ⟨h2, h3⟩ | h2⟩
        · exact .inr ⟨h3, by omega⟩
        · exact .inl (.inr h2)
    · refine side_long E hl hA' .right hc (fun _ => 1) (fun lo hi q => q.top.subc E.gen.scale (a := 1) (by omega)) ((lw_top E.gen hn .right (.one hc) 0).congr (.of_forall fun j => by omega)) ?_
      filter_upwards [e1] with j h1 z hz v b hb
      rw [h1 z hz]
      change (v, b) ∈ sideLabels z.frame .right ↔ _
      rw [mem_sideLabels]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨q, h2, h3⟩)
        · omega
        · exact ⟨by omega, .inr ⟨q, h2, h3⟩⟩
      · rintro ⟨h2, ⟨h3, -⟩ | h3⟩
        · omega
        · exact .inr h3
    · omega

end CriticalFK.P2263
#print axioms CriticalFK.P2263.terminal_long
