import CriticalFK.P1981Chain
import CriticalFK.P1647Jump

/-! P1981. The texts of `P1647Use` and `P1647Read` for a regular sequence of charts: what one consumer at a reader reads, and that its transport
from labels which are arcs settles. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P961 P965 P1645 P872 P865 P1893
open P1647
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S T : ℕ → List (ℕ × ℕ)}

/-- The least length of a side between two cuts. -/
abbrev lw (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) (t u : MosaicTime) (s : F14.Side) (j : ℕ) : ℤ :=
  low (X j) n (stp ch Q M X n t j) (stp ch Q M X n u j) s

theorem items_fixed (E : Env ch Q M X) (rd : readsTarget ch n) {t : MosaicTime} (ct : IsCut ch.key.requests n t)
    (hA : Apart ch Q M X S n t ∨ Anch ch Q M X S n t) (I : Items) (s : F14.Side)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hT : ∀ᶠ j in atTop, One (T j))
    (k1 : KK ch Q M X n I.lo) (k2 : KK ch Q M X n I.hi) (k3 : KK ch Q M X n I.lo') (k4 : KK ch Q M X n I.hi') (k5 : KK ch Q M X n I.top) (k6 : KK ch Q M X n I.at1)
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp ch Q M X n t j) = some z → I.Of s j z (T j)) : Settled S T := by
  have C := cls E (reads_mem rd)
  have hl : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧ mosaicState (X j) n (stp ch Q M X n t j) = some z :=
    .of_forall fun j => live E rd ct j
  rcases hA with hA | A
  · refine Arcs3.fixed C (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hl, hI] with j h1 ⟨c, z, h2, h0, h3⟩ h4 d b ⟨v, d', b', h5, h6, _, _⟩
    refine h1 z h3 v (List.mem_map.2 ⟨_, h5, rfl⟩) ((mem_boundary (valid_state h2 h0 h3)).2 ?_)
    rcases ((h4 z h3).2 v b').1 h6 with ⟨-, h, -⟩ | ⟨k, h, -⟩ | ⟨-, ⟨k, h, -⟩, -⟩ | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inl h)
  · obtain ⟨τ, hτ, a⟩ := A.side s
    have hτρ : τ * -1 = 1 ∨ τ * -1 = -1 := by rcases hτ with rfl | rfl <;> simp
    have iff : ∀ (q : Prop) {R : ℕ → ℤ → ℤ → Prop}, Arcs3 (KK ch Q M X n) (τ * -1) R → Arcs3 (KK ch Q M X n) (τ * -1) fun j d b => q ∧ R j d b := by
      intro q R hR
      by_cases hq : q
      · exact hR.congr (.of_forall fun j d b => by simp [hq])
      · exact .none (.of_forall fun j d b h => hq h.1)
    have run : ∀ {lo hi}, KK ch Q M X n lo → KK ch Q M X n hi → _ := fun {lo hi} h1 h2 => ((a.ge C h1).lt C h2).comp C (.inr rfl) hτ k5
    refine Arcs3.fixed C hτρ hS hT ((((iff I.act (A.act _ _ hτρ (C.const 0))).or ((run k1 k2).or (run k3 k4))).or
      ((iff I.one (a.point C hτρ hτ k6 (C.const 0))).or (iff I.tgt (A.tgt _ _ hτρ (C.addc k5 1))))).congr ?_)
    filter_upwards [hl, hI] with j ⟨c, z, h2, h0, h3⟩ h4 d b
    obtain ⟨ht, h4⟩ := h4 z h3
    simp only [AtS.iff h3]
    constructor
    · rintro ((⟨h5, ⟨d', h6, h7⟩, h8⟩ | ⟨k, ⟨⟨⟨q, v, d', rfl, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩ | ⟨k, ⟨⟨⟨q, v, d', rfl, h6, h7, h8⟩, h9⟩, h10⟩, h11⟩) |
        ⟨h5, ⟨q, v, d', h9, h6, h7, h8⟩, h10⟩ | ⟨h5, ⟨d', h6, h7⟩, h8⟩)
      · exact ⟨_, d', 0, h7, (h4 _ _).2 (.inl ⟨h5, rfl, rfl⟩), h6, by simp [h8]⟩
      · have := (List.getElem?_eq_some_iff.1 h7).1
        exact ⟨v, d', (z.frame.sideList s).length - q, h8, (h4 _ _).2 (.inr (.inl ⟨q, h7, .inl ⟨h9, h10⟩, by omega⟩)), h6, by omega⟩
      · have := (List.getElem?_eq_some_iff.1 h7).1
        exact ⟨v, d', (z.frame.sideList s).length - q, h8, (h4 _ _).2 (.inr (.inl ⟨q, h7, .inr ⟨h9, h10⟩, by omega⟩)), h6, by omega⟩
      · exact ⟨v, d', 0, h8, (h4 _ _).2 (.inr (.inr (.inl ⟨h5, ⟨q, h7, h9⟩, rfl⟩))), h6, by simp [h10]⟩
      · exact ⟨_, d', (z.frame.sideList s).length + 1, h7, (h4 _ _).2 (.inr (.inr (.inr ⟨h5, rfl, by omega⟩))), h6, by omega⟩
    · rintro ⟨v, d', b', h5, h6, rfl, rfl⟩
      rcases (h4 v b').1 h6 with ⟨h7, rfl, rfl⟩ | ⟨k, h7, h8, h9⟩ | ⟨h7, ⟨k, h8, h9⟩, rfl⟩ | ⟨h7, rfl, h8⟩
      · exact .inl (.inl ⟨h7, ⟨d', rfl, h5⟩, rfl⟩)
      · rcases h8 with h8 | h8
        · exact .inl (.inr (.inl ⟨k, ⟨⟨⟨k, v, d', rfl, rfl, h7, h5⟩, h8.1⟩, h8.2⟩, h9⟩))
        · exact .inl (.inr (.inr ⟨k, ⟨⟨⟨k, v, d', rfl, rfl, h7, h5⟩, h8.1⟩, h8.2⟩, h9⟩))
      · exact .inr (.inl ⟨h7, ⟨k, v, d', h9, rfl, h8, h5⟩, rfl⟩)
      · exact .inr (.inr ⟨h7, ⟨d', rfl, h5⟩, h8⟩)

/-- A fresh terminal at the start reads the rim. -/
theorem rim_fixed (E : Env ch Q M X) (hn : n ∈ callers ch) (hA : Apart ch Q M X S n .start ∨ RimOK ch Q M X S n)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hI : ∀ᶠ j in atTop, ∃ c, mosaicCaller (X j) n = some c ∧ T j = c.disk.boundary.zipIdx) : Settled S T := by
  have C := cls E hn
  have hT : ∀ᶠ j in atTop, One (T j) := by
    filter_upwards [hI] with j ⟨c, h1, h4⟩
    rw [h4]
    exact fun v b b' a a' => zipIdx_unique (P656.boundary_nodup _ (mosaic_valid h1).1) a a'
  rcases hA with hA | A
  · refine Arcs3.fixed C (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hI] with j h1 ⟨c, h2, h5⟩ d b ⟨v, d', b', h6, h7, _, _⟩
    rw [h5] at h7
    exact h1 _ (P874.requestState_zero h2) v (List.mem_map.2 ⟨_, h6, rfl⟩) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h7))
  · obtain ⟨τ, hτ, a⟩ := A.rim
    have := a.comp C (.inl rfl) hτ (C.const 0)
    rw [mul_one] at this
    refine Arcs3.fixed C hτ hS hT (this.congr ?_)
    filter_upwards [hI] with j ⟨c, h2, h5⟩ d b
    rw [h5]
    constructor
    · rintro ⟨k, ⟨c', h7, q, v, e, rfl, rfl, h8, h9⟩, rfl⟩
      cases h2.symm.trans h7
      exact ⟨v, e, q, h9, List.mem_zipIdx_iff_getElem?.2 h8, rfl, by simp⟩
    · rintro ⟨v, e, q, h9, h8, rfl, rfl⟩
      exact ⟨q, ⟨c, h2, q, v, e, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h8, h9⟩, by simp⟩

/-- **A later sweep** as consumer. -/
theorem use_sweep (E : Env ch Q M X) {i : ℕ} {t u : MosaicTime} (hi : (requests ch)[i]? = some (.sweep n t u)) (s : F14.Side)
    (hA : Apart ch Q M X S n t ∨ Anch ch Q M X S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp ch Q M X n t j) = some z → mosaicState (X j) n (stp ch Q M X n u j) = some w →
      T j = (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary) : Settled S T := by
  have rd : readsTarget ch n := reads_sweep hi
  have C := cls E (reads_mem rd)
  have hm := List.mem_of_getElem? hi
  have ct : IsCut ch.key.requests n t := .sweep_first hm
  have cu : IsCut ch.key.requests n u := .sweep_last hm
  have G := sweep_states E hi
  have kl : KK ch Q M X n (lw ch Q M X n t u s) := seen_low rd ct cu s
  have kH := seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd ct s
  have kW := seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd cu s
  obtain ⟨g, hg⟩ := E.firm.tops n rd t u s ct cu
  refine items_fixed E rd ct hA
    ⟨True, lw ch Q M X n t u s, fun j => if g then sideLen (X j) n (stp ch Q M X n u j) s else sideLen (X j) n (stp ch Q M X n t j) s,
      fun j => max (lw ch Q M X n t u s j) (sideLen (X j) n (stp ch Q M X n u j) s + 1),
      fun j => if g then sideLen (X j) n (stp ch Q M X n t j) s else 0, fun j => sideLen (X j) n (stp ch Q M X n t j) s, False, fun _ => 0, False⟩
    s hS ?_ kl ?_ (C.max kl (C.addc kW 1)) ?_ kH (C.const 0) ?_
  · filter_upwards [G, hT] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6
    rw [h6 z w h3 h4]
    exact (one_side (valid_state h1 h2 h3).2.1 s).filter _
  · by_cases h0 : g <;> simp only [h0, ite_true, ite_false]
    · exact kW
    · exact kH
  · by_cases h0 : g <;> simp only [h0, ite_true, ite_false]
    · exact kH
    · exact C.const 0
  · filter_upwards [G, hT, hg] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 z' h8
    cases h3.symm.trans h8
    have h9 : ((z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) ↔ g := by
      rw [← h7]
      constructor
      · exact fun h => ⟨z, w, h3, h4, h⟩
      · rintro ⟨z', w', k1, k2, k3⟩
        cases h3.symm.trans k1; cases h4.symm.trans k2; exact k3
    have hlow : lw ch Q M X n t u s j = (low (X j) n (stp ch Q M X n t j) (stp ch Q M X n u j) s : ℤ) := rfl
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [h6 z w h3 h4, List.mem_filter, mem_sideLabels, decide_eq_true_iff]
    simp only [true_and, false_and, or_false, hlow, sideLen_eq h3, sideLen_eq h4]
    constructor
    · rintro ⟨⟨rfl, h10⟩ | ⟨k, h10, h11⟩, h12⟩
      · exact .inl ⟨h10, rfl⟩
      · refine .inr ⟨k, h11, ?_, by omega⟩
        rw [kept h1 h2 h5 h3 h4 h11, h9, not_or] at h12
        have := h12.1
        by_cases h0 : g
        · have h13 : k ≠ (w.frame.sideList s).length := fun h => h12.2 ⟨h0, h⟩
          have := (List.getElem?_eq_some_iff.1 h11).1
          simp only [h0, ite_true]
          rcases lt_or_gt_of_ne h13 with h14 | h14
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr ⟨max_le (by omega) (by omega), by omega⟩
        · have := (List.getElem?_eq_some_iff.1 h11).1
          simp only [h0, ite_false]
          exact .inl ⟨by omega, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨k, h10, h11, h12⟩)
      · exact ⟨.inl ⟨rfl, rfl⟩, active_gone h1 h5 h3 h4⟩
      · refine ⟨.inr ⟨k, by omega, h10⟩, ?_⟩
        rw [kept h1 h2 h5 h3 h4 h10, h9]
        rintro (h13 | ⟨h13, h14⟩)
        · rcases h11 with ⟨k1, -⟩ | ⟨k1, -⟩
          · omega
          · have := (le_max_left _ _).trans k1; omega
        · simp only [h13, ite_true] at h11
          rcases h11 with ⟨-, k1⟩ | ⟨k1, -⟩
          · omega
          · have := (le_max_right _ _).trans k1; omega

/-- **A terminal** which does not read its rim: the left side with the target, or the right side. -/
theorem use_terminal (E : Env ch Q M X) {t : MosaicTime} (rd : readsTarget ch n) (hc : IsCut ch.key.requests n t) (s : F14.Side) (g : Prop)
    (hA : Apart ch Q M X S n t ∨ Anch ch Q M X S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp ch Q M X n t j) = some z → One (T j) ∧ ∀ v b, (v, b) ∈ T j ↔
      (v, b) ∈ sideLabels z.frame s ∨ (g ∧ v = z.frame.target ∧ b = (z.frame.sideList s).length + 1)) : Settled S T := by
  have C := cls E (reads_mem rd)
  have hl : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧ mosaicState (X j) n (stp ch Q M X n t j) = some z :=
    .of_forall fun j => live E rd hc j
  have kH := seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd hc s
  refine items_fixed E rd hc hA ⟨True, fun _ => 0, fun j => sideLen (X j) n (stp ch Q M X n t j) s, fun _ => 0, fun _ => 0,
    fun j => sideLen (X j) n (stp ch Q M X n t j) s, False, fun _ => 0, g⟩ s hS ?_ (C.const 0) kH (C.const 0) (C.const 0) kH (C.const 0) ?_
  · filter_upwards [hl, hT] with j ⟨c, z, h1, h2, h3⟩ h4
    exact (h4 z h3).1
  · filter_upwards [hT] with j h4 z h3
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [(h4 z h3).2, mem_sideLabels]
    simp only [true_and, false_and, false_or, sideLen_eq h3, or_assoc]
    refine or_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ (or_congr ?_ ?_)
    · refine exists_congr fun k => ?_
      constructor
      · rintro ⟨h5, h6⟩
        have := (List.getElem?_eq_some_iff.1 h6).1
        exact ⟨h6, .inl ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨h6, -, h7⟩; exact ⟨by omega, h6⟩
    · refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega

/-- **A jump** as consumer: the active slot, and for a bridge the paired slot. -/
theorem use_jump (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (s : F14.Side) (g g' : Prop)
    (hA : Apart ch Q M X S n (.beforeJump i) ∨ Anch ch Q M X S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp ch Q M X n (.beforeJump i) j) = some z → ∀ v b, (v, b) ∈ T j ↔
      b = 0 ∧ ((g ∧ v = z.frame.active) ∨ (g' ∧ (z.frame.sideList s)[sideLen (X j) n (stp ch Q M X n (.afterJump i) j) s + 1]? = some v))) :
    Settled S T := by
  have rd : readsTarget ch n := ha ▸ reads_jump hi hj
  have C := cls E (reads_mem rd)
  have cb : IsCut ch.key.requests n (.beforeJump i) := .before hi ha hj
  have hl : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧ mosaicState (X j) n (stp ch Q M X n (.beforeJump i) j) = some z :=
    .of_forall fun j => live E rd cb j
  have ca : IsCut ch.key.requests n (.afterJump i) := .after hi ha hj
  have kH := seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd cb s
  refine items_fixed E rd cb hA ⟨g, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun j => sideLen (X j) n (stp ch Q M X n (.beforeJump i) j) s, g', fun j => sideLen (X j) n (stp ch Q M X n (.afterJump i) j) s + 1, False⟩
    s hS ?_ (C.const 0) (C.const 0) (C.const 0) (C.const 0) kH (C.addc (seen_len rd ca s) 1) ?_
  · filter_upwards [hl, hT] with j ⟨c, z, h1, h2, h3⟩ h4 v b b' h5 h6
    rw [((h4 z h3 _ _).1 h5).1, ((h4 z h3 _ _).1 h6).1]
  · filter_upwards [hT] with j h4 z h3
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [h4 z h3]
    constructor
    · rintro ⟨rfl, ⟨h5, h6⟩ | ⟨h5, h6⟩⟩
      · exact .inl ⟨h5, h6, rfl⟩
      · exact .inr (.inr (.inl ⟨h5, ⟨_, h6, by push_cast; rfl⟩, rfl⟩))
    · rintro (⟨h5, h6, h7⟩ | ⟨k, -, (⟨h5, h6⟩ | ⟨h5, h6⟩), -⟩ | ⟨h5, ⟨k, h6, h7⟩, h8⟩ | ⟨h5, -⟩)
      · exact ⟨h7, .inl ⟨h5, h6⟩⟩
      · exact absurd h6 (not_lt.2 h5)
      · exact absurd h6 (not_lt.2 h5)
      · refine ⟨h8, .inr ⟨h5, ?_⟩⟩
        rw [← h6]; congr 1; dsimp only at h7; omega
      · exact h5.elim

end CriticalFK.P1981
