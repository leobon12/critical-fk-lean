import CriticalFK.P1648Main

/-! P2181, part 1: **the common slots of a slice of a ring and of any consumer form finitely many runs**. This is what the proofs of `P965.Gap6` and `P965.Gap7` (P1647, P1648) show before they pass to
the signature of the transport; the proofs are those, with the runs themselves as conclusion. All ends and constants of the runs are tame: constant, or of the order of the scale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2181
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

/-- The places d of S and b of T carry the same label. -/
def Meet (S T : List (ℕ × ℕ)) (d b : ℤ) : Prop := ∃ (v d' b' : ℕ), (v, d') ∈ S ∧ (v, b') ∈ T ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- Finitely many runs: on each of them b = c + σ d; ends and constants are tame, also their differences. -/
def Runs (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  ∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame P y) ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) ∧
    (∀ᶠ j in atTop, One (T j)) ∧ Arcs3 K σ fun j => Meet (S j) (T j)

theorem Runs.mk {K : (ℕ → ℤ) → Prop} (C : Cls K) {P : ℕ → ℝ} (ht : ∀ y, K y → Tame P y) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {S T : ℕ → List (ℕ × ℕ)}
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hT : ∀ᶠ j in atTop, One (T j))
    (h : Arcs3 K σ fun j d b => ∃ (v d' b' : ℕ), (v, d') ∈ S j ∧ (v, b') ∈ T j ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) : Runs P S T :=
  ⟨K, C, ht, σ, hσ, hS, hT, h⟩

theorem const_cls : Cls fun y => Fixed y :=
  ⟨fun c => ⟨c, .of_forall fun _ => rfl⟩, fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a - b, by filter_upwards [ha, hb] with j h1 h2; simp only [h1, h2]⟩,
    fun ⟨a, ha⟩ h => ⟨a, by filter_upwards [ha, h] with j h1 h2; rw [← h2]; exact h1⟩, fun h => .inl h⟩

theorem Runs.empty {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hT : ∀ᶠ j in atTop, T j = []) : Runs P S T := by
  refine Runs.mk const_cls (fun y h => .inl h) (.inl rfl) hS (hT.mono fun j hj v b b' h => ?_) (.none (hT.mono fun j hj d b => ?_))
  · rw [hj] at h; cases h
  · rintro ⟨v, d', b', -, h, -⟩; rw [hj] at h; cases h

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

theorem items_runs (Z : Setting p ω h m) {t : MosaicTime} (hl : Live p ω h m n t)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (I : Items) (s : F14.Side)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) (hT : ∀ᶠ j in atTop, One (T j))
    (k1 : KK p ω h m n I.lo) (k2 : KK p ω h m n I.hi) (k3 : KK p ω h m n I.lo') (k4 : KK p ω h m n I.hi') (k5 : KK p ω h m n I.top) (k6 : KK p ω h m n I.at1)
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → I.Of s j z (T j)) : Runs p.scale S T := by
  have C := cls Z n
  rcases hA with hA | A
  · refine Runs.mk C (fun y hy => Z.tame n y hy) (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hl, hI] with j h1 ⟨c, z, h2, h0, h3⟩ h4 d b ⟨v, d', b', h5, h6, _, _⟩
    refine h1 z h3 v (List.mem_map.2 ⟨_, h5, rfl⟩) ((mem_boundary (valid_state h2 h0 h3)).2 ?_)
    rcases ((h4 z h3).2 v b').1 h6 with ⟨-, h, -⟩ | ⟨k, h, -⟩ | ⟨-, ⟨k, h, -⟩, -⟩ | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inl h)
  · obtain ⟨τ, hτ, a⟩ := A.side s
    have hτρ : τ * -1 = 1 ∨ τ * -1 = -1 := by rcases hτ with rfl | rfl <;> simp
    have iff : ∀ (q : Prop) {R : ℕ → ℤ → ℤ → Prop}, Arcs3 (KK p ω h m n) (τ * -1) R → Arcs3 (KK p ω h m n) (τ * -1) fun j d b => q ∧ R j d b := by
      intro q R hR
      by_cases hq : q
      · exact hR.congr (.of_forall fun j d b => by simp [hq])
      · exact .none (.of_forall fun j d b h => hq h.1)
    have run : ∀ {lo hi}, KK p ω h m n lo → KK p ω h m n hi → _ := fun {lo hi} h1 h2 => ((a.ge C h1).lt C h2).comp C (.inr rfl) hτ k5
    refine Runs.mk C (fun y hy => Z.tame n y hy) hτρ hS hT ((((iff I.act (A.act _ _ hτρ (C.const 0))).or ((run k1 k2).or (run k3 k4))).or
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
theorem rim_runs (Z : Setting p ω h m) (hA : Apart p ω h m S n .start ∨ RimOK p ω h m S n)
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hI : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n 0 = some z ∧ T j = z.disk.boundary.zipIdx) : Runs p.scale S T := by
  have C := cls Z n
  have hT : ∀ᶠ j in atTop, One (T j) := by
    filter_upwards [hI] with j ⟨c, z, h1, h2, h3, h4⟩
    rw [h4]
    exact fun v b b' a a' => zipIdx_unique (P656.boundary_nodup _ (valid_state h1 h2 h3).1) a a'
  rcases hA with hA | A
  · refine Runs.mk C (fun y hy => Z.tame n y hy) (.inl rfl) hS hT (.none ?_)
    filter_upwards [hA, hI] with j h1 ⟨c, z, h2, h3, h4, h5⟩ d b ⟨v, d', b', h6, h7, _, _⟩
    rw [h5] at h7
    exact h1 z h4 v (List.mem_map.2 ⟨_, h6, rfl⟩) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h7))
  · obtain ⟨τ, hτ, a⟩ := A.rim
    have := a.comp C (.inl rfl) hτ (C.const 0)
    rw [mul_one] at this
    refine Runs.mk C (fun y hy => Z.tame n y hy) hτ hS hT (this.congr ?_)
    filter_upwards [hI] with j ⟨c, z, h2, h3, h4, h5⟩ d b
    obtain ⟨z', R, h6⟩ := rim_of h2 h3
    cases h4.symm.trans R.state
    rw [h5, h6]
    constructor
    · rintro ⟨k, ⟨c', h7, q, v, e, rfl, rfl, h8, h9⟩, rfl⟩
      cases h2.symm.trans h7
      exact ⟨v, e, q, h9, List.mem_zipIdx_iff_getElem?.2 h8, rfl, by simp⟩
    · rintro ⟨v, e, q, h9, h8, rfl, rfl⟩
      exact ⟨q, ⟨c, h2, q, v, e, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h8, h9⟩, by simp⟩


theorem empty_runs {P : ℕ → ℝ} (hT : ∀ᶠ j in atTop, T j = []) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) : Runs P S T := Runs.empty hS hT

/-- **A later sweep** as consumer. -/
theorem eat_sweep (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w →
      T j = (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary) : Runs p.scale S T := by
  have C := cls E.set n
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have G := sweep_states E hi
  have kl : KK p ω h m n (lowAt (fun j => p.finite j ω) p.scale h m n t u s) := .low ct cu
  have kH := seen_len (p := p) (ω := ω) (m := m) ct s
  have kW := seen_len (p := p) (ω := ω) (m := m) cu s
  obtain ⟨g, hg⟩ := E.tops n t u s ct cu
  refine items_runs E.set (G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, z, h1, h2, h3⟩) hA
    ⟨True, lowAt (fun j => p.finite j ω) p.scale h m n t u s, fun j => if g then sideLen (p.finite j ω) n (stp p ω h m n u j) s else sideLen (p.finite j ω) n (stp p ω h m n t j) s,
      fun j => max (lowAt (fun j => p.finite j ω) p.scale h m n t u s j) (sideLen (p.finite j ω) n (stp p ω h m n u j) s + 1),
      fun j => if g then sideLen (p.finite j ω) n (stp p ω h m n t j) s else 0, fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, False, fun _ => 0, False⟩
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
    have hlow : lowAt (fun j => p.finite j ω) p.scale h m n t u s j = (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) := rfl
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
theorem eat_terminal (E : Env p ω h m) {t : MosaicTime} (hc : IsCut h n t) (hl : Live p ω h m n t) (s : F14.Side) (g : Prop)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → One (T j) ∧ ∀ v b, (v, b) ∈ T j ↔
      (v, b) ∈ sideLabels z.frame s ∨ (g ∧ v = z.frame.target ∧ b = (z.frame.sideList s).length + 1)) : Runs p.scale S T := by
  have C := cls E.set n
  have kH := seen_len (p := p) (ω := ω) (m := m) hc s
  refine items_runs E.set hl hA ⟨True, fun _ => 0, fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, fun _ => 0, fun _ => 0,
    fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, False, fun _ => 0, g⟩ s hS ?_ (C.const 0) kH (C.const 0) (C.const 0) kH (C.const 0) ?_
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
theorem eat_jump (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hl : Live p ω h m n (.beforeJump i)) (s : F14.Side) (g g' : Prop)
    (hA : Apart p ω h m S n (.beforeJump i) ∨ Anch p ω h m S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z → ∀ v b, (v, b) ∈ T j ↔
      b = 0 ∧ ((g ∧ v = z.frame.active) ∨ (g' ∧ (z.frame.sideList s)[sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s + 1]? = some v))) :
    Runs p.scale S T := by
  have C := cls E.set n
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have kH := seen_len (p := p) (ω := ω) (m := m) cb s
  refine items_runs E.set hl hA ⟨g, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun j => sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s, g', fun j => sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s + 1, False⟩
    s hS ?_ (C.const 0) (C.const 0) (C.const 0) (C.const 0) kH (C.addc (seen_len ca s) 1) ?_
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


end CriticalFK.P2181
