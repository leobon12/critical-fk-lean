import CriticalFK.P1886Line

/-! P1886, the part with probability, second half: `line_free`, `cut_free`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1886
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1680 P1338

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a b : S12.Address} {h : ℕ}
variable (G : Good p ω h m)
include G

/-- One more perimeter. -/
theorem link_free (hL : Link p ω h m a b) {k : ℤ} (hk : k ≠ 0) {y : Sq} (hy : Cls p ω h m a y) :
    ∀ᶠ j in atTop, ¬ (k * rimLen (p.finite j ω) b + y j = 0 ∨ k * rimLen (p.finite j ω) b + y j = -2) := by
  by_contra hcon
  have hcon : ∃ᶠ j in atTop, k * rimLen (p.finite j ω) b + y j = 0 ∨ k * rimLen (p.finite j ω) b + y j = -2 := by
    simpa [Filter.Frequently] using hcon
  have ha := hL.par.here.1
  have hb := hL.par.here.2
  obtain ⟨i, r, σ, hr, hra, hj, hR⟩ := hL.len
  have cB : IsCut h a (.beforeJump i) := .before hr hra hj
  have cA : IsCut h a (.afterJump i) := .after hr hra hj
  obtain ⟨hy1, e, u, hu, he⟩ := hy
  obtain ⟨a', v, hv, hfo⟩ := G.node ha
  have rim := rim_ev G.line.ready ha
  let c : List (ℤ × F14.Side × MosaicTime × MosaicTime) :=
    [(k, σ, .beforeJump i, .beforeJump i), (-k, σ, .afterJump i, .afterJump i), (e, .left, .start, .start), (e, .right, .start, .start)]
  have eq : ∀ᶠ j in atTop, lowsAt p ω h m a c j + 0 * sourceAt (p.finite j ω) a + (u j + (2 * e - 2 * k)) = k * rimLen (p.finite j ω) b + y j := by
    filter_upwards [hR, he, rim] with j h1 h2 h3
    rw [h1, h2, h3.1]
    simp only [c, lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, start_side]
    ring
  have hF : Fixed fun j => k * rimLen (p.finite j ω) b + y j := by
    refine fixed_of (G.sharp (n := a) ?_) hcon
    exact (((((Seen.low cB cB).sub (.low cA cA)).subc 2).congr (hR.mono fun j hj => hj.symm)).zsmul k).add hy1
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := c) (by simp [c, cB, cA, IsCut.start]) (f := 0) (above_add G hu (.const (2 * e - 2 * k)))
    (by obtain ⟨z, hz⟩ := hF; exact ⟨z, by filter_upwards [hz, eq] with j h1 h2; rw [h2, h1]⟩)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have ne : limLow h m (path v) σ (.beforeJump i) (.beforeJump i) ≠ limLow h m (path v) σ (.afterJump i) (.afterJump i) := fun h0 => by
    obtain ⟨j, h1, h2, h3⟩ := ((G.low_eq hv hfo cB cB cA cA σ h0).and (hR.and (G.rim_top hb 0))).exists
    omega
  obtain ⟨s', hs'⟩ : ∃ s' : F14.Side, s' ≠ σ := by cases σ; exacts [⟨.right, by simp⟩, ⟨.left, by simp⟩]
  have k1 := hd σ _ (t0 σ)
  have k2 := hd s' _ (t0 s')
  have k3 := hd σ (limLow h m (path v) σ (.beforeJump i) (.beforeJump i))
  have k4 := hd σ (limLow h m (path v) σ (.afterJump i) (.afterJump i))
  rw [Finset.sum_filter] at k1 k2 k3 k4
  have q0 : e = d := by cases σ <;> cases s' <;> first | exact absurd rfl hs' | simpa [c, Fin.sum_univ_four, start_low] using k2
  refine alg_link hk ne (x := sideVal (path v) σ 0) q0 ?_ (fun h0 => ?_) fun h0 => ?_
  · cases σ <;> simpa [c, Fin.sum_univ_four, start_low] using k1
  · cases σ <;> simpa [c, Fin.sum_univ_four, start_low, ne.symm] using k3 h0
  · cases σ <;> simpa [c, Fin.sum_univ_four, start_low, ne] using k4 h0

/-- **The perimeters of a line are independent.** -/
theorem line_free {L : List S12.Address} (hL : Line (Link p ω h m) L) (hn : ∀ a ∈ L, Here p ω a) :
    ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → rsum (p.finite j ω) L g = 0 ∨ rsum (p.finite j ω) L g = -2 → ∀ a ∈ L, g a = 0 := by
  induction hL with
  | one a =>
    filter_upwards [G.rim_top (hn a (by simp)) 3] with j hj g _ h0
    have h0 : g a * rimLen (p.finite j ω) a = 0 ∨ g a * rimLen (p.finite j ω) a = -2 := by simpa [rsum] using h0
    have : g a = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases h0 with h0 | h0 <;> nlinarith
    simpa using this
  | @cons a b l h1 h2 ih =>
    have ih := ih fun a ha => hn a (List.mem_cons_of_mem _ ha)
    have ha := h2.par.here.1
    have hl : ∀ a' ∈ a :: l, KK p ω h m a (fun j => rimLen (p.finite j ω) a') ∧ (a' = a ∨ Above p ω h m a fun j => rimLen (p.finite j ω) a') := by
      intro a' h3
      rcases List.mem_cons.1 h3 with rfl | h3
      · exact ⟨seen_rim G.env.set ha, .inl rfl⟩
      · exact (line_above G h1 ha a' h3).imp_right .inr
    have h3 : ∀ᶠ j in atTop, ∀ k ∈ (Finset.Icc (-4 : ℤ) 4).erase 0, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) →
        ¬ (k * rimLen (p.finite j ω) b + rsum (p.finite j ω) (a :: l) g = 0 ∨ k * rimLen (p.finite j ω) b + rsum (p.finite j ω) (a :: l) g = -2) :=
      (Finset.eventually_all _).2 fun k hk => unif G hl (Q := fun j z => ¬ (k * rimLen (p.finite j ω) b + z = 0 ∨ k * rimLen (p.finite j ω) b + z = -2)) fun y hy => link_free G h2 (Finset.ne_of_mem_erase hk) hy
    filter_upwards [ih, h3] with j j1 j2 g hg h0
    have e : rsum (p.finite j ω) (b :: a :: l) g = g b * rimLen (p.finite j ω) b + rsum (p.finite j ω) (a :: l) g := by simp [rsum]
    rw [e] at h0
    have hb : g b = 0 := by
      by_contra hne
      exact j2 (g b) (Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 (hg b)⟩) g hg h0
    rw [hb, zero_mul, zero_add] at h0
    intro a' h4
    rcases List.mem_cons.1 h4 with rfl | h4
    · exact hb
    · exact j1 g hg h0 a' h4

/-- One reading at a later cut. -/
theorem cut_one (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) {y : Sq} (hy : Cls p ω h m n y) :
    ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j = 0 → 2 + y j ≠ 0 →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right := by
  by_cases hcon : ∃ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j = 0
  swap
  · exact (not_frequently.1 hcon).mono fun j hj h0 => (hj h0).elim
  obtain ⟨hy1, e, u, hu, he⟩ := hy
  obtain ⟨a', v, hv, hfo⟩ := G.node hn
  have rim := rim_ev G.line.ready hn
  let c : List (ℤ × F14.Side × MosaicTime × MosaicTime) := [(1, .left, t, t), (1, .right, t, t), (e, .left, .start, .start), (e, .right, .start, .start)]
  have eq : ∀ᶠ j in atTop, lowsAt p ω h m n c j + 0 * sourceAt (p.finite j ω) n + (u j + (2 * e + 2)) =
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j := by
    filter_upwards [he, rim] with j h2 h3
    rw [h2, h3.1]
    simp only [c, lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, start_side]
    ring
  have hF : Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j :=
    fixed_of (G.sharp (n := n) ((((Seen.low ht ht).add (.low ht ht)).addc 2).add hy1)) (hcon.mono fun j hj => .inl hj)
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := c) (by simp [c, ht, IsCut.start]) (f := 0) (above_add G hu (.const (2 * e + 2)))
    (by obtain ⟨z, hz⟩ := hF; exact ⟨z, by filter_upwards [hz, eq] with j h1 h2; rw [h2, h1]⟩)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have k1 := hd .left _ (t0 .left)
  have k2 := hd .right _ (t0 .right)
  have k3 := hd .left (limLow h m (path v) .left t t)
  have k4 := hd .right (limLow h m (path v) .right t t)
  have key : (limLow h m (path v) .left t t = sideVal (path v) .left 0 ∧ limLow h m (path v) .right t t = sideVal (path v) .right 0) ∨
      (limLow h m (path v) .left t t = 0 ∧ limLow h m (path v) .right t t = 0) := by
    rw [Finset.sum_filter] at k1 k2 k3 k4
    have a1 := alg_cut (A := limLow h m (path v) .left t t) (x := sideVal (path v) .left 0) (e := e) (d := d) (by simpa [c, Fin.sum_univ_four, start_low] using k1)
      (by simpa [c, Fin.sum_univ_four, start_low] using k3)
    have a2 := alg_cut (A := limLow h m (path v) .right t t) (x := sideVal (path v) .right 0) (e := e) (d := d) (by simpa [c, Fin.sum_univ_four, start_low] using k2)
      (by simpa [c, Fin.sum_univ_four, start_low] using k4)
    rcases a1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases a2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact .inl ⟨a1, a2⟩
    · omega
    · omega
    · exact .inr ⟨a1, a2⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · filter_upwards [G.low_eq hv hfo ht ht .start .start .left (h1.trans (start_low _ _).symm), G.low_eq hv hfo ht ht .start .start .right (h2.trans (start_low _ _).symm)]
      with j j1 j2 _ _
    rw [j1, j2, start_side, start_side]; exact ⟨rfl, rfl⟩
  · have z : ∀ s, limLow h m (path v) s t t = 0 → ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t t s j = 0 := fun s hs => by
      rcases G.window hv hfo ht ht s with h3 | h3
      · exact h3.1
      · exact (h3.1.ne' hs).elim
    filter_upwards [z _ h1, z _ h2] with j j1 j2 h3 h4
    rw [j1, j2] at h3; omega

/-- **The perimeter at a later cut.** -/
theorem cut_free {l : List S12.Address} (hL : Line (Link p ω h m) (n :: l)) (hn : ∀ a ∈ n :: l, Here p ω a) {t : MosaicTime} (ht : IsCut h n t) :
    ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + rsum (p.finite j ω) (n :: l) g = 0 →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right := by
  have hn0 := hn n List.mem_cons_self
  have hl : ∀ a' ∈ n :: l, KK p ω h m n (fun j => rimLen (p.finite j ω) a') ∧ (a' = n ∨ Above p ω h m n fun j => rimLen (p.finite j ω) a') := by
    intro a' h3
    rcases List.mem_cons.1 h3 with rfl | h3
    · exact ⟨seen_rim G.env.set hn0, .inl rfl⟩
    · exact (line_above G hL hn0 a' h3).imp_right .inr
  filter_upwards [unif G hl (Q := fun j z => lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + z = 0 → 2 + z ≠ 0 →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right) fun y hy => cut_one G hn0 ht hy, line_free G hL hn] with j j1 j2 g hg h0
  refine j1 g hg h0 fun h3 => ?_
  have h4 := j2 g hg (.inr (by omega))
  have : rsum (p.finite j ω) (n :: l) g = 0 := by
    unfold rsum
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) fun a ha => by rw [h4 a ha, zero_mul]]
    simp
  omega

end CriticalFK.P1886
#print axioms CriticalFK.P1886.line_free
#print axioms CriticalFK.P1886.cut_free
