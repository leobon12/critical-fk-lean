import CriticalFK.P1886Good
import CriticalFK.P1886Link

/-! P2204, part 3: `P1886.link_free` and `P1886.line_free` with any bounded right-hand side: along a line of callers a combination of perimeters with small coefficients is 0 or larger than M. The proofs are those of P1886. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1680 P1338 P1886

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a b : S12.Address} {h : ℕ}

omit [MeasurableSpace Ω] in
theorem fixed_le {y : Sq} {M : ℕ} (hy : Sharp y) (hf : ∃ᶠ j in atTop, |y j| ≤ M) : Fixed y := by
  rcases hy with h | h | h
  · exact h
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually (h.eventually_ge_atTop (M + 1))).exists; rw [abs_le] at h1; omega
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually (h.eventually_le_atBot (-M - 1))).exists; rw [abs_le] at h1; omega

variable (G : Good p ω h m) (M : ℕ)
include G

theorem link_free (hL : Link p ω h m a b) {k : ℤ} (hk : k ≠ 0) {y : Sq} (hy : P1886.Cls p ω h m a y) :
    ∀ᶠ j in atTop, ¬ |k * rimLen (p.finite j ω) b + y j| ≤ M := by
  by_contra hcon
  have hcon : ∃ᶠ j in atTop, |k * rimLen (p.finite j ω) b + y j| ≤ M := by simpa [Filter.Frequently] using hcon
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
    refine fixed_le (G.sharp (n := a) ?_) hcon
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

/-- **A small combination of the perimeters of a line is far from 0.** -/
theorem line_free {L : List S12.Address} (hL : Line (Link p ω h m) L) (hn : ∀ a ∈ L, Here p ω a) :
    ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → |rsum (p.finite j ω) L g| ≤ M → ∀ a ∈ L, g a = 0 := by
  induction hL with
  | one a =>
    filter_upwards [G.rim_top (hn a (by simp)) (M + 1)] with j hj g _ h0
    have h0 : |g a * rimLen (p.finite j ω) a| ≤ M := by simpa [rsum] using h0
    have : g a = 0 := by
      by_contra hne
      rw [abs_le] at h0
      have hj : (M : ℤ) + 1 ≤ rimLen (p.finite j ω) a := by omega
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith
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
        ¬ |k * rimLen (p.finite j ω) b + rsum (p.finite j ω) (a :: l) g| ≤ M :=
      (Finset.eventually_all _).2 fun k hk => unif G hl (Q := fun j z => ¬ |k * rimLen (p.finite j ω) b + z| ≤ M) fun y hy => link_free G M h2 (Finset.ne_of_mem_erase hk) hy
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

end CriticalFK.P2204
