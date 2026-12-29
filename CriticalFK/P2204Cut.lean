import CriticalFK.P2204Free
import CriticalFK.P1886Fair

/-! P2204, part 4: `P1886.cut_free` with a bounded right-hand side (`cut_wide`), and at one finite map: the values of two common slots which differ by at most M are equal, and then the weights are equal too (`far`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 P799 P965 P1153 P1374 P1644 P1645 P1647 P872 P1680 P1338 P1886

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- Both sides have a positive limit at every cut. -/
theorem cut_pos (G : Good p ω h m) {a} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) : 0 < limLow h m (path v) s t t := by
  have hc := P1680.here_of G.line hf
  obtain ⟨f, x, C, e⟩ := cut_all G.three hv hf hc (G.env.adm.mono fun j hj => hj.2.1) ht
  have W : Win p ω a v f f x x := ⟨C, C, .of_forall fun _ => le_rfl⟩
  obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
  have hlim := (G.line.lows n a v hv hf).2 s t t ht ht
  rw [tendsto_nhds_unique hlim (h2.congr' ?_)]
  · exact hm
  · filter_upwards [hc, hf, e] with j ⟨c, r0⟩ r r1
    simp only [lowAt, r1.1]
    rw [low_mn r0 r r1.2 s]; simp

variable (G : Good p ω h m) (M : ℕ)
include G

/-- Both sides are long at every cut. -/
theorem cut_top (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) : ∀ᶠ j in atTop, (M : ℤ) ≤ lowAt (fun j => p.finite j ω) p.scale h m n t t s j := by
  obtain ⟨a, v, hv, hf⟩ := G.node hn
  have h1 := (G.line.lows n a v hv hf).2 s t t ht ht
  have h2 := top_of G.line.ready.base.scale (cut_pos G hv hf ht s) h1
  filter_upwards [h2.eventually_ge_atTop (M : ℝ)] with j hj
  exact_mod_cast hj

theorem cut_one (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) {y : Sq} (hy : P1886.Cls p ω h m n y) :
    ∀ᶠ j in atTop, |lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j| ≤ M →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right := by
  by_cases hcon : ∃ᶠ j in atTop, |lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + y j| ≤ M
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
    fixed_le (G.sharp (n := n) ((((Seen.low ht ht).add (.low ht ht)).addc 2).add hy1)) hcon
  obtain ⟨d, hd⟩ := (G.gen hv hfo (c := c) (by simp [c, ht, IsCut.start]) (f := 0) (above_add G hu (.const (2 * e + 2)))
    (by obtain ⟨z, hz⟩ := hF; exact ⟨z, by filter_upwards [hz, eq] with j h1 h2; rw [h2, h1]⟩)).2
  have t0 : ∀ s, sideVal (path v) s 0 ≠ 0 := fun s => by rw [← start_low (h := h) (m := m)]; exact (G.start_pos hv hfo s).ne'
  have k1 := hd .left _ (t0 .left)
  have k2 := hd .right _ (t0 .right)
  have k3 := hd .left (limLow h m (path v) .left t t)
  have k4 := hd .right (limLow h m (path v) .right t t)
  have key : limLow h m (path v) .left t t = sideVal (path v) .left 0 ∧ limLow h m (path v) .right t t = sideVal (path v) .right 0 := by
    rw [Finset.sum_filter] at k1 k2 k3 k4
    have a1 := alg_cut (A := limLow h m (path v) .left t t) (x := sideVal (path v) .left 0) (e := e) (d := d) (by simpa [c, Fin.sum_univ_four, start_low] using k1)
      (by simpa [c, Fin.sum_univ_four, start_low] using k3)
    have a2 := alg_cut (A := limLow h m (path v) .right t t) (x := sideVal (path v) .right 0) (e := e) (d := d) (by simpa [c, Fin.sum_univ_four, start_low] using k2)
      (by simpa [c, Fin.sum_univ_four, start_low] using k4)
    exact ⟨(a1.resolve_right fun h => (cut_pos G hv hfo ht .left).ne' h.1).1, (a2.resolve_right fun h => (cut_pos G hv hfo ht .right).ne' h.1).1⟩
  filter_upwards [G.low_eq hv hfo ht ht .start .start .left (key.1.trans (start_low _ _).symm), G.low_eq hv hfo ht ht .start .start .right (key.2.trans (start_low _ _).symm)]
    with j j1 j2 _
  rw [j1, j2, start_side, start_side]; exact ⟨rfl, rfl⟩

/-- **The perimeter at a later cut.** -/
theorem cut_wide {l : List S12.Address} (hL : Line (Link p ω h m) (n :: l)) (hn : ∀ a ∈ n :: l, Here p ω a) {t : MosaicTime} (ht : IsCut h n t) :
    ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) →
      |lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + rsum (p.finite j ω) (n :: l) g| ≤ M →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right := by
  have hn0 := hn n List.mem_cons_self
  have hl : ∀ a' ∈ n :: l, KK p ω h m n (fun j => rimLen (p.finite j ω) a') ∧ (a' = n ∨ Above p ω h m n fun j => rimLen (p.finite j ω) a') := by
    intro a' h3
    rcases List.mem_cons.1 h3 with rfl | h3
    · exact ⟨seen_rim G.env.set hn0, .inl rfl⟩
    · exact (line_above G hL hn0 a' h3).imp_right .inr
  filter_upwards [unif G hl (Q := fun j z => |lowAt (fun j => p.finite j ω) p.scale h m n t t .left j + lowAt (fun j => p.finite j ω) p.scale h m n t t .right j + 2 + z| ≤ M →
      lowAt (fun j => p.finite j ω) p.scale h m n t t .left j = sideLen (p.finite j ω) n 0 .left ∧
      lowAt (fun j => p.finite j ω) p.scale h m n t t .right j = sideLen (p.finite j ω) n 0 .right) fun y hy => cut_one G M hn0 ht hy] with j j1 g hg h0
  exact j1 g hg h0
end limit

section finite
open S03 P873 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {l : List S12.Address} {Z A : Prop}

/-- The perimeters on the way to the consumer satisfy no small relation, up to M. -/
structure Wide (c : FiniteChartCode) (t : BoundaryPort) (L : List S12.Address) (A : Prop) (M : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  line : ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → |rsum x L g| ≤ M → ∀ a ∈ L, g a = 0
  cut : ¬ A → ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → |rest c t x P m + rsum x L g| ≤ M →
    sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left = sideLen x (adr c t) 0 .left ∧ sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right = sideLen x (adr c t) 0 .right

/-- **Shifts are equal or far apart.** -/
theorem far (X : Ctx c s t a0 l Z A) (hx : c.Realized x P m) {M : ℕ} (hF : Wide c t (adr c t :: l) A M x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m)
    (hv : |pairValue (P1684.nat s.2.2 t.2.2) y - pairValue (P1684.nat s.2.2 t.2.2) w| ≤ M) :
    y.1.1 = w.1.1 ∨ ¬ Cross c t A x y ∧ ¬ Cross c t A x w ∧ ∀ a ∈ adr c t :: l, wt c t a0 Z A x y a = wt c t a0 Z A x w a := by
  obtain ⟨J, hJ⟩ := X.value hx
  have h1 := hJ y hy
  have h2 := hJ w hw
  have E := X.eat x P m hx
  have bd : ∀ v v' : (ℕ × ℕ) × (ℕ × ℕ), ∀ a, -4 ≤ wt c t a0 Z A x v a - wt c t a0 Z A x v' a ∧ wt c t a0 Z A x v a - wt c t a0 Z A x v' a ≤ 4 := fun v v' a => by
    have := wt_bound (c := c) (t := t) (a0 := a0) (Z := Z) (A := A) (x := x) v a
    have := wt_bound (c := c) (t := t) (a0 := a0) (Z := Z) (A := A) (x := x) v' a
    omega
  have one : ∀ v v', |rest c t x P m + (rsum x (adr c t :: l) (wt c t a0 Z A x v) - rsum x (adr c t :: l) (wt c t a0 Z A x v'))| ≤ M → ¬ A →
      sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .left = sideLen x (adr c t) 0 .left ∧ sideLen x (adr c t) (firstAt x P m (reqs c) t.1) .right = sideLen x (adr c t) 0 .right :=
    fun v v' h hA => hF.cut hA _ (bd v v') (by rw [rsum_sub]; exact h)
  rw [abs_le] at hv
  by_cases cy : Cross c t A x y <;> by_cases cw : Cross c t A x w
  · exact .inl (E.one y hy w hw cy cw)
  · exfalso
    refine E.short y hy cy ?_
    rw [ite_eq_left cy] at h1
    rw [ite_eq_right cw] at h2
    rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2
    · exact one w y (by rw [abs_le]; constructor <;> linarith) cy.1
    · exact one y w (by rw [abs_le]; constructor <;> linarith) cy.1
  · exfalso
    refine E.short w hw cw ?_
    rw [ite_eq_right cy] at h1
    rw [ite_eq_left cw] at h2
    rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2
    · exact one y w (by rw [abs_le]; constructor <;> linarith) cw.1
    · exact one w y (by rw [abs_le]; constructor <;> linarith) cw.1
  · refine .inr ⟨cy, cw, fun a ha => ?_⟩
    rw [ite_eq_right cy] at h1
    rw [ite_eq_right cw] at h2
    have := hF.line _ (bd y w) (by rw [rsum_sub, abs_le]; rcases sgn_cases t.2.2 with h3 | h3 <;> rw [h3] at h1 h2 <;> constructor <;> linarith) a ha
    linarith

theorem far_eq (X : Ctx c s t a0 l Z A) (hx : c.Realized x P m) (hP : Plain c) {M : ℕ} (hF : Wide c t (adr c t :: l) A M x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m)
    (hv : |pairValue (P1684.nat s.2.2 t.2.2) y - pairValue (P1684.nat s.2.2 t.2.2) w| ≤ M) : pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w := by
  rcases far X hx hF hy hw hv with h | ⟨h1, h2, h3⟩
  · obtain ⟨p1, p2, p3, -⟩ := hP s t X.ports x P m hx
    obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
    obtain ⟨k1, k2, k3⟩ := mem_comm.1 hw
    rw [Prod.ext (P1801.once p2 h1 k1 h) (P1801.once p3 h2 k2 (by rw [h3, k3, h]))]
  · exact X.value_eq hx hy hw h3 (iff_of_false h1 h2)
end finite

end CriticalFK.P2204
