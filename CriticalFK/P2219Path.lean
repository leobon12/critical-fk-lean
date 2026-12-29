import CriticalFK.P2178Sample
import CriticalFK.P2186Path

/-! P2219, part 1: `P2178.Plenty` for one input, deterministic. Used of the paths (`Ready`): sides are positive before the end and 0 after it, and almost every level is no value and no left limit of a side after the start.
Then almost every level is passed by jumps only (`P2186.first_below`, `last_below`), jumps are births (`P2186.kid_of`), and the depth in the child is a translation of the depth in the caller, one for each child; so null sets go back to null sets. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2219
open I01 P2178 P2114 P1645 P143 P1676 P2066
open P1153 (path tot G)
open P2036 (nd)
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid BornAt)

/-! ### Null sets of levels -/

theorem ae_add {A : ℝ → Prop} (h : ∀ᵐ c, A c) (d : ℝ) : ∀ᵐ c, A (d + c) :=
  (measurePreserving_add_left volume d).quasiMeasurePreserving.ae h

theorem ae_sub {A : ℝ → Prop} (h : ∀ᵐ c, A c) (d : ℝ) : ∀ᵐ c, A (d - c) :=
  (Measure.measurePreserving_sub_left volume d).quasiMeasurePreserving.ae h

/-- The place on a rim of length P, seen from the source. -/
theorem ae_fract {A : ℝ → Prop} (h : ∀ᵐ c, A c) {P : ℝ} (hP : 0 < P) (σ : ℝ) : ∀ᵐ x : ℝ, A (Int.fract (x / P - σ) * P) := by
  filter_upwards [ae_all_iff.2 fun n : ℤ => ae_add h (-(P * (σ + n)))] with x hx
  have e : Int.fract (x / P - σ) * P = -(P * (σ + ⌊x / P - σ⌋)) + x := by
    rw [Int.fract]; field_simp; ring
  rw [e]; exact hx _

theorem ae_rule {A : ℝ → Prop} (h : ∀ᵐ c, A c) (r : Rule) (k : Fin 2) (q : S12.PrimaryNode) : ∀ᵐ e, A (r.at k q e) := by
  unfold Rule.at
  split_ifs
  · exact h
  · exact ae_sub h _

/-- Almost every slot of a rim is inside of one side, at a depth which is good. -/
theorem ae_onSide {q : S12.PrimaryNode} (hP : 0 < perimOf q) {A : Fin 2 → ℝ → Prop} (h : ∀ k, ∀ᵐ c, 0 < c → c < sideOf q k 0 → A k c) :
    ∀ᵐ x, ∃ k c, OnSide q x k c ∧ A k c := by
  have ne : ∀ a : ℝ, ∀ᵐ c : ℝ, c ≠ a := fun a => by simp [ae_iff]
  filter_upwards [ae_fract (h 0) hP (sourceOf q), ae_fract (ae_sub (h 1) (perimOf q)) hP (sourceOf q), ae_fract (ne 0) hP (sourceOf q), ae_fract (ne (sideOf q 0 0)) hP (sourceOf q)] with x h1 h2 h3 h4
  have y0 : 0 < Int.fract (x / perimOf q - sourceOf q) * perimOf q := lt_of_le_of_ne (mul_nonneg (Int.fract_nonneg _) hP.le) (Ne.symm h3)
  have y1 : Int.fract (x / perimOf q - sourceOf q) * perimOf q < perimOf q := by
    have := mul_lt_mul_of_pos_right (Int.fract_lt_one (x / perimOf q - sourceOf q)) hP
    rwa [one_mul] at this
  have hp : perimOf q = sideOf q 0 0 + sideOf q 1 0 := rfl
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · exact ⟨0, _, ⟨y0, .inl ⟨rfl, h5, rfl⟩⟩, h1 y0 h5⟩
  · exact ⟨1, _, ⟨y0, .inr ⟨rfl, h5, rfl⟩⟩, h2 (by linarith) (by linarith)⟩

theorem ae_pick {A : ℝ → Prop} (h : ∀ᵐ c, A c) {φ ψ : ℝ} (hφ : φ < ψ) : ∃ c, φ < c ∧ c < ψ ∧ A c := by
  obtain ⟨c, h1, h2, h3⟩ := (Measure.dense_of_ae h).exists_between hφ
  exact ⟨c, h2, h3, h1⟩

/-! ### One input -/

structure Ready (v : SurfaceInput) : Prop where
  facts : Facts v
  pos : ∀ b k (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd v b) → 0 < sideOf (nd v b) k t
  stop : ∀ b k (t : ℝ≥0), lifeOf (nd v b) ≤ t → sideOf (nd v b) k t = 0
  miss : ∀ b, ∀ᵐ c : ℝ, ∀ k (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd v b) → 0 < t → ¬ Val (sideOf (nd v b) k) t c

variable {v : SurfaceInput} (R : Ready v)
include R

theorem node {a : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v a = some p) : p = nd v a := (Option.some.inj ((R.facts.node_at a).symm.trans h)).symm

/-- Both sides end at 0. -/
theorem ends {a : S12.Address} {k : Fin 2} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd v a)) {h : ℝ} (h0 : 0 < h) :
    ∃ r, s < r ∧ (r : ℝ≥0∞) < lifeOf (nd v a) ∧ sideOf (nd v a) k r < h := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, (L : ℝ≥0∞) = lifeOf (nd v a) := WithTop.ne_top_iff_exists.1 (show lifeOf (nd v a) ≠ ⊤ from R.facts.tree.top a)
  rw [← hL] at hs
  have hsL : s < L := ENNReal.coe_lt_coe.1 hs
  have e0 : tot (path (nd v a)) L = 0 := by
    change sideOf (nd v a) 0 L + sideOf (nd v a) 1 L = 0
    rw [R.stop a 0 L hL.symm.le, R.stop a 1 L hL.symm.le, add_zero]
  have hG : G (path (nd v a)) L = 0 := by
    by_contra hn
    exact lt_irrefl _ ((R.facts.tree.last a L hn).trans_eq hL.symm)
  have e1 : Function.leftLim (tot (path (nd v a))) L = 0 := by
    unfold G at hG; linarith
  have ht := P1153.tot_left (path (nd v a)) L
  rw [e1] at ht
  have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsL⟩
  obtain ⟨r, h1, h2⟩ := ((ht.eventually_lt_const h0).and (Ioo_mem_nhdsLT hsL)).exists
  have hr : (r : ℝ≥0∞) < lifeOf (nd v a) := by rw [← hL]; exact ENNReal.coe_lt_coe.2 h2.2
  refine ⟨r, h2.1, hr, ?_⟩
  have p0 := R.pos a 0 r hr
  have p1 := R.pos a 1 r hr
  have e : tot (path (nd v a)) r = sideOf (nd v a) 0 r + sideOf (nd v a) 1 r := rfl
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- A child is born once. -/
theorem born_eq {a : S12.Address} {i : ℕ} {k k' : Fin 2} {T T' : ℝ≥0} (h : BornAt v a i k T) (h' : BornAt v a i k' T') : T = T' :=
  R.facts.tree.ties a T T' (R.facts.jump_of h).1 ((R.facts.jump_of h).2.symm.trans (R.facts.jump_of h').2)

/-- A jump of a side is a birth on this side. -/
theorem birth {a : S12.Address} {k : Fin 2} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < lifeOf (nd v a)) (hj : sideOf (nd v a) k T - Function.leftLim (sideOf (nd v a) k) T ≠ 0) :
    ∃ i, BornAt v a i k T ∧ (nd v (kid a i)).2.1 = decide (0 < sideOf (nd v a) k T - Function.leftLim (sideOf (nd v a) k) T) ∧
      perimOf (nd v (kid a i)) = |sideOf (nd v a) k T - Function.leftLim (sideOf (nd v a) k) T| := by
  obtain ⟨s, rfl⟩ : ∃ s, ix s = k := by
    fin_cases k
    · exact ⟨.left, rfl⟩
    · exact ⟨.right, rfl⟩
  obtain ⟨i, h1, c, h2, h3, h4⟩ := P2186.kid_of R.facts (b := a) (s := s) (τ := T) hT hj
  cases node R h2
  exact ⟨i, h1, h3, h4⟩

omit R in
theorem cad (v : SurfaceInput) (a : S12.Address) (k : Fin 2) : IsCadlag (sideOf (nd v a) k) :=
  (path (nd v a)).cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u k) (by fun_prop)

/-- **Almost every depth goes on in the child**: for almost every c, whatever child is born on the side k, the slot c + d of its rim is inside of one side of the child, at a good depth. -/
theorem kids_ae (r : Rule) (a : S12.Address) (k : Fin 2) (d : ℕ → ℝ≥0 → ℝ) {A : ℕ → Fin 2 → ℝ → Prop} (h : ∀ i k', ∀ᵐ c, 0 < c → c < sideOf (nd v (kid a i)) k' 0 → A i k' c) :
    ∀ᵐ c, ∀ i T, BornAt v a i k T → ∃ k' c', OnSide (nd v (kid a i)) (r.at k (nd v (kid a i)) (d i T + c)) k' c' ∧ A i k' c' := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hT : ∃ T, BornAt v a i k T
  · obtain ⟨T, hT⟩ := hT
    have hP : 0 < perimOf (nd v (kid a i)) := by
      obtain ⟨p, c, -, h2, h3, -⟩ := hT
      cases node R h2; exact h3
    filter_upwards [ae_add (ae_rule (ae_onSide hP (h i)) r k (nd v (kid a i))) (d i T)] with c hc T' hT'
    cases born_eq R hT hT'
    exact hc
  · exact .of_forall fun c T h => absurd ⟨T, h⟩ hT

/-- The first passage below a level which is missed. -/
theorem eaten {a : S12.Address} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd v a)) {k : Fin 2} {c : ℝ} (h0 : 0 < c) (h1 : c < sideOf (nd v a) k s)
    (hm : ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd v a) → 0 < t → ¬ Val (sideOf (nd v a) k) t (sideOf (nd v a) k s - c)) :
    ∃ i T, BornAt v a i k T ∧ Eaten v a s k c i T (sideOf (nd v a) k T + perimOf (nd v (kid a i)) - sideOf (nd v a) k s + c) := by
  obtain ⟨r, r1, r2, r3⟩ := ends R hs (k := k) (sub_pos.2 h1)
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := P2186.first_below (cad v a k) (g := sideOf (nd v a) k s - c) (by linarith) r1.le r3 fun u u1 u2 =>
    hm u (lt_of_le_of_lt (by exact_mod_cast u2) r2) (zero_le.trans_lt u1)
  have hT : (T : ℝ≥0∞) < lifeOf (nd v a) := lt_of_le_of_lt (by exact_mod_cast t2) r2
  have hd : sideOf (nd v a) k T - Function.leftLim (sideOf (nd v a) k) T < 0 := by linarith
  obtain ⟨i, b1, b2, b3⟩ := birth R hT hd.ne
  rw [decide_eq_false (not_lt.2 hd.le)] at b2
  rw [abs_of_neg hd] at b3
  refine ⟨i, T, b1, nd v a, nd v (kid a i), R.facts.node_at _, R.facts.node_at _, b1, t1, b2, fun u u1 u2 => ?_, t3, by linarith, by ring⟩
  rcases u1.eq_or_lt with e | e
  · rw [← e]; linarith
  · exact lt_of_le_of_ne (t5 u u1 u2) fun e' => hm u (lt_trans (by exact_mod_cast u2) hT) (zero_le.trans_lt e) (.inl e'.symm)

/-- Chains of every length, at almost every depth. -/
theorem falls_ae (g : Rule) : ∀ (n : ℕ) (a : S12.Address) (s : ℝ≥0) (k : Fin 2), ∀ᵐ c, 0 < c → c < sideOf (nd v a) k s → ∃ l : List ℕ, l.length = n ∧ Falls g v l a s k c
  | 0, _, _, _ => .of_forall fun _ _ _ => ⟨[], rfl, trivial⟩
  | n + 1, a, s, k => by
    filter_upwards [ae_sub (R.miss a) (sideOf (nd v a) k s), kids_ae R g a k (fun i T => sideOf (nd v a) k T + perimOf (nd v (kid a i)) - sideOf (nd v a) k s)
      (A := fun i k' c' => ∃ l : List ℕ, l.length = n ∧ Falls g v l (kid a i) 0 k' c') fun i k' => falls_ae g n (kid a i) 0 k'] with c h1 h2 h3 h4
    have hs : (s : ℝ≥0∞) < lifeOf (nd v a) := by
      by_contra hn
      rw [R.stop a k s (not_lt.1 hn)] at h4
      exact lt_asymm h3 h4
    obtain ⟨i, T, b1, b2⟩ := eaten R hs h3 h4 (h1 k)
    obtain ⟨k', c', h5, l, h6, h7⟩ := h2 i T b1
    exact ⟨i :: l, by rw [List.length_cons, h6], T, _, _, k', c', b2, R.facts.node_at _, h5, h7⟩

theorem deep_ae (g : Rule) (a : S12.Address) (s : ℝ≥0) (k : Fin 2) : ∀ᵐ c, 0 < c → c < sideOf (nd v a) k s → Deep g v a s k c := by
  filter_upwards [ae_all_iff.2 fun n => falls_ae R g n a s k] with c hc h1 h2 n using hc n h1 h2

/-- The last passage above a level which is missed, seen from the end of a window. -/
theorem rises {a : S12.Address} {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf (nd v a)) {k : Fin 2} {E c : ℝ} (hE : Tendsto (sideOf (nd v a) k) (𝓝[<] t) (𝓝 E)) (h0 : 0 < c)
    (h1 : ∃ u ∈ Ico s t, sideOf (nd v a) k u < E - c) (hm : ∀ u : ℝ≥0, (u : ℝ≥0∞) < lifeOf (nd v a) → 0 < u → ¬ Val (sideOf (nd v a) k) u (E - c)) (hz : sideOf (nd v a) k 0 ≠ E - c) :
    ∃ i T, BornAt v a i k T ∧ Rises v a s t k E c i (sideOf (nd v a) k T - E + c) := by
  have t0 : 0 < t := zero_le.trans_lt hst
  have := leftNeBot t0
  have hE' : Function.leftLim (sideOf (nd v a) k) t = E := leftLim_eq_of_tendsto hE
  have miss : ∀ u ≤ t, ¬ Val (sideOf (nd v a) k) u (E - c) := fun u hu => by
    rcases eq_or_lt_of_le (zero_le (a := u)) with e | e
    · rw [← e]; rintro (h | h)
      · exact hz h
      · rw [leftLim_zero] at h; exact hz h
    · exact hm u (lt_of_le_of_lt (by exact_mod_cast hu) ht) e
  -- an infimum above the level bounds all values
  have low : ∀ {σ : ℝ≥0}, E - c < sInf (lset (sideOf (nd v a) k) (σ, true) (t, false)) → ∀ u, σ ≤ u → u < t → E - c < sideOf (nd v a) k u := fun {σ} h u u1 u2 => by
    refine h.trans_le (csInf_le ?_ (.inl ⟨u, u1, u2.le, fun e => absurd e u2.ne, rfl⟩))
    refine ⟨0, ?_⟩
    rintro x (⟨r, -, r2, -, rfl⟩ | ⟨r1, -⟩)
    · exact (R.pos a k r (lt_of_le_of_lt (by exact_mod_cast r2) ht)).le
    · cases r1
  obtain ⟨u, u1, u2⟩ := h1
  rcases P2186.last_below (cad v a k) (t := (t, false)) (g := E - c) (fun _ => t0) (by simp only [Bool.false_eq_true, ite_false]; rw [hE']; linarith) miss with h | ⟨T, h3, h4, h5, h6, h7, h8⟩
  · exact absurd (low h u zero_le u1.2) (lt_asymm u2)
  have hTt : T < t := h5.elim id fun h => by cases h.2 rfl
  have hsT : s < T := by
    by_contra hn
    exact lt_asymm u2 (low h8 u ((not_lt.1 hn).trans u1.1) u1.2)
  have hd : 0 < sideOf (nd v a) k T - Function.leftLim (sideOf (nd v a) k) T := by linarith
  obtain ⟨i, b1, b2, b3⟩ := birth R (lt_trans (by exact_mod_cast hTt) ht) hd.ne'
  rw [decide_eq_true hd] at b2
  rw [abs_of_pos hd] at b3
  exact ⟨i, T, b1, nd v a, nd v (kid a i), T, R.facts.node_at _, R.facts.node_at _, b1, hsT, hTt, b2, by linarith, low h8, by ring⟩

/-- **`Plenty`**, deterministic. -/
theorem plenty_of (g g' : Rule) : Plenty g g' v := by
  refine ⟨fun a p s hp _ k φ ψ h0 h1 h2 => ?_, fun a p s t hp hst ht k E L L' hL φ ψ h0 h1 h2 => ?_, fun a p hp φ ψ h0 h1 h2 => ?_⟩
  · cases node R hp
    obtain ⟨c, c1, c2, c3⟩ := ae_pick (deep_ae R g a s k) h1
    exact ⟨c, c1, c2, c3 (h0.trans_lt c1) (c2.trans_le h2)⟩
  · cases node R hp
    obtain ⟨hE, -, hG⟩ := hL
    have ne : ∀ᵐ c : ℝ, sideOf (nd v a) k 0 ≠ c := by simp [ae_iff]
    have H := (ae_sub (R.miss a) E).and ((ae_sub ne E).and (kids_ae R g' a k (fun _ T => sideOf (nd v a) k T - E) (A := fun i k' c' => Deep g v (kid a i) 0 k' c') fun i k' => deep_ae R g (kid a i) 0 k'))
    obtain ⟨c, c1, c2, m1, m2, m3⟩ := ae_pick H h1
    obtain ⟨_, ⟨u, u1, rfl⟩, u2⟩ := (isGLB_lt_iff hG).1 (show E - L' < E - c by linarith)
    obtain ⟨i, T, b1, b2⟩ := rises R hst ht hE (h0.trans_lt c1) ⟨u, u1, u2⟩ (m1 k) m2
    obtain ⟨k', c', h5, h6⟩ := m3 i T b1
    exact ⟨c, c1, c2, i, _, _, k', c', b2, R.facts.node_at _, h5, h6⟩
  · cases node R hp
    obtain ⟨x, x1, x2, k, c, x3, x4⟩ := ae_pick (ae_onSide (h0.trans_lt (h1.trans_le h2)) fun k => deep_ae R g a 0 k) h1
    exact ⟨x, x1, x2, k, c, x3, x4⟩

end CriticalFK.P2219
#print axioms CriticalFK.P2219.plenty_of
