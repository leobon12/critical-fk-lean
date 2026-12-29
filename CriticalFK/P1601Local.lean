import CriticalFK.P1601Fix
import CriticalFK.P1601Count
import CriticalFK.P1601Comb
import CriticalFK.P557Family

/-! P1601: the selection of P348 near a compact set K, read from the fields in a window W around K. The tests depend on the fields only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1601
open MoT.S03S2 S10 S15 P348 P348.Fix P557

abbrev Pr := LocalPair ringWindow
/-- One atom, and the pair itself as output. -/
def cat0 : S14.AtomCatalogue Pr ℕ := S14.singletonCatalogue fun _ => 0
def draw0 : ℤ → ℕ → Pr → ℝ → Pr := fun _ _ f _ => f
abbrev tst (E : ℤ → Set Pr) : ShellTests ringWindow Pr := ⟨cat0, draw0, E⟩
abbrev Fx (Rl : ℝ) := Fix ringGeometry ringWindow cat0 draw0 4 1 Rl
abbrev lbl (N : ℕ) : Finset ℤ := Finset.Icc (N : ℤ) (2 * N)

theorem suc_iff {W : Window} (E : ℤ → Set Pr) (p : LocalPair W × (GridCode → ℕ → ℝ)) (c : GridCode) :
    sucW (tst E) ringGeometry p c ↔ locW ringWindow ringGeometry p.1 c ∈ E (ringAt c).label :=
  ⟨fun h => h 0 Nat.one_pos, fun h _ _ => h⟩

theorem sucO_iff {Rb : ℝ} (E : ℤ → Set Pr) (s : Om Rb) (c : GridCode) :
    sucO (tst E) ringGeometry s c ↔ locO ringWindow ringGeometry s c ∈ E (ringAt c).label :=
  ⟨fun h => h 0 Nat.one_pos, fun h _ _ => h⟩

/-- The hole of the ring meets K. -/
def Near (K : Set ℂ) (c : GridCode) : Prop := ∃ x ∈ K, x ∈ shellHole ringGeometry (ringAt c)

theorem near_dist {K : Set ℂ} {c : GridCode} (h : Near K c) : ∃ x ∈ K, dist x (ringAt c).center < (ringAt c).radius / 4 := by
  obtain ⟨x, hx, h1⟩ := h
  refine ⟨x, hx, ?_⟩
  have h2 : dist x (ringAt c).center < (1 / 2 - 1 / 4) * (ringAt c).radius := h1
  linarith

/-- The ball of 40 radii lies in W. -/
def Inside (W : Window) (c : GridCode) : Prop := Metric.closedBall (ringAt c).center (40 * (ringAt c).radius) ⊆ points W

theorem Inside.toIn {W : Window} {c : GridCode} (h : Inside W c) : In ringWindow W ringGeometry c := by
  have hr := radius_pos c
  have e : ringGeometry.outerCircle = 20 := rfl
  refine ⟨⟨(diff_aff _ _).differentiableOn, (inj_aff hr).injOn, fun y hy => h ?_⟩, ?_, ?_⟩
  · have hy' : 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 := hy
    have h9 := dist_aff_center (z := (ringAt c).center) hr y
    rw [Metric.mem_closedBall, h9]; nlinarith [hy'.2]
  · rw [e]; linarith
  · rw [e, show 2 * (20 * (ringAt c).radius) = 40 * (ringAt c).radius by ring]; exact h

/-- **Near K the selection reads only rings inside W.** -/
theorem sel_local {K : Set ℂ} {W : Window} {δ ρ : ℝ} (hW : Metric.thickening δ K ⊆ points W) (hρ : 49 * ρ < δ) {F F' : Finset GridCode}
    (h1 : ∀ c ∈ F, (ringAt c).radius ≤ ρ) (h2 : ∀ c ∈ F', (ringAt c).radius ≤ ρ) (h : ∀ c, Inside W c → (c ∈ F ↔ c ∈ F'))
    {q q' : ℂ → ℝ → ℝ} {suc suc' : GridCode → Prop}
    (hq : ∀ c, Inside W c → q (ringAt c).center (ringGeometry.outerCircle * (ringAt c).radius) =
      q' (ringAt c).center (ringGeometry.outerCircle * (ringAt c).radius))
    (hs : ∀ c, Inside W c → (suc c ↔ suc' c)) (k0 L : ℕ) (H : ℝ) :
    (sel ringGeometry k0 L H F q suc).filter (Near K) = (sel ringGeometry k0 L H F' q' suc').filter (Near K) := by
  have key : ∀ c, Near K c → (ringAt c).radius ≤ ρ → ∀ c', (ringAt c').radius ≤ ρ →
      (enlargedDisk ringGeometry (ringAt c') ∩ enlargedDisk ringGeometry (ringAt c)).Nonempty → Inside W c' := by
    rintro c hc hr c' hr' ⟨y, hy1, hy2⟩ z hz
    obtain ⟨x, hx, hxc⟩ := near_dist hc
    have a1 : dist y (ringAt c').center < 4 * (ringAt c').radius := hy1
    have a2 : dist y (ringAt c).center < 4 * (ringAt c).radius := hy2
    have a3 : dist z (ringAt c').center ≤ 40 * (ringAt c').radius := hz
    have b1 := dist_triangle4 z (ringAt c').center y x
    have b2 := dist_triangle y (ringAt c).center x
    rw [dist_comm (ringAt c').center y] at b1
    rw [dist_comm (ringAt c).center x] at b2
    have := radius_pos c
    exact hW (Metric.mem_thickening_iff.2 ⟨x, hx, by linarith⟩)
  have self : ∀ c, Near K c → (ringAt c).radius ≤ ρ → Inside W c := fun c hc hr =>
    key c hc hr c hr ⟨(ringAt c).center, by
      have := radius_pos c
      have h3 : dist (ringAt c).center (ringAt c).center < 4 * (ringAt c).radius := by rw [dist_self]; linarith
      exact ⟨h3, h3⟩⟩
  ext c
  simp only [Finset.mem_filter, sel]
  refine and_congr_left fun hc => ?_
  have cl : ∀ {G G' : Finset GridCode} {p p' : ℂ → ℝ → ℝ} {t t' : GridCode → Prop}, (∀ c ∈ G, (ringAt c).radius ≤ ρ) → (∀ c ∈ G', (ringAt c).radius ≤ ρ) →
      (∀ c, Inside W c → (c ∈ G ↔ c ∈ G')) →
      (∀ c, Inside W c → p (ringAt c).center (ringGeometry.outerCircle * (ringAt c).radius) =
        p' (ringAt c).center (ringGeometry.outerCircle * (ringAt c).radius)) → (∀ c, Inside W c → (t c ↔ t' c)) →
      (c ∈ G ∧ Aligned ringGeometry p H (ringAt c) ∧ t c ∧ ∀ c' ∈ G, (ringAt c').label = (ringAt c).label →
        c'.1 + k0 * L < c.1 → Aligned ringGeometry p H (ringAt c') →
          ¬ (enlargedDisk ringGeometry (ringAt c') ∩ enlargedDisk ringGeometry (ringAt c)).Nonempty) →
      (c ∈ G' ∧ Aligned ringGeometry p' H (ringAt c) ∧ t' c ∧ ∀ c' ∈ G', (ringAt c').label = (ringAt c).label →
        c'.1 + k0 * L < c.1 → Aligned ringGeometry p' H (ringAt c') →
          ¬ (enlargedDisk ringGeometry (ringAt c') ∩ enlargedDisk ringGeometry (ringAt c)).Nonempty) := by
    rintro G G' p p' t t' g1 g2 g3 g4 g5 ⟨a1, a2, a3, a4⟩
    have hi := self c hc (g1 c a1)
    refine ⟨(g3 c hi).1 a1, (aligned_congr (g4 c hi)).1 a2, (g5 c hi).1 a3, fun c' hc' b1 b2 b3 b4 => ?_⟩
    have hi' := key c hc (g1 c a1) c' (g2 c' hc') b4
    exact a4 c' ((g3 c' hi').2 hc') b1 b2 ((aligned_congr (g4 c' hi')).2 b3) b4
  exact ⟨cl h1 h2 h hq hs, cl h2 h1 (fun c hc => (h c hc).symm) (fun c hc => (hq c hc).symm) fun c hc => (hs c hc).symm⟩

variable {Rl : ℝ} (F : Fx Rl)

/-- The selection near K, read from the pair of a window. -/
def SK (K : Set ℂ) (E : ℤ → Set Pr) (N : ℕ) {W : Window} (p : LocalPair W) : Finset GridCode :=
  (F.SW (W := W) E N (lbl N) (p, 0)).filter (Near K)

theorem cnd_radius {N : ℕ} {G : Finset ℤ} {c : GridCode} (hc : c ∈ F.cnd N G) : (ringAt c).radius ≤ Real.exp (-(Real.log 2 / 9) * N) :=
  (Finset.mem_filter.1 hc).2.1

abbrev mm0 (q : ℕ) : ℕ := 4 * (q + 1)
abbrev M0 (L : ℕ) : ℕ := mult ringGeometry.enlargement ringGeometry.gridMesh L

/-- At one level few codes sit around a point. -/
theorem ring_few {N : ℕ} {G : Finset ℤ} {q : ℂ → ℝ → ℝ} {suc : GridCode → Prop} (l : ℕ) (x : ℂ) :
    ((sel ringGeometry F.k0 F.L (F.w / 4) (F.cnd N G) q suc).filter fun c => c.1 = l ∧ inAncestry ringGeometry x (ringAt c)).card ≤ mm0 F.q := by
  let r : ℝ := (2 : ℕ) ^ (-(l : ℤ))
  have hr : 0 < r := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t : ℤ × ℤ → ℝ := fun n =>
    -(q (((1 / 100 : ℝ) : ℂ) * (r : ℂ) * ((n.1 : ℂ) + (n.2 : ℂ) * Complex.I)) (20 * r) + 2 * Real.log r) / Real.log 2
  let D : Finset (ℤ × ℤ) := ints (x.re / (r / 100)) (1 / 2) ×ˢ ints (x.im / (r / 100)) (1 / 2)
  let T : Finset GridCode := D.biUnion fun n => (ints (t n) (F.q / 4)).image fun i => (l, n.1, n.2, i)
  have hT : T.card ≤ mm0 F.q := by
    have h1 : D.card ≤ 4 := by
      rw [Finset.card_product]
      have h2 : ∀ y : ℝ, (ints y (1 / 2)).card ≤ 2 := fun y => (card_ints _ _).trans (by norm_num)
      exact Nat.mul_le_mul (h2 _) (h2 _)
    have h3 : ∀ n ∈ D, ((ints (t n) (F.q / 4)).image fun i => ((l, n.1, n.2, i) : GridCode)).card ≤ F.q + 1 := fun n _ => by
      refine Finset.card_image_le.trans ((card_ints _ _).trans (Nat.succ_le_succ ?_))
      refine Nat.floor_le_of_le ?_
      have : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
      linarith
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ h3).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h1))
  refine (Finset.card_le_card fun c hc => ?_).trans hT
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hc
  have h4 := (Finset.mem_filter.1 h1).2.1
  obtain ⟨l', a, b, i⟩ := c
  obtain rfl : l' = l := h2
  have hs : ringAt (l', a, b, i) = ⟨((1 / 100 : ℝ) : ℂ) * (r : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I), r, i, l'⟩ := rfl
  change Aligned ringGeometry q (F.w / 4) (ringAt (l', a, b, i)) at h4
  change inAncestry ringGeometry x (ringAt (l', a, b, i)) at h3
  rw [hs] at h3 h4
  have e1 : (((1 / 100 : ℝ) : ℂ) * (r : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)).re = r / 100 * a := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, show ((a : ℂ) + (b : ℂ) * Complex.I).re = a by simp]; ring
  have e2 : (((1 / 100 : ℝ) : ℂ) * (r : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)).im = r / 100 * b := by
    rw [← Complex.ofReal_mul, Complex.im_ofReal_mul, show ((a : ℂ) + (b : ℂ) * Complex.I).im = b by simp]; ring
  have key : ∀ (y : ℝ) (n : ℤ), |y - r / 100 * n| ≤ 1 / 100 * r / 2 → n ∈ ints (y / (r / 100)) (1 / 2) := fun y n h => by
    rw [mem_ints]
    have h0 : 0 < r / 100 := by positivity
    have e : (n : ℝ) - y / (r / 100) = -((y - r / 100 * n) / (r / 100)) := by field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos h0, div_le_iff₀ h0]; linarith
  obtain ⟨h5, h6⟩ := h3
  rw [Complex.sub_re, e1] at h5; rw [Complex.sub_im, e2] at h6
  refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_product.2 ⟨key _ _ h5, key _ _ h6⟩, Finset.mem_image.2 ⟨i, ?_, rfl⟩⟩
  rw [mem_ints]
  have h7 := h4.2
  have e3 : (i : ℝ) - t (a, b) = (q (((1 / 100 : ℝ) : ℂ) * (r : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) (20 * r) + 2 * Real.log r +
      labelHeight 0 i) / Real.log 2 := by
    simp only [t, labelHeight]; field_simp; ring
  rw [e3, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  refine h7.trans (le_of_eq ?_)
  change F.q * Real.log 2 / 4 = _; ring

/-- What always holds. -/
theorem SK_isSel {K : Set ℂ} {E : ℤ → Set Pr} {N : ℕ} {W : Window} (p : LocalPair W) {β : ℝ}
    (h1 : ∀ x ∈ K, β * N ≤ (((SK F K E N p).filter fun c => inAncestry ringGeometry x (ringAt c) ∧ x ∈ shellHole ringGeometry (ringAt c)).card : ℝ))
    (h2 : (SK F K E N p).card ≤ 2 ^ (24 * N)) : IsSel K (M0 F.L) (mm0 F.q) N β (Real.log 2 / 9) (SK F K E N p) where
  lab c hc := by
    obtain ⟨h3, h4, h5, -⟩ := sel_basic c (Finset.mem_filter.1 hc).1
    exact ⟨h3, h4, h5⟩
  ovl i z := by
    refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.filter_subset _ _)))) ?_
    exact sel_overlap F.mesh.1 F.hk0 F.hM2 i z
  rng l x := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (ring_few F l x)
  sep c hc d hd hcd := by
    obtain ⟨j, -, n, -, i, -, rfl, -⟩ := mem_cand.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1
    obtain ⟨j', -, n', -, i', -, rfl, -⟩ := mem_cand.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
    have hj : j < j' := Nat.lt_of_mul_lt_mul_left (show F.k0 * j < F.k0 * j' from hcd)
    rw [ringAt, ringAt, cd_shell, cd_shell]
    change 32 * rr F.M j' ≤ rr F.M j
    have h3 := rr_anti F.hM2 (show j + 1 ≤ j' from hj)
    have h4 := F.e.hm; rw [F.hm] at h4
    rw [rr_succ] at h3
    have h5 := rr_pos F.hM2 j
    have h6 : 32 * (rr F.M j * (1 / (F.M : ℝ))) ≤ rr F.M j := by
      rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  cov := h1
  few := h2

end CriticalFK.P1601
