import CriticalFK.P302WeldDefs
import CriticalFK.P294Volume

/-!
# P302, welding without H1: the pieces near the points of a grid

`grid_sum`: the pieces near the grid points `ε k` which meet a compact set, all together. Grid points with the same residues modulo 11
have disjoint disks of radius `5 ε`; so 121 families of disjoint pieces are enough.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology CriticalFK.S45
open scoped ENNReal

namespace CriticalFK.P302

/-- The grid point. -/
def pt (ε : ℝ) (k : ℤ × ℤ) : ℂ := ⟨ε * k.1, ε * k.2⟩

/-- The cell of a point. -/
def cell (ε : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re / ε⌋, ⌊z.im / ε⌋)

theorem dist_cell {ε : ℝ} (hε : 0 < ε) (z : ℂ) : dist z (pt ε (cell ε z)) < 2 * ε := by
  have key : ∀ x : ℝ, |x - ε * ⌊x / ε⌋| ≤ ε := by
    intro x
    have h1 := Int.floor_le (x / ε)
    have h2 := Int.lt_floor_add_one (x / ε)
    rw [le_div_iff₀ hε] at h1
    rw [div_lt_iff₀ hε] at h2
    rw [abs_le]; constructor <;> nlinarith
  rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
  have h1 := sq_le_sq' (abs_le.1 (key z.re)).1 (abs_le.1 (key z.re)).2
  have h2 := sq_le_sq' (abs_le.1 (key z.im)).1 (abs_le.1 (key z.im)).2
  simp only [pt, cell, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_pos_of_pos hε]

theorem measurable_cell (ε : ℝ) : Measurable (cell ε) :=
  (Int.measurable_floor.comp (Complex.measurable_re.div_const ε)).prodMk
    (Int.measurable_floor.comp (Complex.measurable_im.div_const ε))

/-- Grid points with the same residues are far from each other. -/
theorem far {ε : ℝ} (hε : 0 < ε) {k l : ℤ × ℤ} (h : k ≠ l) (h1 : ((k.1 : ZMod 11), (k.2 : ZMod 11)) = ((l.1 : ZMod 11), (l.2 : ZMod 11))) :
    11 * ε ≤ dist (pt ε k) (pt ε l) := by
  have key : ∀ a b : ℤ, a ≠ b → (a : ZMod 11) = b → (11 : ℝ) ≤ |(a : ℝ) - b| := by
    intro a b hab he
    have h2 : (11 : ℤ) ∣ a - b := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub b a 11).1 he.symm
      exact_mod_cast this
    have h3 : (11 : ℤ) ≤ |a - b| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hab)) ((dvd_abs _ _).2 h2)
    exact_mod_cast h3
  simp only [Prod.mk.injEq] at h1
  rw [dist_eq_norm]
  by_cases h2 : k.1 = l.1
  · have h3 : k.2 ≠ l.2 := fun h3 => h (Prod.ext h2 h3)
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : (pt ε k - pt ε l).im = ε * ((k.2 : ℝ) - l.2) := by simp only [pt, Complex.sub_im]; ring
    rw [this, abs_mul, abs_of_pos hε]
    nlinarith [key _ _ h3 h1.2]
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : (pt ε k - pt ε l).re = ε * ((k.1 : ℝ) - l.1) := by simp only [pt, Complex.sub_re]; ring
    rw [this, abs_mul, abs_of_pos hε]
    nlinarith [key _ _ h2 h1.1]

/-- Finitely many pieces cover the part of `c` in the smaller disk. -/
theorem exists_cover {Ω c : Set ℂ} (h : Arcs Ω c) {x : ℂ} {r R : ℝ} (hrR : r < R) (hB : closedBall x R ⊆ Ω) :
    ∃ s : Finset (Set ℂ), (∀ e ∈ s, ∃ p ∈ c ∩ closedBall x r, e = piece c x R p) ∧ c ∩ closedBall x r ⊆ ⋃ e ∈ s, e := by
  classical
  have hb : ball x R ⊆ Ω := ball_subset_closedBall.trans hB
  have hK : IsCompact (c ∩ closedBall x r) := P292.compact_part h.closed (isCompact_closedBall x r)
    ((closedBall_subset_closedBall hrR.le).trans hB)
  choose V hV hVe using fun p => piece_open h (R := R) hb p
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover V fun p hp => (hV p).mem_nhds (by
    have h1 : p ∈ piece c x R p := mem_connectedComponentIn ⟨hp.1, closedBall_subset_ball hrR hp.2⟩
    rw [hVe p] at h1; exact h1.2)
  refine ⟨t.image (piece c x R), fun e he => ?_, fun q hq => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    exact ⟨p, ht p hp, rfl⟩
  · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hc hq)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hp, by rw [hVe p]; exact ⟨hq.1, hqp⟩⟩

/-- **All pieces near the grid points of a compact set.** -/
theorem grid_sum {Ω c : Set ℂ} {S : ℂ → ℂ} (h : Fit Ω c S) {K : Set ℂ} (hK : K ⊆ Ω) (hKc : IsCompact K) :
    ∃ p ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ 𝓔 : ℤ × ℤ → Finset (Set ℂ),
      (∀ z ∈ K, c ∩ ball z (2 * ε) ⊆ ⋃ e ∈ 𝓔 (cell ε z), e) ∧
      ∀ I : Finset (ℤ × ℤ), (∀ k ∈ I, ∃ z ∈ K, cell ε z = k) →
        ∑ k ∈ I, ∑ e ∈ 𝓔 k, ediam (S '' e) ≤ ENNReal.ofReal (C * ε ^ (1 - p)) := by
  classical
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := hKc.exists_cthickening_subset_open h.isOpen hK
  set K' := cthickening r₀ K with hK'
  have hK'c : IsCompact K' := hKc.cthickening
  obtain ⟨r, hr, hreach⟩ := P292.reach h.arcs hr₀Ω hK'c
  obtain ⟨p, hp, C, hC, hfam⟩ := family_sum h hr₀Ω hK'c
  refine ⟨p, hp, 121 * C, by positivity, ?_⟩
  filter_upwards [hfam, Ioo_mem_nhdsGT (lt_min hr (show 0 < r₀ / 7 by positivity))] with ε hfam hε
  have hε0 : 0 < ε := hε.1
  have hεr : ε < r := hε.2.trans_le (min_le_left _ _)
  have hεr₀ : 7 * ε < r₀ := by linarith [hε.2.trans_le (min_le_right r (r₀ / 7))]
  have hball : ∀ z ∈ K, closedBall (pt ε (cell ε z)) (5 * ε) ⊆ K' := fun z hz w hw =>
    mem_cthickening_of_dist_le w z r₀ K hz (by
      linarith [dist_triangle w (pt ε (cell ε z)) z, mem_closedBall.1 hw, dist_cell hε0 z, dist_comm z (pt ε (cell ε z))])
  have hex : ∀ k : ℤ × ℤ, ∃ s : Finset (Set ℂ), (∃ z ∈ K, cell ε z = k) →
      (∀ e ∈ s, ∃ q ∈ c ∩ closedBall (pt ε k) (4 * ε), e = piece c (pt ε k) (5 * ε) q) ∧
        c ∩ closedBall (pt ε k) (4 * ε) ⊆ ⋃ e ∈ s, e := by
    intro k
    by_cases hk : ∃ z ∈ K, cell ε z = k
    · obtain ⟨z, hz, rfl⟩ := hk
      obtain ⟨s, hs⟩ := exists_cover h.arcs (show 4 * ε < 5 * ε by linarith) ((hball z hz).trans hr₀Ω)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨∅, fun h => absurd h hk⟩
  choose 𝓔 h𝓔 using hex
  refine ⟨𝓔, fun z hz => ?_, fun I hI => ?_⟩
  · refine Subset.trans (inter_subset_inter_right _ fun w hw => ?_) (h𝓔 _ ⟨z, hz, rfl⟩).2
    exact mem_closedBall.2 (by linarith [dist_triangle w z (pt ε (cell ε z)), mem_ball.1 hw, dist_cell hε0 z])
  -- what a piece is
  have hprop : ∀ k ∈ I, ∀ e ∈ 𝓔 k, IsConnected e ∧ e ⊆ c ∩ K' ∧ ε / 2 ≤ diam e ∧ e ⊆ ball (pt ε k) (5 * ε) := by
    intro k hk e he
    obtain ⟨z, hz, rfl⟩ := hI k hk
    obtain ⟨q, hq, rfl⟩ := (h𝓔 _ ⟨z, hz, rfl⟩).1 e he
    have hqB : q ∈ c ∩ ball (pt ε (cell ε z)) (5 * ε) := ⟨hq.1, closedBall_subset_ball (by linarith) hq.2⟩
    have hsub := connectedComponentIn_subset (c ∩ ball (pt ε (cell ε z)) (5 * ε)) q
    have hbK : ball (pt ε (cell ε z)) (5 * ε) ⊆ K' := ball_subset_closedBall.trans (hball z hz)
    refine ⟨isConnected_connectedComponentIn_iff.2 hqB, fun x hx => ⟨(hsub hx).1, hbK (hsub hx).2⟩, ?_, fun x hx => (hsub hx).2⟩
    have h1 := piece_long h.arcs (hbK.trans hr₀Ω) hq.1 (half_pos hε0) (by linarith [mem_closedBall.1 hq.2])
      (fun h2 => hreach q ⟨hq.1, hbK hqB.2⟩ (h2.trans (ball_subset_ball (by linarith))))
    obtain ⟨w, hw, hwq⟩ := not_subset.1 h1
    refine (not_lt.1 hwq).trans (dist_le_diam_of_mem (isBounded_ball.subset fun x hx => (hsub hx).2) hw ?_)
    exact mem_connectedComponentIn hqB
  have hdisj : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → ((k.1 : ZMod 11), (k.2 : ZMod 11)) = ((l.1 : ZMod 11), (l.2 : ZMod 11)) →
      ∀ a ∈ 𝓔 k, ∀ b ∈ 𝓔 l, Disjoint a b := by
    intro k hk l hl hkl hc a ha b hb
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h1 := mem_ball.1 ((hprop k hk a ha).2.2.2 hx)
    have h2 := mem_ball.1 ((hprop l hl b hb).2.2.2 hy)
    linarith [far hε0 hkl hc, dist_triangle_left (pt ε k) (pt ε l) x]
  -- the classes
  set χ : ℤ × ℤ → ZMod 11 × ZMod 11 := fun k => ((k.1 : ZMod 11), (k.2 : ZMod 11)) with hχ
  have hclass : ∀ a : ZMod 11 × ZMod 11, ∑ k ∈ I.filter (fun k => χ k = a), ∑ e ∈ 𝓔 k, ediam (S '' e) ≤
      ENNReal.ofReal (C * ε ^ (1 - p)) := by
    intro a
    set J := I.filter (fun k => χ k = a) with hJ
    have hJI : ∀ k ∈ J, k ∈ I ∧ χ k = a := fun k hk => Finset.mem_filter.1 hk
    have hpd : (J : Set (ℤ × ℤ)).PairwiseDisjoint 𝓔 := by
      intro k hk l hl hkl
      obtain ⟨hk, hka⟩ := hJI k hk
      obtain ⟨hl, hla⟩ := hJI l hl
      refine Finset.disjoint_left.2 fun e he he' => ?_
      obtain ⟨x, hx⟩ := (hprop k hk e he).1.nonempty
      exact Set.disjoint_left.1 (hdisj k hk l hl hkl (hka.trans hla.symm) e he e he') hx hx
    rw [← Finset.sum_biUnion hpd]
    refine hfam _ (fun e he => ?_) ?_
    · obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.1 he
      obtain ⟨g1, g2, g3, g4⟩ := hprop k (hJI k hk).1 e hek
      exact ⟨g1, g2, g3, _, g4⟩
    · intro e he e' he' hee
      obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 he)
      obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 he')
      obtain ⟨hk, hka⟩ := hJI k hk
      obtain ⟨hl, hla⟩ := hJI l hl
      by_cases hkl : k = l
      · subst hkl
        obtain ⟨q, -, rfl⟩ := (h𝓔 _ (hI k hk)).1 e hek
        obtain ⟨q', -, rfl⟩ := (h𝓔 _ (hI k hk)).1 e' hel
        refine Set.disjoint_left.2 fun x hx hx' => hee ?_
        exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
      · exact hdisj k hk l hl hkl (hka.trans hla.symm) e hek e' hel
  calc ∑ k ∈ I, ∑ e ∈ 𝓔 k, ediam (S '' e)
      = ∑ a : ZMod 11 × ZMod 11, ∑ k ∈ I.filter (fun k => χ k = a), ∑ e ∈ 𝓔 k, ediam (S '' e) :=
        (Finset.sum_fiberwise I χ _).symm
    _ ≤ ∑ _a : ZMod 11 × ZMod 11, ENNReal.ofReal (C * ε ^ (1 - p)) := Finset.sum_le_sum fun a _ => hclass a
    _ = ENNReal.ofReal (121 * C * ε ^ (1 - p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 121)]
        norm_num

end CriticalFK.P302
