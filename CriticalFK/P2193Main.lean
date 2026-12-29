import CriticalFK.P2024Defs
import CriticalFK.P228Contour
import CriticalFK.P2012Pos
import CriticalFK.P472Links

/-! P2193: `Neighbour` for one branch with the properties `Fair`. Heights h shortly below the value before a negative jump: the last position Q h with this height before the window of the jump. If one of them lies strictly
inside a window, this is the window of the wanted positive disk. Otherwise all are tips, their times depend continuously on h (the trunk is an embedding), and a jump time is met: impossible. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2193
open S07 S09 P2012
open P2024 (shut Neighbour)

/-- What is used of one branch. -/
structure Fair (β : CriticalBranch) : Prop where
  lab : LabelInput β
  pol : Polarity (branchPath β)
  back : ∀ j, IsJump (branchPath β) j → ∀ u w : Occurrence (branchPath β), u.val.1 = j.2 → u.val.2 = contourBefore (branchPath β) j.2 j.1 → w.val.2 < u.val.2 → ¬ DirectLink (branchPath β) u w
  forth : ∀ j, IsJump (branchPath β) j → ∀ u w : Occurrence (branchPath β), u.val.1 = j.2 → u.val.2 = contourAfter (branchPath β) j.2 j.1 → u.val.2 < w.val.2 → ¬ DirectLink (branchPath β) u w
  matched : MatchedJumps β
  clock : IntrinsicClock (branchPath β)
  trunk : CompletedSimpleTrunk β
  jordan : JumpGeometry β
  rim : ∀ n d, β.exploration.offspring n = some d → ∀ q, d.image q ∈ shut d

/-- The last position with the height h. -/
theorem last {f : ℝ → ℝ} {x B h : ℝ} (hxB : x ≤ B) (hf : ContinuousOn f (Icc x B)) (h1 : f x < h) (h2 : h < f B) :
    ∃ q ∈ Ioo x B, f q = h ∧ ∀ y ∈ Ioc q B, h < f y := by
  have hK : IsCompact {r | r ∈ Icc x B ∧ f r ∈ Iic h} :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun _ hr => hr.1
  obtain ⟨r, ⟨hr, hrh⟩, hmax⟩ := hK.exists_isGreatest ⟨x, left_mem_Icc.2 hxB, h1.le⟩
  have key : ∀ y ∈ Ioc r B, h < f y := fun y hy => by
    by_contra hc
    exact absurd (hmax ⟨⟨hr.1.trans hy.1.le, hy.2⟩, not_lt.1 hc⟩) (not_le.2 hy.1)
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc hr.2 (hf.mono (Icc_subset_Icc_left hr.1)) ⟨hrh, h2.le⟩
  obtain rfl : c = r := le_antisymm (hmax ⟨⟨hr.1.trans hc.1, hc.2⟩, e.le⟩) hc.1
  exact ⟨c, ⟨lt_of_le_of_ne hr.1 fun k => by rw [k, e] at h1; exact lt_irrefl _ h1, lt_of_le_of_ne hr.2 fun k => by rw [← k, e] at h2; exact lt_irrefl _ h2⟩, e, key⟩

variable {β : CriticalBranch}

/-- The heights in a window are linear, with the sign of the jump. -/
theorem slope (hv : CornerRegular (branchPath β)) {a : Side} {T : ℝ≥0} (hj : IsJump (branchPath β) (T,a)) :
    ∃ k : ℝ, (0 < k ↔ 0 < sideJump (branchPath β) a T) ∧ (k < 0 ↔ sideJump (branchPath β) a T < 0) ∧
      ∀ y ∈ Icc (bef β a T) (aft β a T), ht β a y = sideLeft (branchPath β) a T + (y - bef β a T) * k := by
  have hd : 0 < aft β a T - bef β a T := sub_pos.2 (P228.before_lt_after hj)
  refine ⟨sideJump (branchPath β) a T / (aft β a T - bef β a T), div_pos_iff_of_pos_right hd, by rw [div_lt_iff₀ hd, zero_mul], fun y hy => ?_⟩
  set x := (y - bef β a T) / (aft β a T - bef β a T) with hx
  have e : y = (1 - x) * bef β a T + x * aft β a T := by rw [hx]; field_simp; ring
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hy.1]) hd.le, (div_le_one hd).2 (by linarith [hy.2])⟩
  have h1 := P228.height_param hv hj.2.1 hx' (a := a)
  rw [← e] at h1
  show contourHeight _ a y = _
  rw [h1, hx]; unfold sideJump; field_simp; ring

/-- A position in the open window is no copy of a tip. -/
theorem no_tip {a : Side} {T t : ℝ≥0} {r : ℝ} (h1 : bef β a T < r) (h2 : r < aft β a T) : ¬ Tip β t a r := fun h => by
  have h3 := P183.before_le_after (branchPath β) a t
  have e : T = t := P472.time_one h1.le h2.le (by rcases h.2 with k | k <;> rw [k]; exact h3) (by rcases h.2 with k | k <;> rw [k]; exact h3)
  subst e
  rcases h.2 with k | k <;> linarith

/-- The point of a position in the open window. -/
theorem window_point (F : Fair β) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : β.exploration.offspring n = some d) {a : Side} (ha : toBool a = d.side) {r : ℝ}
    (h1 : bef β a d.time < r) (h2 : r < aft β a d.time) : branchPoint β a r = d.image (ht β a r - P228.low (branchPath β) a d.time) := by
  obtain ⟨b, hb, hj, -, hp, hc⟩ := P228.jump_child F.matched hd
  obtain rfl : b = a := by cases a <;> cases b <;> first | rfl | exact absurd (hb.trans ha.symm) (by decide)
  obtain ⟨b1, -, b3⟩ := P228.aperture_bounds F.lab.1 hj
  have hr : r ∈ Icc 0 (en β b) := ⟨by linarith, by linarith⟩
  rw [P489.point_occ hr]
  exact P228.aperture_image F.lab.1 hj hp hc ⟨h1, h2⟩ hr

/-- A trunk point (or the target) which is the point of a position of positive height is a tip linked to this position. -/
theorem hit (F : Fair β) {a : Side} {q : ℝ} (hq : q ∈ Icc 0 (en β a)) (h0 : 0 < ht β a q) {t : ℝ≥0} (e : completedTrunk β t = branchPoint β a q) :
    ∃ x, Tip β t a x ∧ Lk β a x q := by
  rcases lt_or_ge (t : ℝ≥0∞) β.exploration.lifetime with hl | hl
  · have hT : Tip β t a (bef β a t) := ⟨hl, .inl rfl⟩
    have hm := tip_mem F.lab hT
    rw [completedTrunk_before β t hl, ← tip_pt F.lab hT] at e
    rcases meet F.lab F.pol ⟨by linarith, hm.2.le⟩ hq e with ⟨-, h⟩ | ⟨h, -⟩ | ⟨t', p, x, hp, hx, h1, h2⟩
    · exact ⟨_, hT, h⟩
    · exact absurd h (tip_pos F.lab hT).ne'
    · obtain rfl : t' = t := F.pol.1 a t' t ⟨⟨(a, p), h1.1⟩, ⟨(a, bef β a t), h1.2.1⟩, rfl, rfl, hp, hT, h1.link⟩
      exact ⟨x, hx, h2⟩
  · exfalso
    have hE : 1 < en β a := P142.one_lt_end F.lab.1
    have hm : en β a ∈ Icc 0 (en β a) := ⟨by linarith, le_rfl⟩
    have e1 : branchPoint β a (en β a) = β.parent.chart β.parent.target := by
      rw [P489.point_occ hm]; simp [occurrenceImage, not_le.2 hE]
    have z : ht β a (en β a) = 0 := P183.height_end F.lab.1 a
    rw [completedTrunk_after β t hl, ← e1] at e
    rcases meet F.lab F.pol hm hq e with ⟨-, h⟩ | ⟨-, h⟩ | ⟨t', p, x, hp, hx, h1, h2⟩
    · rw [← h.2.2.1, z] at h0; exact lt_irrefl _ h0
    · exact h0.ne' h
    · have := tip_pos F.lab hp
      rw [h1.2.2.1, z] at this; exact lt_irrefl _ this

/-- **The heights below a negative jump.** Q h is the last position with height h before the window, R h the position in the window. -/
structure Dip (β : CriticalBranch) (a : Side) (T : ℝ≥0) (x m l : ℝ) (Q R : ℝ → ℝ) : Prop where
  Q_mem : ∀ h ∈ Ioo m l, Q h ∈ Ioo x (bef β a T)
  Q_ht : ∀ h ∈ Ioo m l, ht β a (Q h) = h
  Q_up : ∀ h ∈ Ioo m l, ∀ y ∈ Ioc (Q h) (bef β a T), h < ht β a y
  R_mem : ∀ h ∈ Ioo m l, R h ∈ Ioo (bef β a T) (aft β a T)
  R_ht : ∀ h ∈ Ioo m l, ht β a (R h) = h
  R_up : ∀ h ∈ Ioo m l, ∀ y ∈ Ico (bef β a T) (R h), h < ht β a y
  R_down : ∀ h ∈ Ioo m l, ∀ y ∈ Ioc (R h) (aft β a T), ht β a y < h

theorem Dip.lk {a : Side} {T : ℝ≥0} {x m l : ℝ} {Q R : ℝ → ℝ} (D : Dip β a T x m l Q R) (hx : 0 ≤ x) (hA : aft β a T ≤ en β a) {h : ℝ} (hh : h ∈ Ioo m l) : Lk β a (Q h) (R h) := by
  have h1 := D.Q_mem h hh
  have h2 := D.R_mem h hh
  refine ⟨⟨by linarith [h1.1], by linarith [h1.2, h2.1, h2.2]⟩, ⟨by linarith [h1.1, h1.2, h2.1], by linarith [h2.2]⟩, (D.Q_ht h hh).trans (D.R_ht h hh).symm, fun y hy => ?_⟩
  rw [min_eq_left (by linarith [h1.2, h2.1]), max_eq_right (by linarith [h1.2, h2.1])] at hy
  rw [D.Q_ht h hh]
  rcases hy.1.eq_or_lt with e | h3
  · rw [← e, D.Q_ht h hh]
  rcases le_or_gt y (bef β a T) with h4 | h4
  · exact (D.Q_up h hh y ⟨h3, h4⟩).le
  rcases hy.2.eq_or_lt with e | h5
  · rw [e, D.R_ht h hh]
  · exact (D.R_up h hh y ⟨h4.le, h5⟩).le

/-- There are dips shortly before a negative jump. -/
theorem exists_dip (F : Fair β) {a : Side} {T s : ℝ≥0} (hj : IsJump (branchPath β) (T,a)) (hn : sideJump (branchPath β) a T < 0) (hs : s < T) :
    ∃ x m Q R, aft β a s ≤ x ∧ sidePath (branchPath β) a T ≤ m ∧ m < sideLeft (branchPath β) a T ∧ Dip β a T x m (sideLeft (branchPath β) a T) Q R := by
  have hv := F.lab.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv hj
  have tip := P142.height_tips (a := a) hv hj.2.1
  have eB : ht β a (bef β a T) = sideLeft (branchPath β) a T := tip.1
  have eA : ht β a (aft β a T) = sidePath (branchPath β) a T := tip.2
  have hP : aft β a s < bef β a T := P183.after_lt_before _ a hs
  have hP1 : 1 ≤ aft β a s := (P472.before_one s).trans (P183.before_le_after _ a s)
  have hc := ht_cont F.lab a
  have hl : 0 < sideLeft (branchPath β) a T := hv.2.2.2.2.1 a T hj.1 hj.2.1
  have hlt : sidePath (branchPath β) a T < sideLeft (branchPath β) a T := by unfold sideJump at hn; linarith
  obtain ⟨x, hx, hxl⟩ : ∃ x ∈ Icc (aft β a s) (bef β a T), ht β a x < sideLeft (branchPath β) a T := by
    by_contra k
    push Not at k
    obtain ⟨w, hw, e, hw'⟩ := P183.exists_last_hit (f := ht β a) (w := 0) (v := aft β a s) (h := sideLeft (branchPath β) a T) (by linarith)
      (hc.mono (Icc_subset_Icc le_rfl (by linarith))) ((P183.height_zero _ a).trans_le hl.le) (k _ ⟨le_rfl, hP.le⟩)
    have hwB : w < bef β a T := hw.2.trans_lt hP
    refine F.back _ hj ⟨(a, bef β a T), by linarith, by linarith⟩ ⟨(a, w), hw.1, by linarith⟩ rfl rfl hwB ⟨rfl, eB.trans e.symm, fun y hy => ?_⟩
    change y ∈ Icc (min (bef β a T) w) (max (bef β a T) w) at hy
    rw [min_eq_right hwB.le, max_eq_left hwB.le] at hy
    show ht β a (bef β a T) ≤ ht β a y
    rw [eB]
    rcases le_total y (aft β a s) with h | h
    · exact hw' y ⟨hy.1, h⟩
    · exact k y ⟨h, hy.2⟩
  obtain ⟨c, -, hc1, hc2⟩ := slope hv hj
  have hc0 := hc1.2 hn
  have hAe := hc2 _ ⟨b2.le, le_rfl⟩
  rw [eA] at hAe
  have key : ∀ h ∈ Ioo (max (ht β a x) (sidePath (branchPath β) a T)) (sideLeft (branchPath β) a T), ∃ q r, (q ∈ Ioo x (bef β a T) ∧ ht β a q = h ∧ ∀ y ∈ Ioc q (bef β a T), h < ht β a y) ∧
      r ∈ Ioo (bef β a T) (aft β a T) ∧ ht β a r = h ∧ (∀ y ∈ Ico (bef β a T) r, h < ht β a y) ∧ ∀ y ∈ Ioc r (aft β a T), ht β a y < h := fun h hh => by
    obtain ⟨g1, g2⟩ := max_lt_iff.1 hh.1
    obtain ⟨q, hq⟩ := last hx.2 (hc.mono (Icc_subset_Icc (by linarith [hx.1]) (by linarith))) g1 (hh.2.trans_eq eB.symm)
    have er : (bef β a T + (h - sideLeft (branchPath β) a T) / c - bef β a T) * c = h - sideLeft (branchPath β) a T := by
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hc0.ne]
    have r1 : bef β a T < bef β a T + (h - sideLeft (branchPath β) a T) / c := by
      have : 0 < (h - sideLeft (branchPath β) a T) / c := div_pos_of_neg_of_neg (by linarith [hh.2]) hc0
      linarith
    have r2 : bef β a T + (h - sideLeft (branchPath β) a T) / c < aft β a T := by
      by_contra k
      nlinarith [not_lt.1 k]
    set r := bef β a T + (h - sideLeft (branchPath β) a T) / c
    refine ⟨q, r, hq, ⟨r1, r2⟩, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rw [hc2 r ⟨r1.le, r2.le⟩]; linarith
    · rw [hc2 y ⟨hy.1, (hy.2.trans r2).le⟩]; nlinarith [hy.2]
    · rw [hc2 y ⟨(r1.trans hy.1).le, hy.2⟩]; nlinarith [hy.1]
  choose! Q R hQ hR using key
  exact ⟨x, _, Q, R, hx.1, le_max_right _ _, max_lt hxl hlt, ⟨fun h hh => (hQ h hh).1, fun h hh => (hQ h hh).2.1, fun h hh => (hQ h hh).2.2, fun h hh => (hR h hh).1, fun h hh => (hR h hh).2.1,
    fun h hh => (hR h hh).2.2.1, fun h hh => (hR h hh).2.2.2⟩⟩

/-- **One last position lies strictly inside a window.** -/
theorem exists_inside (F : Fair β) {n : ℕ} {d : S05.PinchDisk S05.D} (hd : β.exploration.offspring n = some d) {a : Side} (ha : toBool a = d.side) (hj : IsJump (branchPath β) (d.time,a))
    {x m l : ℝ} {Q R : ℝ → ℝ} (hx : 1 ≤ x) (hm : sidePath (branchPath β) a d.time ≤ m) (hml : m < l) (hl : l = sideLeft (branchPath β) a d.time) (hper : d.perimeter = |sideJump (branchPath β) a d.time|)
    (D : Dip β a d.time x m l Q R) :
    ∃ h ∈ Ioo m l, ∃ g : ℝ≥0, bef β a g < Q h ∧ Q h < aft β a g := by
  by_contra H
  push Not at H
  have hv := F.lab.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv hj
  have hlow : P228.low (branchPath β) a d.time = sidePath (branchPath β) a d.time := min_eq_right (by linarith)
  have key : ∀ h ∈ Ioo m l, ∃ t : ℝ≥0, Tip β t a (Q h) := fun h hh => by
    have h1 := D.Q_mem h hh
    obtain ⟨t, ht, k1, k2⟩ := P472.time_of hv (a := a) (r := Q h) (by linarith [h1.1]) (h1.2.trans (b2.trans b3))
    refine ⟨t, ht, ?_⟩
    rcases k1.eq_or_lt with e | k
    · exact .inl e.symm
    · exact .inr (le_antisymm k2 (H h hh t k))
  choose! t hTp using key
  -- the trunk at the time t h runs along the rim of d
  have hpt : ∀ h ∈ Ioo m l, completedTrunk β (t h) = d.image (h - sidePath (branchPath β) a d.time) := fun h hh => by
    have h2 := D.R_mem h hh
    rw [completedTrunk_before β _ (hTp h hh).1, ← tip_pt F.lab (hTp h hh), (D.lk (by linarith) b3.le hh).pt F.lab, window_point F hd ha h2.1 h2.2, D.R_ht h hh, hlow]
  obtain ⟨-, hJc, -, hJi⟩ := (F.jordan n d hd).1
  have hP : d.perimeter = l - sidePath (branchPath β) a d.time := by
    rw [hper, abs_of_nonpos (by unfold sideJump; linarith), hl]; unfold sideJump; ring
  obtain ⟨h1, k1, k2⟩ := exists_between hml
  obtain ⟨h2, k3, k4⟩ := exists_between k2
  have sub : Icc h1 h2 ⊆ Ioo m l := fun h hh => ⟨k1.trans_le hh.1, hh.2.trans_lt k4⟩
  have m1 : h1 ∈ Icc h1 h2 := ⟨le_rfl, k3.le⟩
  have m2 : h2 ∈ Icc h1 h2 := ⟨k3.le, le_rfl⟩
  have hK : ∀ h ∈ Ioo m l, t h ∈ Icc 0 β.exploration.lifetime.toNNReal := fun h hh => ⟨zero_le, ((P142.lt_life hv).1 (hTp h hh).1).le⟩
  -- the time is continuous
  have cont : Continuous fun h : Icc h1 h2 => t h := by
    let K := Icc (0 : ℝ≥0) β.exploration.lifetime.toNNReal
    let c : K → ℂ := fun u => completedTrunk β u
    have hc : IsClosedEmbedding c := (continuousOn_iff_continuous_domRestrict.1 F.trunk.1).isClosedEmbedding fun u w e => Subtype.ext (F.trunk.2 u.2 w.2 e)
    let T : Icc h1 h2 → K := fun h => ⟨t h, hK h (sub h.2)⟩
    have hT : Continuous T := by
      rw [hc.isInducing.continuous_iff]
      have : c ∘ T = fun h : Icc h1 h2 => d.image (h - sidePath (branchPath β) a d.time) := funext fun h => hpt h (sub h.2)
      rw [this]
      refine hJc.comp_continuous (by fun_prop) fun h => ?_
      have := sub h.2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    exact continuous_subtype_val.comp hT
  have hne : t h1 ≠ t h2 := fun e => by
    have e1 := (hpt h1 (sub m1)).symm.trans ((congrArg _ e).trans (hpt h2 (sub m2)))
    have c1 : h1 - sidePath (branchPath β) a d.time ∈ Ico 0 d.perimeter := ⟨by linarith, by linarith⟩
    have c2 : h2 - sidePath (branchPath β) a d.time ∈ Ico 0 d.perimeter := ⟨by linarith, by linarith⟩
    have := hJi c1 c2 e1
    linarith
  have : PreconnectedSpace (Icc h1 h2) := Subtype.preconnectedSpace isPreconnected_Icc
  -- a jump time is met
  obtain ⟨g, hg, h, hh, e⟩ : ∃ g, IsJump (branchPath β) (g,a) ∧ ∃ h ∈ Ioo m l, t h = g := by
    rcases lt_or_gt_of_ne hne with k | k
    · obtain ⟨g, hg, hg'⟩ := P472.jumps_dense F.clock a k (hTp h2 (sub m2)).1
      obtain ⟨h, e⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨⟨h1, m1⟩, hg.1.le⟩ ⟨⟨h2, m2⟩, hg.2.le⟩
      exact ⟨g, hg', h, sub h.2, e⟩
    · obtain ⟨g, hg, hg'⟩ := P472.jumps_dense F.clock a k (hTp h1 (sub m1)).1
      obtain ⟨h, e⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨⟨h2, m2⟩, hg.1.le⟩ ⟨⟨h1, m1⟩, hg.2.le⟩
      exact ⟨g, hg', h, sub h.2, e⟩
  have hT := hTp h hh
  rw [e] at hT
  have q1 := D.Q_mem h hh
  have hba : bef β a g < aft β a g := P228.before_lt_after hg
  rcases hT.2 with k | k
  · -- the position is the copy before the jump: slightly higher levels end inside the window
    have hgT : g < d.time := by
      by_contra c
      have c1 : bef β a d.time ≤ bef β a g := by
        rcases (not_lt.1 c).eq_or_lt with c | c
        · rw [c]
        · exact (P183.before_le_after _ a _).trans (P183.after_lt_before _ a c).le
      rw [← k] at c1; linarith [q1.2]
    have hAB : aft β a g < bef β a d.time := P183.after_lt_before _ a hgT
    have hsb : Icc (aft β a g) (bef β a d.time) ⊆ Icc 0 (en β a) := fun y hy => ⟨by linarith [q1.1, hy.1], by linarith [hy.2]⟩
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hAB.le) ((ht_cont F.lab a).mono hsb)
    have hy1 : h < ht β a y := D.Q_up h hh y ⟨by rw [k]; linarith [hy.1], hy.2⟩
    obtain ⟨h', w1, w2⟩ := exists_between (lt_min hy1 hh.2)
    have hh' : h' ∈ Ioo m l := ⟨hh.1.trans w1, w2.trans_le (min_le_right _ _)⟩
    have q2 := D.Q_mem h' hh'
    refine absurd (H h' hh' g ?_) (not_le.2 ?_)
    · rw [← k]
      by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · have := D.Q_ht h' hh'; rw [c, D.Q_ht h hh] at this; linarith
      · have := D.Q_up h' hh' (Q h) ⟨c, q1.2.le⟩; rw [D.Q_ht h hh] at this; linarith
    · by_contra c
      have c1 : ht β a y ≤ ht β a (Q h') := hmin ⟨not_lt.1 c, q2.2.le⟩
      rw [D.Q_ht h' hh'] at c1
      linarith [min_le_left (ht β a y) l]
  · have L := D.lk (by linarith) b3.le hh
    exact F.forth _ hg ⟨(a, Q h), L.1⟩ ⟨(a, R h), L.2.1⟩ rfl k (q1.2.trans (D.R_mem h hh).1) L.link

/-- **Neighbours in one branch.** -/
theorem Fair.neighbour (F : Fair β) : Neighbour β := by
  intro n d hd hneg s hs
  have hv := F.lab.1
  obtain ⟨a, ha, hj, hper, hp, -⟩ := P228.jump_child F.matched hd
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv hj
  have hn : sideJump (branchPath β) a d.time < 0 := lt_of_le_of_ne (not_lt.1 fun h => by rw [hp.2 h] at hneg; exact absurd hneg (by simp)) hj.2.2
  obtain ⟨x, m, Q, R, hx, hm, hml, D⟩ := exists_dip F hj hn hs
  have hx1 : 1 ≤ x := ((P472.before_one s).trans (P183.before_le_after _ a s)).trans hx
  obtain ⟨h, hh, g, g1, g2⟩ := exists_inside F hd ha hj hx1 hm hml rfl hper D
  have q1 := D.Q_mem h hh
  have r1 := D.R_mem h hh
  have L := D.lk (by linarith) b3.le hh
  have hg : IsJump (branchPath β) (g,a) := P143.jump_of_lt (g1.trans g2)
  have hsg : s < g := by
    by_contra c
    have c1 : aft β a g ≤ aft β a s := by
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c]
      · exact (P183.after_lt_before _ a c).le.trans (P183.before_le_after _ a _)
    linarith [q1.1]
  have hgT : g < d.time := by
    by_contra c
    have c1 : bef β a d.time ≤ bef β a g := by
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c]
      · exact (P183.before_le_after _ a _).trans (P183.after_lt_before _ a c).le
    linarith [q1.2]
  have hAB : aft β a g < bef β a d.time := P183.after_lt_before _ a hgT
  obtain ⟨c, hc1, -, hc2⟩ := slope hv hg
  have eQ := hc2 (Q h) ⟨g1.le, g2.le⟩
  have hc0 : 0 < c := by
    have e1 := D.Q_up h hh (aft β a g) ⟨g2, hAB.le⟩
    rw [hc2 _ ⟨(g1.trans g2).le, le_rfl⟩] at e1
    rw [D.Q_ht h hh] at eQ
    by_contra k
    nlinarith [not_lt.1 k]
  obtain ⟨n', ⟨d', hd', ht', hs'⟩, -⟩ := F.matched.2 _ hg
  change d'.time = g at ht'
  change d'.side = toBool a at hs'
  subst ht'
  obtain ⟨a', ha', -, -, hp', -⟩ := P228.jump_child F.matched hd'
  obtain rfl : a' = a := by cases a <;> cases a' <;> first | rfl | exact absurd (ha'.trans hs') (by decide)
  refine ⟨n', d', hd', hp'.2 (hc1.1 hc0), hs'.trans ha, hsg, hgT, fun hsub => ?_⟩
  have z1 : branchPoint β a' (Q h) ∈ shut d := by
    rw [L.pt F.lab, window_point F hd ha r1.1 r1.2]; exact F.rim n d hd _
  have z2 : branchPoint β a' (Q h) ∈ shut d' := by
    rw [window_point F hd' ha' g1 g2]; exact F.rim n' d' hd' _
  obtain ⟨t, -, e⟩ := hsub ⟨z1, z2⟩
  have hpos : 0 < ht β a' (Q h) := by
    rw [D.Q_ht h hh]; exact (P142.sidePath_pos hv hj.2.1).trans_le (hm.trans hh.1.le)
  obtain ⟨y, hy, hyL⟩ := hit F L.1 hpos e
  have ey : ht β a' y = h := hyL.2.2.1.trans (D.Q_ht h hh)
  have hyR := hyL.trans L
  rcases lt_trichotomy y (Q h) with k | k | k
  · obtain ⟨w, w1, w2⟩ := exists_between (max_lt k g1)
    have h3 := hyL.2.2.2 w ⟨by rw [min_eq_left k.le]; exact (le_max_left _ _).trans w1.le, by rw [max_eq_right k.le]; exact w2.le⟩
    rw [ey, hc2 w ⟨(le_max_right _ _).trans w1.le, (w2.trans g2).le⟩] at h3
    rw [D.Q_ht h hh] at eQ
    nlinarith
  · rw [k] at hy; exact no_tip g1 g2 hy
  · rcases le_or_gt y (bef β a' d.time) with k2 | k2
    · have := D.Q_up h hh y ⟨k, k2⟩; linarith
    rcases lt_trichotomy y (R h) with k3 | k3 | k3
    · have := D.R_up h hh y ⟨k2.le, k3⟩; linarith
    · rw [k3] at hy; exact no_tip r1.1 r1.2 hy
    · obtain ⟨w, w1, w2⟩ := exists_between (lt_min k3 r1.2)
      have h3 := hyR.2.2.2 w ⟨by rw [min_eq_right k3.le]; exact w1.le, by rw [max_eq_left k3.le]; exact w2.le.trans (min_le_left _ _)⟩
      have := D.R_down h hh w ⟨w1, w2.le.trans (min_le_right _ _)⟩
      linarith

end CriticalFK.P2193
