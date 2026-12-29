import CriticalFK.P2012Join

/-! P2012: the open side is joined to one place through the whole window (`Setting.steady`), and every place of the window off the far set is
joined to it (`Setting.reach`, `Setting.joined`); then by a compact connected set (`compact_join`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

variable {X : S48.StepData} {t₁ t₂ : ℝ≥0} {lo hi : Side → ℝ} {Z : Set ℂ}

/-- The times of the window. -/
def Tm (X : S48.StepData) (t₁ t₂ : ℝ≥0) : Set ℝ≥0 := {t | t₁ < t ∧ t < t₂ ∧ (t : ℝ≥0∞) < (branchPath X.branch).1}

theorem tm_conn : IsPreconnected (Tm X t₁ t₂) :=
  by
  have : (Tm X t₁ t₂).OrdConnected := ⟨fun x hx y hy z hz =>
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1, lt_of_le_of_lt (by exact_mod_cast hz.2) hy.2.2⟩⟩
  exact this.isPreconnected

variable (S : Setting X t₁ t₂ lo hi Z)
include S

theorem Setting.steady {t s : ℝ≥0} (ht : t ∈ Tm X t₁ t₂) (hs : s ∈ Tm X t₁ t₂) (y : ℂ) :
    St X lo hi Z y t ↔ St X lo hi Z y s := by
  refine tm_conn.induction₂ (fun t s => St X lo hi Z y t ↔ St X lo hi Z y s) (fun t ht => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) ht hs
  obtain ⟨a, hA⟩ := S.win.side S.lab S.pol ht.1 ht.2.1 ht.2.2
  have key : ∀ s ∈ Tm X t₁ t₂, All X.branch lo hi a s → (Al X lo hi Z a (aft X.branch a t) y ↔ Al X lo hi Z a (aft X.branch a s) y) →
      (St X lo hi Z y t ↔ St X lo hi Z y s) := fun s hs hAs h => by
    constructor
    · intro h1; exact ⟨a, hAs, h.1 (S.any ht.1 ht.2.1 ht.2.2 h1 hA)⟩
    · intro h1; exact ⟨a, hA, h.2 (S.any hs.1 hs.2.1 hs.2.2 h1 hAs)⟩
  have h1 := S.st_left hA.1
  have h2 := S.st_right ht.2.2 hA.2
  rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
  filter_upwards [h1, h2] with s k1 k2 hs
  rcases lt_trichotomy s t with g | g | g
  · obtain ⟨k3, k4⟩ := k1 g
    exact key s hs k3 ((S.copies ht.2.2 hA y).symm.trans (k4 y))
  · subst g; exact Iff.rfl
  · obtain ⟨k3, k4⟩ := k2 g
    exact key s hs k3 (k4 y)

/-- A point on the rim of the piece of a jump is joined through the piece to every other one. -/
theorem Setting.cross {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) (h1 : t₁ < c.time) (h2 : c.time < t₂)
    {a : Side} (hJ : P489.IsJ X.branch c a) {r s : ℝ} (hr : r ∈ Icc (bef X.branch a c.time) (aft X.branch a c.time))
    (hs : s ∈ Icc (bef X.branch a c.time) (aft X.branch a c.time)) (hrZ : branchPoint X.branch a r ∉ Z) (hsZ : branchPoint X.branch a s ∉ Z) :
    Con (Vac Z) (branchPoint X.branch a r) (branchPoint X.branch a s) := by
  have hb := S.lab
  have hjb := P228.aperture_bounds hb.1 hJ.jump
  have hm : MapsTo (X.map j) (Metric.ball 0 1) (Metric.ball 0 1) := (S.geo.2.2.2.2.2.2.2.2.2.1 j c hc).2.1
  have rim : ∀ r ∈ Icc (bef X.branch a c.time) (aft X.branch a c.time), branchPoint X.branch a r ∈ closure (X.map j '' Metric.ball 0 1) := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := P489.crd_surj hb hJ hr
    have hp := hJ.jordan.1
    have h3 : branchPoint X.branch a (P489.crd X.branch a c.time s) ∈ X.map j '' Metric.sphere 0 1 := by
      rw [P489.aperture_point hb hJ hs, S.rims j c hc]
      refine mem_image_of_mem _ ?_
      split_ifs <;> constructor <;> nlinarith [hs.1, hs.2]
    have h4 : ContinuousOn (X.map j) (closure (Metric.ball 0 1)) := by
      rw [closure_ball _ one_ne_zero]; exact P1491.ext_cont (X.shut j)
    refine h4.image_closure (image_mono ?_ h3)
    rw [closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall
  have hball : IsPreconnected (X.map j '' Metric.ball 0 1) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image _ ((P1491.ext_cont (X.shut j)).mono Metric.ball_subset_closedBall)
  refine ⟨X.map j '' Metric.ball 0 1 ∪ {branchPoint X.branch a r, branchPoint X.branch a s}, ?_, ?_, .inr (.inl rfl), .inr (.inr rfl)⟩
  · rintro x (hx | rfl | rfl)
    · refine ⟨?_, fun hZ => (S.avoid.ball j c hc h1 h2).le_bot ⟨hx, hZ⟩⟩
      obtain ⟨u, hu, rfl⟩ := hx
      exact Metric.ball_subset_closedBall (hm hu)
    · exact ⟨S.inside a r ⟨by linarith [hr.1, hjb.1], hr.2.trans hjb.2.2.le⟩, hrZ⟩
    · exact ⟨S.inside a s ⟨by linarith [hs.1, hjb.1], hs.2.trans hjb.2.2.le⟩, hsZ⟩
  · refine hball.subset_closure subset_union_left (union_subset subset_closure ?_)
    rintro x (rfl | rfl)
    exacts [rim r hr, rim s hs]

/-- **Every place of the window off the far set is joined to the open side.** -/
theorem Setting.reach {a : Side} {r : ℝ} (h1 : lo a < r) (h2 : r < hi a) (hZ : branchPoint X.branch a r ∉ Z) :
    ∀ s ∈ Tm X t₁ t₂, St X lo hi Z (branchPoint X.branch a r) s := by
  have hb := S.lab
  obtain ⟨t, k1, k2, k3, k4, k5⟩ := S.win.time hb h1 h2
  have htm : t ∈ Tm X t₁ t₂ := ⟨k1, k2, k3⟩
  suffices h : ∃ s ∈ Tm X t₁ t₂, St X lo hi Z (branchPoint X.branch a r) s by
    obtain ⟨s, hs, h⟩ := h
    intro s' hs'
    exact (S.steady hs hs' _).1 h
  by_cases htip : Tip X.branch t a r
  · obtain ⟨b, hB⟩ := S.win.side hb S.pol k1 k2 k3
    have tp : Tip X.branch t b (aft X.branch b t) := ⟨k3, .inr rfl⟩
    have e := (tip_pt hb htip).trans (tip_pt hb tp).symm
    exact ⟨t, htm, b, hB, e ▸ S.top hB.2 (e ▸ hZ)⟩
  -- inside an aperture
  have g1 : bef X.branch a t < r := lt_of_le_of_ne k4 fun h => htip ⟨k3, .inl h.symm⟩
  have g2 : r < aft X.branch a t := lt_of_le_of_ne k5 fun h => htip ⟨k3, .inr h⟩
  have hjump := P184.isJump_of_duration (g1.trans g2)
  obtain ⟨n, c, hc, rfl, c2⟩ := P489.exists_piece (T := tree X) (ω := none) S.geo hjump
  obtain ⟨a', -, hJ⟩ := P489.exists_isJ (T := tree X) (ω := none) S.geo hc
  obtain rfl : a' = a := by
    have := hJ.side.trans c2
    cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
  change P489.IsJ X.branch c a' at hJ
  change X.piece n = some c at hc
  have c0 := P228.height_param hb.1 (a := a') k3 (r := 0) ⟨le_rfl, zero_le_one⟩
  have c1 := P228.height_param hb.1 (a := a') k3 (r := 1) ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at c0 c1
  have hne : ht X.branch a' (bef X.branch a' c.time) ≠ ht X.branch a' (aft X.branch a' c.time) := by
    unfold ht bef aft; rw [c0, c1]
    have := hjump.2.2
    unfold sideJump at this
    exact fun h => this (sub_eq_zero.2 h.symm)
  have tb : Tip X.branch c.time a' (bef X.branch a' c.time) := ⟨k3, .inl rfl⟩
  have ta : Tip X.branch c.time a' (aft X.branch a' c.time) := ⟨k3, .inr rfl⟩
  have some_enc : Enc X.branch lo hi a' (bef X.branch a' c.time) ∨ Enc X.branch lo hi a' (aft X.branch a' c.time) := by
    by_contra hcon
    rw [not_or] at hcon
    exact hne (S.win.one hb S.pol k1 k2 tb ta hcon.1 hcon.2).2.2.2.1
  have hap := fun q hq => S.aper (a := a') k3 (r := q) hq
  have hbd := S.win.bounds hb a'
  have hlb := ((S.win.tip hb tb).2 ⟨k1, k2⟩)
  have hla := ((S.win.tip hb ta).2 ⟨k1, k2⟩)
  have hrm : r ∈ Icc (bef X.branch a' c.time) (aft X.branch a' c.time) := ⟨k4, k5⟩
  rcases lt_or_gt_of_ne hne with g | g
  · -- a positive jump: the copy after it is enclosed
    have hE : Enc X.branch lo hi a' (aft X.branch a' c.time) := by
      rcases some_enc with ⟨⟨d, hd, e1⟩, d', hd', e2⟩ | h
      · refine ⟨⟨d, ⟨hd.1, hd.2.trans (g1.trans g2).le⟩, e1.trans g⟩, d', ⟨?_, hd'.2⟩, e2.trans g⟩
        by_contra hcon
        have := hap d' ⟨hd'.1, (not_le.1 hcon).le⟩
        rw [min_eq_left g.le] at this; linarith
      · exact h
    obtain ⟨h, H, hh⟩ := hE.low g
    obtain ⟨h0, hp, q, hq, e, e1, e2, hg⟩ := H.good S.win hb
    have hq' : bef X.branch a' c.time ≤ q := by
      by_contra hcon
      have := e2 _ ⟨(not_le.1 hcon).le, (g1.trans g2).le⟩
      linarith
    have hAl : Al X lo hi Z a' (aft X.branch a' c.time) (branchPoint X.branch a' r) :=
      ⟨h, H, e ▸ S.cross hc k1 k2 hJ ⟨hq', hq.2⟩ hrm (S.avoid.good a' q ⟨hq.1, hq.2.trans hp.2⟩ hg) hZ⟩
    have hT : ∀ᶠ s in 𝓝[>] c.time, s ∈ Tm X t₁ t₂ := by
      obtain ⟨s₀, q1, q2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 k3
      have q1 : c.time < s₀ := by exact_mod_cast q1
      filter_upwards [Ioo_mem_nhdsGT (lt_min k2 q1)] with s hs
      exact ⟨k1.trans hs.1, hs.2.trans_le (min_le_left _ _), lt_of_le_of_lt (by exact_mod_cast (hs.2.trans_le (min_le_right _ _)).le) q2⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((S.st_right k3 hE).and hT).exists
    exact ⟨s, hs3, a', hs1, (hs2 _).1 hAl⟩
  · -- a negative jump: the copy before it is enclosed
    have hE : Enc X.branch lo hi a' (bef X.branch a' c.time) := by
      rcases some_enc with h | ⟨⟨d, hd, e1⟩, d', hd', e2⟩
      · exact h
      · refine ⟨⟨d, ⟨hd.1, ?_⟩, e1.trans g⟩, d', ⟨(g1.trans g2).le.trans hd'.1, hd'.2⟩, e2.trans g⟩
        by_contra hcon
        have := hap d ⟨(not_le.1 hcon).le, hd.2⟩
        rw [min_eq_right g.le] at this; linarith
    obtain ⟨h, H, hh⟩ := hE.low g
    obtain ⟨h0, hp, q, hq, e, e1, e2, hg⟩ := H.good S.win hb
    obtain ⟨q', hq', e3, e4⟩ := P184.exists_first_hit (f := ht X.branch a') (h := h) (g1.trans g2).le
      ((ht_cont hb a').mono (Icc_subset_Icc hp.1 (by linarith))) H.2.2.le hh.le
    have hLk : Lk X.branch a' q q' := by
      refine ⟨⟨hq.1, hq.2.trans hp.2⟩, ⟨hp.1.trans hq'.1, by linarith [hq'.2]⟩, e1.trans e3.symm, fun z hz => ?_⟩
      rw [min_eq_left (hq.2.trans hq'.1), max_eq_right (hq.2.trans hq'.1)] at hz
      rw [e1]
      rcases le_total z (bef X.branch a' c.time) with q1 | q1
      exacts [e2 z ⟨hz.1, q1⟩, e4 z ⟨q1, hz.2⟩]
    have e5 := hLk.pt hb
    have hAl : Al X lo hi Z a' (bef X.branch a' c.time) (branchPoint X.branch a' r) := by
      refine ⟨h, H, ?_⟩
      have := S.avoid.good a' q ⟨hq.1, hq.2.trans hp.2⟩ hg
      rw [e5] at this
      rw [e, e5]
      exact S.cross hc k1 k2 hJ hq' hrm this hZ
    have hT : ∀ᶠ s in 𝓝[<] c.time, s ∈ Tm X t₁ t₂ := by
      filter_upwards [Ioo_mem_nhdsLT k1] with s hs
      exact ⟨hs.1, hs.2.trans k2, lt_of_le_of_lt (by exact_mod_cast hs.2.le) k3⟩
    have : (𝓝[<] c.time).NeBot := nhdsLT_neBot_of_exists_lt ⟨t₁, k1⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((S.st_left hE).and hT).exists
    exact ⟨s, hs3, a', hs1, (hs2 _).1 hAl⟩

theorem Setting.joined {a b : Side} {r s : ℝ} (h1 : lo a < r) (h2 : r < hi a) (h3 : lo b < s) (h4 : s < hi b)
    (hr : branchPoint X.branch a r ∉ Z) (hs : branchPoint X.branch b s ∉ Z) :
    Con (Vac Z) (branchPoint X.branch a r) (branchPoint X.branch b s) := by
  obtain ⟨t, k1, k2, k3, -, -⟩ := S.win.time S.lab h1 h2
  obtain ⟨d, hD⟩ := S.win.side S.lab S.pol k1 k2 k3
  obtain ⟨h, H, h5⟩ := S.any k1 k2 k3 (S.reach h1 h2 hr t ⟨k1, k2, k3⟩) hD
  exact h5.symm.trans ((S.any k1 k2 k3 (S.reach h3 h4 hs t ⟨k1, k2, k3⟩) hD).all S H)

omit S in
/-- In the closed disc without a closed set the connection can be made compact. -/
theorem compact_join {x y : ℂ} (hZ : IsClosed Z) (h : Con (Vac Z) x y) :
    ∃ Q ⊆ Vac Z, IsCompact Q ∧ IsConnected Q ∧ x ∈ Q ∧ y ∈ Q := by
  obtain ⟨T, h1, h2, h3, h4⟩ := h
  refine h2.induction₂ (fun x y => ∃ Q ⊆ Vac Z, IsCompact Q ∧ IsConnected Q ∧ x ∈ Q ∧ y ∈ Q) (fun x hx => ?_)
    (fun a b c _ _ _ => ?_) (fun a b _ _ => ?_) h3 h4
  · obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl x (h1 hx).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin] with y hy hyT
    refine ⟨segment ℝ x y, fun z hz => ⟨(convex_closedBall (0:ℂ) 1).segment_subset (h1 hx).1 (h1 hyT).1 hz,
      hB ((convex_ball x δ).segment_subset (Metric.mem_ball_self hδ) hy hz)⟩, ?_, ⟨⟨x, left_mem_segment ℝ x y⟩, (convex_segment x y).isPreconnected⟩,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  · rintro ⟨Q, q1, q2, q3, q4, q5⟩ ⟨Q', q1', q2', q3', q4', q5'⟩
    exact ⟨Q ∪ Q', union_subset q1 q1', q2.union q2', q3.union ⟨b, q5, q4'⟩ q3', .inl q4, .inr q5'⟩
  · rintro ⟨Q, q1, q2, q3, q4, q5⟩
    exact ⟨Q, q1, q2, q3, q5, q4⟩

end CriticalFK.P2012
