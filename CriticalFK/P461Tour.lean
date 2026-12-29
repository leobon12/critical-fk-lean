import CriticalFK.P461Slow
import CriticalFK.P461Land
import InteractingSLE.Spec.Sec7.R7GapEqFinJordan

/-! P461, part 12: the future of the slow path stays at the outer component (no use of the direction of the loops). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar isOpen_H isClosed_Hbar H_subset_Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461
open S05 S44

/-- The path with real times. -/
def cv (h : IGBlueprint.HField) (t : ℝ) : ℂ := slow h t.toNNReal
/-- The past at the time `s`. -/
def pas (h : IGBlueprint.HField) (s : ℝ≥0) : Set ℂ := cv h '' Icc 0 (s : ℝ)
/-- The outer component at the time `s`. -/
def Om (h : IGBlueprint.HField) (s : ℝ≥0) : Set ℂ := H \ fillH (pas h s)
/-- After `t0 ≥ s` no loop is traced which was started up to the time `s`. -/
structure Fut (h : IGBlueprint.HField) (s t0 : ℝ≥0) : Prop where
  le : s ≤ t0
  done : ∀ n, Met h n → tS h n ≤ s → tE h n ≤ t0

theorem mem_pas {h : IGBlueprint.HField} {s : ℝ≥0} {z : ℂ} : z ∈ pas h s ↔ ∃ r ≤ s, slow h r = z := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.toNNReal, Real.toNNReal_le_iff_le_coe.2 ht.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, ⟨r.2, NNReal.coe_le_coe.2 hr⟩, by rw [cv, Real.toNNReal_coe]⟩

/-- The exterior of a Jordan domain adheres to every boundary point. -/
theorem Jor.mem_closure_ext {U : Set ℂ} {φ : ℂ → ℂ} (J : Jor U φ) {p : ℂ} (hp : p ∈ frontier U) : p ∈ closure (closure U)ᶜ := by
  obtain ⟨c, hc⟩ := J.isConnected.nonempty
  have h1 := InteractingSLE.connectedComponentIn_compl_frontier_eq J.isOpen J.isConnected hc
  have hcf : c ∈ (frontier U)ᶜ := by
    have := hc; rw [← h1] at this; exact connectedComponentIn_subset _ _ this
  obtain ⟨e, hs, -, hout, -⟩ := Foundations.Schoenflies.schoenflies_plane J.isJordanCurve hcf (by rw [h1]; exact J.isBounded)
  rw [h1] at hout
  have hsub : e '' {z | 1 < ‖z‖} ⊆ (closure U)ᶜ := by
    rw [hout]
    rintro z ⟨hzf, hzU⟩ hzc
    exact hzf ⟨hzc, by rwa [J.isOpen.interior_eq]⟩
  obtain ⟨q, hq, rfl⟩ := hs.symm ▸ hp
  refine closure_mono hsub (image_closure_subset_closure_image e.continuous (mem_image_of_mem e ?_))
  have hc1 : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * q := by fun_prop
  have h2 : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * q) (𝓝[>] 0) (𝓝 q) := by
    have := (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  show 1 < ‖_‖
  rw [norm_mul, mem_sphere_zero_iff_norm.1 hq, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

theorem eq_sB {h : IGBlueprint.HField} {r : ℝ≥0} (hr : ∀ n, Met h n → contact h n ≠ slowTrunk h r) : r = sB h (slowTrunk h r) := by
  obtain ⟨h1, h2⟩ := slowTrunk_spec (h := h) r
  have : sA h (slowTrunk h r) = sB h (slowTrunk h r) := NNReal.eq (slowAfter_eq hr)
  exact le_antisymm (this ▸ h2) h1

namespace Good
variable {h : IGBlueprint.HField} (G : Good h)
include G

theorem cv_cont : Continuous (cv h) := G.slow_continuous.comp continuous_real_toNNReal
theorem cv_zero : cv h 0 = 0 := by rw [cv, Real.toNNReal_zero, G.slow_zero]
theorem cv_Hbar (t : ℝ) : cv h t ∈ Hbar := G.slow_im _
theorem isCompact_pas (s : ℝ≥0) : IsCompact (pas h s) := isCompact_Icc.image G.cv_cont

theorem ext (s : ℝ≥0) : Ext (Om h s) (ConformalImage.mapOut (fillH (pas h s))) (invExt (fillH (pas h s))) :=
  ext_of_curve s.2 G.cv_cont.continuousOn (fun _ _ => G.cv_Hbar _) G.cv_zero

omit G in
theorem Om_sub (s : ℝ≥0) : Om h s ⊆ H \ pas h s := fun _ hz => ⟨hz.1, fun hp => hz.2 (mem_fillH_of_mem_closure hz.1 (subset_closure hp))⟩

theorem exists_bound (s : ℝ≥0) : ∃ R > 0, ∀ u ∈ Icc 0 (s : ℝ), ‖cv h u‖ < R := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_bound_of_continuousOn G.cv_cont.continuousOn
  exact ⟨|R| + 1, by positivity, fun u hu => ((hR u hu).trans (le_abs_self R)).trans_lt (lt_add_one _)⟩

theorem Om_conn {s : ℝ≥0} {N : Set ℂ} (hN : IsPreconnected N) (hNH : N ⊆ H) (hNp : Disjoint N (pas h s)) {q : ℂ} (hq : q ∈ N)
    (hqO : q ∈ Om h s) : N ⊆ Om h s := by
  obtain ⟨R, hR, hb⟩ := G.exists_bound s
  exact YuanCharacterisation.subset_H_diff_fillH_of_isPreconnected hR G.cv_cont.continuousOn hb hN hNH hNp hq hqO

theorem Om_far (s : ℝ≥0) : ∃ R, ∀ z ∈ H, R < ‖z‖ → z ∈ Om h s := by
  obtain ⟨R, -, hb⟩ := G.exists_bound s
  refine ⟨R, fun z hz hlt => ⟨hz, fun hf => ?_⟩⟩
  have := fillH_subset_closedBall_zero (r := R) (closure_minimal (by
    rintro _ ⟨u, hu, rfl⟩; exact mem_closedBall_zero_iff.2 (hb u hu).le) isClosed_closedBall) hf
  exact absurd (mem_closedBall_zero_iff.1 this) (not_le.2 hlt)

theorem ball_free {s : ℝ≥0} {z : ℂ} (hz : z ∈ H) (hp : z ∉ pas h s) : ∃ δ > 0, ball z δ ⊆ H ∧ Disjoint (ball z δ) (pas h s) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_H.inter (G.isCompact_pas s).isClosed.isOpen_compl) z ⟨hz, hp⟩
  exact ⟨δ, hδ, fun w hw => (hb hw).1, disjoint_left.2 fun w hw => (hb hw).2⟩

theorem mem_Om_of_closure {s : ℝ≥0} {z : ℂ} (hcl : z ∈ closure (Om h s)) (hz : z ∈ H) (hp : z ∉ pas h s) : z ∈ Om h s := by
  obtain ⟨δ, hδ, h1, h2⟩ := G.ball_free hz hp
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  exact G.Om_conn (convex_ball z δ).isPreconnected h1 h2 (mem_ball'.2 hd) hw (mem_ball_self hδ)

theorem ring_H {n : ℕ} (hn : Met h n) {z : ℂ} (hz : z ∈ ring h n) : z ∈ H := G.pos n hn (ring_sub hz)

theorem ring_eq {n m : ℕ} (hn : Met h n) (hm : Met h m) {z : ℂ} (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) : n = m := by
  by_contra hne
  exact disjoint_left.1 (G.disj n m hn hm hne) (ring_sub h1) (ring_sub h2)

omit G in
theorem contact_le {n : ℕ} {u : ℝ≥0} (hu : trunkAt h u ∈ ring h n) : contact h n ≤ u := csInf_le (OrderBot.bddBelow _) hu

omit G in
theorem fut_lt {s t0 v : ℝ≥0} (F : Fut h s t0) (hv : t0 < v) {n : ℕ} (hn : Met h n) (hT : slowTrunk h v = contact h n) : s < tS h n := by
  by_contra hle
  exact absurd ((F.done n hn (not_lt.1 hle)).trans_lt hv) (not_lt.2 (mem_tour_iff.2 hT).2)

/-- An old point is met again only by the trunk, on an old loop. -/
theorem new_point {s t0 v r : ℝ≥0} (F : Fut h s t0) (hv : t0 < v) (hr : r ≤ s) (he : slow h r = slow h v) :
    (∀ n, Met h n → contact h n ≠ slowTrunk h v) ∧
      ∃ m, Met h m ∧ tS h m ≤ s ∧ slow h v ∈ ring h m ∧ slowTrunk h r = contact h m := by
  have hrv : r < v := (hr.trans F.le).trans_lt hv
  have h1 : ∀ n, Met h n → contact h n ≠ slowTrunk h v := fun n hn hT => by
    have h2 := fut_lt F hv hn hT.symm
    have h3 : slowTrunk h r < contact h n := by
      refine lt_of_le_of_ne (hT ▸ slowTrunk_mono hrv.le) fun h4 => ?_
      exact absurd ((mem_tour_iff.2 h4).1.trans hr) (not_le.2 h2)
    have h5 : slow h r ∈ ring h n := he ▸ G.slow_mem_ring hn hT.symm
    rcases slow_cases (h := h) r with h6 | ⟨m, hm, h6⟩
    · rw [h6] at h5; exact absurd (contact_le h5) (not_le.2 h3)
    · have := G.ring_eq hn hm h5 (G.slow_mem_ring hm h6)
      subst this; exact h3.ne h6
  refine ⟨h1, ?_⟩
  have hvT : slow h v = trunkAt h (slowTrunk h v) := slow_off h1
  by_cases h2 : ∃ m, Met h m ∧ slowTrunk h r = contact h m
  · obtain ⟨m, hm, h3⟩ := h2
    exact ⟨m, hm, (mem_tour_iff.2 h3).1.trans hr, he ▸ G.slow_mem_ring hm h3, h3⟩
  · push Not at h2
    have h3 : slow h r = trunkAt h (slowTrunk h r) := slow_off fun n hn => (h2 n hn).symm
    have h4 : slowTrunk h r = slowTrunk h v := G.inj (by rw [← h3, he, hvT])
    have h5 := eq_sB fun n hn => (h2 n hn).symm
    rw [h4, ← eq_sB h1] at h5
    exact absurd h5 hrv.ne

/-- **Local access** to the points of the future from the complement of the past. -/
theorem access {s t0 v0 : ℝ≥0} (F : Fut h s t0) (hv : t0 < v0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (slow h v0) ε ∧ N ⊆ H ∧ Disjoint N (pas h s) ∧
      ∀ᶠ v in 𝓝 v0, slow h v ∈ closure N ∧ (slow h v ∈ H → slow h v ∉ pas h s → slow h v ∈ N) := by
  set z := slow h v0 with hz
  have hcont : Tendsto (slow h) (𝓝 v0) (𝓝 z) := G.slow_continuous.tendsto v0
  by_cases hzp : z ∈ pas h s
  · -- on an old loop
    obtain ⟨r, hr, hrz⟩ := mem_pas.1 hzp
    obtain ⟨hno, m, hm, hms, hzm, -⟩ := G.new_point F hv hr hrz
    have hzT : z = trunkAt h (slowTrunk h v0) := slow_off hno
    have hme : tE h m ≤ t0 := F.done m hm hms
    set Q : Set ℝ≥0 := Icc 0 s \ Ioo (tS h m) (tE h m) with hQ
    have hQc : IsCompact (slow h '' Q) := (isCompact_Icc.diff isOpen_Ioo).image G.slow_continuous
    have hzQ : z ∉ slow h '' Q := by
      rintro ⟨r, ⟨hr, hro⟩, hrz⟩
      obtain ⟨-, m', hm', -, hzm', hT⟩ := G.new_point F hv hr.2 hrz
      obtain rfl := G.ring_eq hm hm' hzm hzm'
      obtain ⟨h1, h2⟩ := mem_tour_iff.2 hT
      have h3 : slow h r = trunkAt h (contact h m) := by
        rcases eq_or_lt_of_le h1 with h4 | h4
        · rw [← h4, tS, G.slow_sB]
        · rcases eq_or_lt_of_le h2 with h5 | h5
          · rw [h5, G.slow_tE hm]
          · exact absurd ⟨h4, h5⟩ hro
      rw [hzT, h3] at hrz
      exact hno m hm (G.inj hrz)
    have hpas : pas h s ⊆ slow h '' Q ∪ ring h m := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := mem_pas.1 hw
      by_cases hro : r ∈ Ioo (tS h m) (tE h m)
      · exact Or.inr (G.slow_mem_ring hm (mem_tour_iff.1 (Ioo_subset_Icc_self hro)))
      · exact Or.inl ⟨r, ⟨⟨zero_le, hr⟩, hro⟩, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((isOpen_H.inter hQc.isClosed.isOpen_compl).inter isOpen_ball) z
      ⟨⟨G.ring_H hm hzm, hzQ⟩, mem_ball_self hε⟩
    have J := G.jor m hm
    obtain ⟨A, hA, hAc, hAn⟩ := Sec7.R7GapEqFin.isLocConnWithin_compl_closure_jordan J.isOpen J.isConnected J.isBounded
      J.isJordanCurve hzm δ hδ
    set N : Set ℂ := A ∪ (closure A ∩ (ring h m \ pas h s) ∩ ball z δ) with hN
    have hAN : A ⊆ N := subset_union_left
    have hNc : N ⊆ closure A := union_subset subset_closure fun w hw => hw.1.1
    have hNb : N ⊆ ball z δ := union_subset (fun w hw => (hA hw).2) fun w hw => hw.2
    refine ⟨N, hAc.subset_closure hAN hNc, fun w hw => (hball (hNb hw)).2, fun w hw => (hball (hNb hw)).1.1, ?_, ?_⟩
    · refine disjoint_left.2 fun w hw hwp => ?_
      rcases hw with hw | hw
      · rcases hpas hwp with h1 | h1
        · exact (hball (hA hw).2).1.2 h1
        · exact (hA hw).1 (ring_sub h1)
      · exact hw.1.2.2 hwp
    · obtain ⟨V, hV, hzV, hVo⟩ := mem_nhdsWithin.1 hAn
      have hcl : ∀ w ∈ V, w ∈ ring h m → w ∈ closure A := fun w hw hwr =>
        closure_mono hVo (hV.inter_closure ⟨hw, J.mem_closure_ext hwr⟩)
      filter_upwards [hcont (hV.mem_nhds hzV), hcont (isOpen_ball.mem_nhds (mem_ball_self hδ)), lt_mem_nhds hv] with v h1 h2 h3
      -- the path does not enter the filling
      have h4 : slow h v ∉ filling h m := by
        rcases slow_cases (h := h) v with h5 | ⟨m', hm', h5⟩
        · rw [h5]; exact G.off m hm _
        · intro h6
          have h7 : m' = m := by
            by_contra hne
            exact disjoint_left.1 (G.disj m' m hm' hm hne) (ring_sub (G.slow_mem_ring hm' h5)) (subset_closure h6)
          subst h7
          exact absurd (hms.trans_lt (fut_lt F h3 hm' h5)) (lt_irrefl _)
      by_cases h5 : slow h v ∈ ring h m
      · exact ⟨closure_mono hAN (hcl _ h1 h5), fun _ hp => Or.inr ⟨⟨hcl _ h1 h5, h5, hp⟩, h2⟩⟩
      · have h6 : slow h v ∈ (closure (filling h m))ᶜ := fun h7 => h5 ⟨h7, by rwa [J.isOpen.interior_eq]⟩
        have h7 : slow h v ∈ A := hVo ⟨h1, h6⟩
        exact ⟨subset_closure (hAN h7), fun _ _ => hAN h7⟩
  · by_cases hzH : z ∈ H
    · obtain ⟨δ, hδ, h1, h2⟩ := G.ball_free hzH hzp
      refine ⟨ball z (min δ ε), (convex_ball _ _).isPreconnected, ball_subset_ball (min_le_right _ _),
        (ball_subset_ball (min_le_left _ _)).trans h1, h2.mono_left (ball_subset_ball (min_le_left _ _)), ?_⟩
      filter_upwards [hcont (ball_mem_nhds z (lt_min hδ hε))] with v h3 using ⟨subset_closure h3, fun _ _ => h3⟩
    · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (G.isCompact_pas s).isClosed.isOpen_compl z hzp
      refine ⟨ball z (min δ ε) ∩ H, ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected,
        inter_subset_left.trans (ball_subset_ball (min_le_right _ _)), inter_subset_right,
        disjoint_left.2 fun w hw => hb (ball_subset_ball (min_le_left _ _) hw.1), ?_⟩
      filter_upwards [hcont (ball_mem_nhds z (lt_min hδ hε))] with v h3
      refine ⟨isOpen_ball.inter_closure ⟨h3, ?_⟩, fun h4 _ => ⟨h3, h4⟩⟩
      rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact G.slow_im v

/-- The trunk times off the real line and off all loops are dense. -/
theorem dense_trunk {a b : ℝ≥0} (hab : a < b) : ∃ u ∈ Ioo a b, (trunkAt h u).im ≠ 0 ∧ ∀ m, Met h m → trunkAt h u ∉ ring h m := by
  set C : Option ℕ → Set ℝ≥0 := fun i => i.elim {u | (trunkAt h u).im = 0} fun n => {u | Met h n ∧ trunkAt h u ∈ ring h n} with hC
  have hCc : ∀ i, IsClosed (C i) := fun i => by
    cases i with
    | none => exact isClosed_eq (continuous_im.comp G.cont) continuous_const
    | some n =>
      by_cases hn : Met h n
      · have h1 : IsClosed {u | trunkAt h u ∈ ring h n} := isClosed_frontier.preimage G.cont
        simpa [hC, hn] using h1
      · simp [hC, hn]
  have hCi : ∀ i, interior (C i) = ∅ := fun i => by
    cases i with
    | none => exact G.real
    | some n =>
      by_cases hn : Met h n
      · simpa [hC, hn] using G.thin n hn
      · simp [hC, hn]
  have hd : Dense (⋂ i, (C i)ᶜ) := dense_iInter_of_isOpen (fun i => (hCc i).isOpen_compl) fun i => interior_eq_empty_iff_dense_compl.1 (hCi i)
  obtain ⟨u, hu, hu'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  rw [mem_iInter] at hu
  exact ⟨u, hu', hu none, fun m hm h3 => hu (some m) ⟨hm, h3⟩⟩

/-- The new points are dense. -/
theorem dense_new {s t0 a b : ℝ≥0} (F : Fut h s t0) (ha : t0 ≤ a) (hab : a < b) :
    ∃ v ∈ Ioo a b, slow h v ∈ H ∧ slow h v ∉ pas h s := by
  rcases eq_or_lt_of_le (slowTrunk_mono (h := h) hab.le) with hT | hT
  · obtain ⟨v, hv⟩ := exists_between hab
    have hTv : slowTrunk h v = slowTrunk h a :=
      le_antisymm (hT ▸ slowTrunk_mono hv.2.le) (slowTrunk_mono hv.1.le)
    obtain ⟨m, hm, hmT⟩ : ∃ m, Met h m ∧ contact h m = slowTrunk h a := by
      by_contra hno
      push Not at hno
      have h1 := eq_sB hno
      have h2 := eq_sB (r := b) (by rwa [← hT])
      rw [← hT, ← h1] at h2
      exact hab.ne' h2
    refine ⟨v, hv, G.ring_H hm (G.slow_mem_ring hm (hTv.trans hmT.symm)), fun hp => ?_⟩
    obtain ⟨r, hr, he⟩ := mem_pas.1 hp
    exact (G.new_point F (ha.trans_lt hv.1) hr he).1 m hm (hmT.trans hTv.symm)
  · obtain ⟨u, hu', hu0, hum⟩ := G.dense_trunk hT
    have h1 : slow h (sB h u) = trunkAt h u := G.slow_sB u
    refine ⟨sB h u, ⟨?_, ?_⟩, ?_, fun hp => ?_⟩
    · by_contra hle
      have := slowTrunk_mono (h := h) (not_lt.1 hle); rw [slowTrunk_sB] at this
      exact absurd this (not_le.2 hu'.1)
    · by_contra hle
      have := slowTrunk_mono (h := h) (not_lt.1 hle); rw [slowTrunk_sB] at this
      exact absurd this (not_le.2 hu'.2)
    · rw [h1]; exact lt_of_le_of_ne (G.im u) (Ne.symm hu0)
    · obtain ⟨r, hr, he⟩ := mem_pas.1 hp
      have h2 : t0 < sB h u := by
        refine ha.trans_lt ?_
        by_contra hle
        have := slowTrunk_mono (h := h) (not_lt.1 hle); rw [slowTrunk_sB] at this
        exact absurd this (not_le.2 hu'.1)
      obtain ⟨-, m, hm, -, h3, -⟩ := G.new_point F h2 hr he
      rw [h1] at h3
      exact hum m hm h3

/-- **The future stays at the outer component.** -/
theorem future_closure {s t0 v : ℝ≥0} (F : Fut h s t0) (hv : t0 < v) : slow h v ∈ closure (Om h s) := by
  by_contra hcon
  set B : Set ℝ≥0 := {v | t0 < v ∧ slow h v ∉ closure (Om h s)} with hB
  have hne : B.Nonempty := ⟨v, hv, hcon⟩
  have hbdd : BddAbove B := by
    obtain ⟨R, hR⟩ := G.Om_far s
    obtain ⟨b, hb⟩ := eventually_atTop.1 (G.slow_tendsto.eventually_gt_atTop R)
    refine ⟨b, fun w hw => not_lt.1 fun hlt => hw.2 ?_⟩
    have h1 : slow h w ∈ closure (H : Set ℂ) := by rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact G.slow_im w
    have h2 : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    exact closure_mono (fun z hz => hR z hz.2 hz.1) (h2.inter_closure ⟨hb w hlt.le, h1⟩)
  set w := sSup B with hw
  have hw0 : t0 < w := hv.trans_le (le_csSup hbdd ⟨hv, hcon⟩)
  obtain ⟨N, hNc, -, hNH, hNp, hN⟩ := G.access F hw0 one_pos
  obtain ⟨a, b, ⟨haw, hwb⟩, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨t0, hw0⟩ ⟨w + 1, lt_add_one w⟩).1 hN
  obtain ⟨x, hx, hxH, hxp⟩ := G.dense_new F hw0.le hwb
  have hxN : slow h x ∈ N := (hab ⟨haw.trans hx.1, hx.2⟩).2 hxH hxp
  have hxO : slow h x ∈ Om h s := by
    refine G.mem_Om_of_closure ?_ hxH hxp
    by_contra h3
    exact absurd (le_csSup hbdd (⟨hw0.trans hx.1, h3⟩ : x ∈ B)) (not_le.2 hx.1)
  have hNO := G.Om_conn hNc hNH hNp hxN hxO
  obtain ⟨y, hy, hay⟩ := exists_lt_of_lt_csSup hne haw
  exact hy.2 (closure_mono hNO (hab ⟨hay, (le_csSup hbdd hy).trans_lt hwb⟩).1)

theorem future_mem {s t0 v : ℝ≥0} (F : Fut h s t0) (hv : t0 < v) (hH : slow h v ∈ H) (hp : slow h v ∉ pas h s) : slow h v ∈ Om h s :=
  G.mem_Om_of_closure (G.future_closure F hv) hH hp

/-- Local access from the outer component. -/
theorem access_Om {s t0 v0 : ℝ≥0} (F : Fut h s t0) (hv : t0 < v0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (slow h v0) ε ∧ N ⊆ Om h s ∧ ∀ᶠ v in 𝓝 v0, slow h v ∈ Om h s → slow h v ∈ N := by
  obtain ⟨N, hNc, hNb, hNH, hNp, hN⟩ := G.access F hv hε
  obtain ⟨a, b, ⟨hav, hvb⟩, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨t0, hv⟩ ⟨v0 + 1, lt_add_one v0⟩).1 hN
  obtain ⟨x, hx, hxH, hxp⟩ := G.dense_new F hv.le hvb
  have hxN : slow h x ∈ N := (hab ⟨hav.trans hx.1, hx.2⟩).2 hxH hxp
  refine ⟨N, hNc, hNb, G.Om_conn hNc hNH hNp hxN (G.future_mem F (hv.trans hx.1) hxH hxp), ?_⟩
  filter_upwards [hN] with v h1 h2 using h1.2 h2.1 (Om_sub s h2).2

end Good
end CriticalFK.P461
