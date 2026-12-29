import CriticalFK.P461Tour
import IGBlueprint.Lib.N1_1Dense

/-! P461, part 13: own futures at the good times, from the statement on the end of a loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461
open S05 S44

/-- **The end of a loop** (the only place where the direction counts): near the end of the tour a point of the path before the end and a point
after the end are joined by a small connected set off the past. -/
def LoopEnd (h : IGBlueprint.HField) : Prop := ∀ n, Met h n → ∀ s ∈ Ioo (tS h n) (tE h n), ∀ ε > 0, ∃ N : Set ℂ, IsPreconnected N ∧
  N ⊆ ball (slow h (tE h n)) ε ∧ N ⊆ H ∧ Disjoint N (pas h s) ∧ (∃ v, tE h n < v ∧ dist v (tE h n) < ε ∧ slow h v ∈ N) ∧
    ∃ v, s < v ∧ v < tE h n ∧ dist v (tE h n) < ε ∧ slow h v ∈ N

/-- The new times at which the path is in the outer component. -/
def newT (h : IGBlueprint.HField) (s : ℝ≥0) : Set ℝ≥0 := {v | s < v ∧ slow h v ∈ Om h s}
def mg (h : IGBlueprint.HField) (s : ℝ≥0) : ℂ → ℂ := ConformalImage.mapOut (fillH (pas h s))
def mF (h : IGBlueprint.HField) (s : ℝ≥0) : ℂ → ℂ := invExt (fillH (pas h s))
/-- The lifted path. -/
def lft (h : IGBlueprint.HField) (s v : ℝ≥0) : ℂ := mg h s (slow h v)
/-- The lifted path does not oscillate at `v0`. -/
def Osc (h : IGBlueprint.HField) (s v0 : ℝ≥0) : Prop :=
  ∀ ε > 0, ∃ V ∈ 𝓝 v0, ∀ v ∈ V ∩ newT h s, ∀ v' ∈ V ∩ newT h s, dist (lft h s v) (lft h s v') ≤ ε

namespace Good
variable {h : IGBlueprint.HField} (G : Good h)
include G

omit G in
theorem fut_of_none {s : ℝ≥0} (h1 : ∀ n, Met h n → s ∉ Ioo (tS h n) (tE h n)) (h2 : ∀ n, Met h n → s ≠ tS h n) : Fut h s s :=
  ⟨le_rfl, fun n hn hle => not_lt.1 fun hlt => h1 n hn ⟨lt_of_le_of_ne hle (h2 n hn).symm, hlt⟩⟩

omit G in
theorem fut_of_tour {s : ℝ≥0} {n : ℕ} (hs : s ∈ Ioo (tS h n) (tE h n)) : Fut h s (tE h n) := by
  refine ⟨hs.2.le, fun m hm hle => ?_⟩
  have h1 : contact h m ≤ contact h n := by
    rw [← slowTrunk_tour (Ioo_subset_Icc_self hs), ← slowTrunk_sB (h := h) (contact h m)]
    exact slowTrunk_mono hle
  exact (sA_strictMono (h := h)).monotone h1

theorem loop_not_pas {s v : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) (hv : v ∈ Ioo s (tE h n)) : slow h v ∉ pas h s := by
  intro hp
  obtain ⟨r, hr, he⟩ := mem_pas.1 hp
  have hvI : v ∈ Icc (tS h n) (tE h n) := ⟨(hs.1.trans hv.1).le, hv.2.le⟩
  have hTv := slowTrunk_tour hvI
  have hTs := slowTrunk_tour (Ioo_subset_Icc_self hs)
  have h1 := G.slow_mem_ring hn hTv
  have hTr : slowTrunk h r = contact h n := by
    rcases slow_cases (h := h) r with h2 | ⟨m, hm, h2⟩
    · refine le_antisymm (hTs ▸ slowTrunk_mono hr) (contact_le ?_)
      rw [← h2, he]; exact h1
    · rw [← he] at h1
      rw [h2, G.ring_eq hn hm h1 (G.slow_mem_ring hm h2)]
  have hrI := mem_tour_iff.2 hTr
  rw [slow_tour G.sep hn hrI, slow_tour G.sep hn hvI] at he
  have hp := pauseLen_pos n
  have hlt : ∀ w : ℝ≥0, w < tE h n → ((w : ℝ) - tS h n) / pauseLen n < 1 := fun w hw => by
    have h3 := NNReal.coe_lt_coe.2 hw
    rw [tE_eq G.sep hn] at h3
    rw [div_lt_one hp]; linarith
  have h4 := G.loopRun_injOn hn ⟨(G.tour_param hn hrI).1, hlt r (hr.trans_lt hs.2)⟩ ⟨(G.tour_param hn hvI).1, hlt v hv.2⟩ he
  rw [div_left_inj' hp.ne', sub_left_inj] at h4
  exact absurd (NNReal.eq h4) (hr.trans_lt hv.1).ne

/-- The rest of a loop which is being traced is in the outer component. -/
theorem loop_new (K : LoopEnd h) {s v : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) (hv : v ∈ Ioo s (tE h n)) :
    slow h v ∈ Om h s := by
  obtain ⟨N, hNc, -, hNH, hNp, ⟨v1, hv1, -, hv1N⟩, v2, hv2, hv2', -, hv2N⟩ := K n hn s hs 1 one_pos
  have h1 := G.future_mem (fut_of_tour hs) hv1 (hNH hv1N) (disjoint_left.1 hNp hv1N)
  have h2 := G.Om_conn hNc hNH hNp hv1N h1 hv2N
  refine G.Om_conn (N := slow h '' Ioo s (tE h n)) (isPreconnected_Ioo.image _ G.slow_continuous.continuousOn) ?_ ?_
    (mem_image_of_mem _ ⟨hv2, hv2'⟩) h2 (mem_image_of_mem _ hv)
  · rintro _ ⟨w, hw, rfl⟩
    exact G.ring_H hn (G.slow_mem_ring hn (slowTrunk_tour ⟨(hs.1.trans hw.1).le, hw.2.le⟩))
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact G.loop_not_pas hn hs hw

theorem lft_cont (s : ℝ≥0) : ContinuousOn (lft h s) (newT h s) :=
  (G.ext s).gd.continuousOn.comp G.slow_continuous.continuousOn fun _ hv => hv.2

theorem lft_spec {s v : ℝ≥0} (hv : v ∈ newT h s) : lft h s v ∈ H ∧ mF h s (lft h s v) = slow h v :=
  ⟨(G.ext s).gm hv.2, (G.ext s).Fg _ hv.2⟩

theorem lim_of_osc {s v0 : ℝ≥0} (hcl : v0 ∈ closure (newT h s)) (ho : Osc h s v0) :
    ∃ y ∈ Hbar, mF h s y = slow h v0 ∧ Tendsto (lft h s) (𝓝[newT h s] v0) (𝓝 y) := by
  have hne : NeBot (𝓝[newT h s] v0) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : Cauchy (map (lft h s) (𝓝[newT h s] v0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨V, hV, h1⟩ := ho (ε / 2) (half_pos hε)
    refine ⟨lft h s '' (V ∩ newT h s), image_mem_map (inter_comm (newT h s) V ▸ inter_mem_nhdsWithin _ hV), ?_⟩
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
    exact (h1 v hv v' hv').trans_lt (half_lt_self hε)
  obtain ⟨y, hy⟩ := CompleteSpace.complete hc
  have hy' : Tendsto (lft h s) (𝓝[newT h s] v0) (𝓝 y) := hy
  have hyH : y ∈ Hbar := QuantumZipper.isClosed_Hbar.mem_of_tendsto hy' (by
    filter_upwards [self_mem_nhdsWithin] with v hv using QuantumZipper.H_subset_Hbar (G.lft_spec hv).1)
  refine ⟨y, hyH, ?_, hy'⟩
  have h1 : Tendsto (fun v => mF h s (lft h s v)) (𝓝[newT h s] v0) (𝓝 (mF h s y)) :=
    ((G.ext s).Fc y hyH).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hy', by
      filter_upwards [self_mem_nhdsWithin] with v hv using QuantumZipper.H_subset_Hbar (G.lft_spec hv).1⟩)
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((G.slow_continuous.tendsto v0).mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with v hv using (G.lft_spec hv).2.symm

/-- The continuous extension of the lifted path. -/
theorem ext_of_osc {s : ℝ≥0} {B : Set ℝ≥0} (hB : B ⊆ closure (newT h s)) (ho : ∀ v ∈ B, Osc h s v) :
    ContinuousOn (extendFrom (newT h s) (lft h s)) B ∧
      ∀ v ∈ B, extendFrom (newT h s) (lft h s) v ∈ Hbar ∧ mF h s (extendFrom (newT h s) (lft h s) v) = slow h v := by
  refine ⟨continuousOn_extendFrom hB fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨y, -, -, hy⟩ := G.lim_of_osc (hB hv) (ho v hv)
    exact ⟨y, hy⟩
  · obtain ⟨y, h1, h2, hy⟩ := G.lim_of_osc (hB hv) (ho v hv)
    rw [extendFrom_eq (hB hv) hy]
    exact ⟨h1, h2⟩

theorem lft_ext {s v : ℝ≥0} (hv : v ∈ newT h s) : extendFrom (newT h s) (lft h s) v = lft h s v :=
  extendFrom_extends (G.lft_cont s) v hv

theorem closure_new {s t0 v0 : ℝ≥0} (F : Fut h s t0) (hv : t0 ≤ v0) : v0 ∈ closure (newT h s) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : v0 < v0 + ⟨ε, hε.le⟩ := lt_add_of_pos_right _ hε
  obtain ⟨v, hv1, hvH, hvp⟩ := G.dense_new F hv h1
  refine ⟨v, ⟨(F.le.trans hv).trans_lt hv1.1, G.future_mem F (hv.trans_lt hv1.1) hvH hvp⟩, ?_⟩
  have h2 := NNReal.coe_lt_coe.2 hv1.1
  have h3 := NNReal.coe_lt_coe.2 hv1.2
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
  change (v : ℝ) < v0 + ε at h3
  linarith

/-- No oscillation at the later times. -/
theorem osc_late {s t0 v0 : ℝ≥0} (F : Fut h s t0) (hv : t0 < v0) : Osc h s v0 := fun ε hε => by
  obtain ⟨δ, hδ, hl⟩ := (G.ext s).landO (slow h v0) hε
  obtain ⟨N, hNc, hNb, hNO, hN⟩ := G.access_Om F hv hδ
  exact ⟨_, hN, fun v hv v' hv' => hl N hNO hNc hNb _ (hv.1 hv.2.2) _ (hv'.1 hv'.2.2)⟩

theorem osc_loop (K : LoopEnd h) {s v0 : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) (hv : v0 ∈ Ioo s (tE h n)) :
    Osc h s v0 := fun ε hε => by
  have hm : v0 ∈ newT h s := ⟨hv.1, G.loop_new K hn hs hv⟩
  have h1 := (G.lft_cont s v0 hm).tendsto (ball_mem_nhds _ (half_pos hε))
  obtain ⟨V, hV, hVo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  refine ⟨V, hV, fun v hv v' hv' => ?_⟩
  refine (dist_triangle_right _ _ (lft h s v0)).trans ?_
  have h2 : dist (lft h s v) (lft h s v0) < ε / 2 := hVo hv
  have h3 : dist (lft h s v') (lft h s v0) < ε / 2 := hVo hv'
  linarith

omit G in
theorem exists_right {v0 : ℝ≥0} {P : ℝ≥0 → Prop} (hP : ∀ᶠ v in 𝓝 v0, P v) : ∃ b > v0, ∀ v ∈ Ico v0 b, P v := by
  obtain ⟨b, hb, h1⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one v0)).1 (nhdsWithin_le_nhds (s := Ici v0) hP)
  exact ⟨b, hb, h1⟩

/-- The image of the later path right of `t0` is small in the half-plane coordinate. -/
theorem small_right {s t0 : ℝ≥0} (F : Fut h s t0) {ε : ℝ} (hε : 0 < ε) : ∃ b > t0,
    IsPreconnected (extendFrom (newT h s) (lft h s) '' Ioo t0 b) ∧ extendFrom (newT h s) (lft h s) '' Ioo t0 b ⊆ Hbar ∧
      ∀ w ∈ extendFrom (newT h s) (lft h s) '' Ioo t0 b, dist (mF h s w) (slow h t0) < ε := by
  obtain ⟨b, hb, h1⟩ := exists_right (G.slow_continuous.tendsto t0 (ball_mem_nhds _ hε))
  obtain ⟨h2, h3⟩ := G.ext_of_osc (s := s) (B := Ioi t0) (fun v hv => G.closure_new F (le_of_lt hv)) fun v hv => G.osc_late F hv
  refine ⟨b, hb, isPreconnected_Ioo.image _ (h2.mono Ioo_subset_Ioi_self), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact (h3 v hv.1).1
  · rintro _ ⟨v, hv, rfl⟩
    rw [(h3 v hv.1).2]; exact h1 v ⟨hv.1.le, hv.2⟩

theorem osc_start {s : ℝ≥0} (F : Fut h s s) : Osc h s s := fun ε hε => by
  obtain ⟨δ, hδ, hl⟩ := (G.ext s).land (slow h s) hε
  obtain ⟨b, hb, h1, h2, h3⟩ := G.small_right F hδ
  refine ⟨Iio b, Iio_mem_nhds hb, fun v hv v' hv' => ?_⟩
  rw [← G.lft_ext hv.2, ← G.lft_ext hv'.2]
  exact hl _ h2 h1 h3 _ (mem_image_of_mem _ ⟨hv.2.1, hv.1⟩) _ (mem_image_of_mem _ ⟨hv'.2.1, hv'.1⟩)

/-- A piece of the rest of the loop in the half-plane coordinate. -/
theorem loop_piece (K : LoopEnd h) {s a b : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) (ha : s ≤ a) (hb : b ≤ tE h n)
    {z : ℂ} {δ : ℝ} (hz : ∀ v ∈ Ioo a b, dist (slow h v) z < δ) : IsPreconnected (lft h s '' Ioo a b) ∧ lft h s '' Ioo a b ⊆ Hbar ∧
      ∀ w ∈ lft h s '' Ioo a b, dist (mF h s w) z < δ := by
  have h1 : Ioo a b ⊆ newT h s := fun v hv => ⟨ha.trans_lt hv.1, G.loop_new K hn hs ⟨ha.trans_lt hv.1, hv.2.trans_le hb⟩⟩
  refine ⟨isPreconnected_Ioo.image _ ((G.lft_cont s).mono h1), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact QuantumZipper.H_subset_Hbar (G.lft_spec (h1 hv)).1
  · rintro _ ⟨v, hv, rfl⟩; rw [(G.lft_spec (h1 hv)).2]; exact hz v hv

theorem osc_start_loop (K : LoopEnd h) {s : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) : Osc h s s := fun ε hε => by
  obtain ⟨δ, hδ, hl⟩ := (G.ext s).land (slow h s) hε
  obtain ⟨b, hb, h1⟩ := exists_right (G.slow_continuous.tendsto s (ball_mem_nhds _ hδ))
  obtain ⟨h2, h3, h4⟩ := G.loop_piece K hn hs (a := s) (b := min b (tE h n)) le_rfl (min_le_right _ _) (z := slow h s) (δ := δ)
    fun v hv => h1 v ⟨hv.1.le, hv.2.trans_le (min_le_left _ _)⟩
  refine ⟨Iio (min b (tE h n)), Iio_mem_nhds (lt_min hb hs.2), fun v hv v' hv' => ?_⟩
  exact hl _ h3 h2 h4 _ (mem_image_of_mem _ ⟨hv.2.1, hv.1⟩) _ (mem_image_of_mem _ ⟨hv'.2.1, hv'.1⟩)

/-- **No oscillation at the end of the loop**: here the direction is used, through `LoopEnd`. -/
theorem osc_end (K : LoopEnd h) {s : ℝ≥0} {n : ℕ} (hn : Met h n) (hs : s ∈ Ioo (tS h n) (tE h n)) : Osc h s (tE h n) := fun ε hε => by
  set e := tE h n with he
  have F := fut_of_tour hs
  obtain ⟨δ, hδ, hl⟩ := (G.ext s).land (slow h e) hε
  obtain ⟨b, hb, r1, r2, r3⟩ := G.small_right F hδ
  obtain ⟨a, ha, h1⟩ : ∃ a < e, ∀ v ∈ Ioo a e, dist (slow h v) (slow h e) < δ := by
    obtain ⟨a, b', ⟨ha, hb'⟩, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨s, hs.2⟩ ⟨e + 1, lt_add_one e⟩).1
      (G.slow_continuous.tendsto e (ball_mem_nhds _ hδ))
    exact ⟨a, ha, fun v hv => hab ⟨hv.1, hv.2.trans hb'⟩⟩
  set a' := max a s with ha'
  have ha'e : a' < e := max_lt ha hs.2
  obtain ⟨l1, l2, l3⟩ := G.loop_piece K hn hs (a := a') (b := e) (le_max_right _ _) le_rfl (z := slow h e) (δ := δ)
    fun v hv => h1 v ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩
  have hbe : 0 < (b : ℝ) - e := sub_pos.2 (NNReal.coe_lt_coe.2 hb)
  have hae : 0 < (e : ℝ) - a' := sub_pos.2 (NNReal.coe_lt_coe.2 ha'e)
  obtain ⟨N, hNc, hNb, hNH, hNp, ⟨v1, hv1, hv1d, hv1N⟩, v2, hv2, hv2', hv2d, hv2N⟩ :=
    K n hn s hs (min δ (min (b - e) (e - a'))) (lt_min hδ (lt_min hbe hae))
  have hO1 := G.future_mem F hv1 (hNH hv1N) (disjoint_left.1 hNp hv1N)
  have hNO := G.Om_conn hNc hNH hNp hv1N hO1
  have hv1b : v1 < b := by
    have h2 := hv1d.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [NNReal.dist_eq] at h2
    exact NNReal.coe_lt_coe.1 (by linarith [le_abs_self ((v1 : ℝ) - e)])
  have hv2a : a' < v2 := by
    have h2 := hv2d.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [NNReal.dist_eq] at h2
    exact NNReal.coe_lt_coe.1 (by linarith [neg_abs_le ((v2 : ℝ) - e)])
  have hv1n : v1 ∈ newT h s := ⟨hs.2.trans hv1, hO1⟩
  -- the middle part
  set M := mg h s '' N with hM
  have hMc : IsPreconnected M := hNc.image _ ((G.ext s).gd.continuousOn.mono hNO)
  have hMH : M ⊆ Hbar := by rintro _ ⟨z, hz, rfl⟩; exact QuantumZipper.H_subset_Hbar ((G.ext s).gm (hNO hz))
  have hMz : ∀ w ∈ M, dist (mF h s w) (slow h e) < δ := by
    rintro _ ⟨z, hz, rfl⟩
    have : mF h s (mg h s z) = z := (G.ext s).Fg z (hNO hz)
    rw [this]; exact (mem_ball.1 (hNb hz)).trans_le (min_le_left _ _)
  set R := extendFrom (newT h s) (lft h s) '' Ioo e b with hR
  set L := lft h s '' Ioo a' e with hL
  have h1R : lft h s v1 ∈ R := ⟨v1, ⟨hv1, hv1b⟩, G.lft_ext hv1n⟩
  have hU : IsPreconnected ((L ∪ M) ∪ R) :=
    IsPreconnected.union (lft h s v1) (Or.inr (mem_image_of_mem _ hv1N)) h1R
      (IsPreconnected.union (lft h s v2) (mem_image_of_mem _ ⟨hv2a, hv2'⟩) (mem_image_of_mem _ hv2N) l1 hMc) r1
  have hall := hl _ (union_subset (union_subset l2 hMH) r2) hU (by
    rintro w ((hw | hw) | hw)
    exacts [l3 w hw, hMz w hw, r3 w hw])
  have hmem : ∀ v ∈ Ioo a' b ∩ newT h s, lft h s v ∈ (L ∪ M) ∪ R := fun v hv => by
    rcases lt_trichotomy v e with h2 | h2 | h2
    · exact Or.inl (Or.inl (mem_image_of_mem _ ⟨hv.1.1, h2⟩))
    · exfalso
      have h3 := (Om_sub s hv.2.2).2
      refine h3 (mem_pas.2 ⟨tS h n, hs.1.le, ?_⟩)
      rw [h2, he, G.slow_tE hn, tS, G.slow_sB]
    · exact Or.inr ⟨v, ⟨h2, hv.1.2⟩, G.lft_ext hv.2⟩
  exact ⟨Ioo a' b, Ioo_mem_nhds ha'e hb, fun v hv v' hv' => hall _ (hmem v hv) _ (hmem v' hv')⟩

/-- **Own futures at the good times.** -/
theorem ownFuture (K : LoopEnd h) {s : ℝ≥0} (h2 : ∀ n, Met h n → s ≠ tS h n) (S : ℝ) : IGBlueprint.Lib.N1_1.OwnFutureAt (cv h) S s := by
  obtain ⟨hcl, ho⟩ : Ici s ⊆ closure (newT h s) ∧ ∀ v ∈ Ici s, Osc h s v := by
    by_cases h1 : ∃ n, Met h n ∧ s ∈ Ioo (tS h n) (tE h n)
    · obtain ⟨n, hn, hs⟩ := h1
      have F := fut_of_tour hs
      have hnew : Ioo s (tE h n) ⊆ newT h s := fun v hv => ⟨hv.1, G.loop_new K hn hs hv⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases le_or_gt (tE h n) v with h3 | h3
        · exact G.closure_new F h3
        · refine closure_mono hnew ?_
          rw [closure_Ioo hs.2.ne]; exact ⟨hv, h3.le⟩
      · rcases lt_trichotomy (tE h n) v with h3 | h3 | h3
        · exact G.osc_late F h3
        · exact h3 ▸ G.osc_end K hn hs
        · rcases eq_or_lt_of_le (show s ≤ v from hv) with h4 | h4
          · exact h4 ▸ G.osc_start_loop K hn hs
          · exact G.osc_loop K hn hs ⟨h4, h3⟩
    · push Not at h1
      have F := fut_of_none h1 h2
      refine ⟨fun v hv => G.closure_new F hv, fun v hv => ?_⟩
      rcases eq_or_lt_of_le (show s ≤ v from hv) with h4 | h4
      · exact h4 ▸ G.osc_start F
      · exact G.osc_late F h4
  obtain ⟨h3, h4⟩ := G.ext_of_osc hcl ho
  have hm : ∀ u : ℝ, (s : ℝ) ≤ u → u.toNNReal ∈ Ici s := fun u hu => NNReal.le_toNNReal_of_coe_le hu
  refine ⟨fun u => extendFrom (newT h s) (lft h s) u.toNNReal, h3.comp continuous_real_toNNReal.continuousOn fun u hu => hm u hu.1,
    fun u hu => (h4 _ (hm u hu.1)).1, fun u hu => (h4 _ (hm u hu.1)).2⟩

/-- There are good times in every interval. -/
theorem exists_good {a b : ℝ≥0} (hab : a < b) : ∃ s ∈ Ioo a b, ∀ n, Met h n → s ≠ tS h n := by
  obtain ⟨v, hv⟩ := exists_between hab
  by_cases h1 : ∃ n, Met h n ∧ v = tS h n
  · obtain ⟨n, hn, rfl⟩ := h1
    obtain ⟨w, hw⟩ := exists_between (lt_min hv.2 (tS_lt_tE G.sep hn))
    refine ⟨w, ⟨hv.1.trans hw.1, hw.2.trans_le (min_le_left _ _)⟩, fun m hm he => ?_⟩
    have h2 : slowTrunk h w = contact h n := slowTrunk_tour ⟨hw.1.le, (hw.2.trans_le (min_le_right _ _)).le⟩
    have h3 : slowTrunk h w = contact h m := by rw [he, tS, slowTrunk_sB]
    obtain rfl := G.sep _ _ hn hm (h2.symm.trans h3)
    exact hw.1.ne' he
  · push Not at h1
    exact ⟨v, hv, h1⟩

/-- **Strict growth of the fillings.** -/
theorem fill_strict (K : LoopEnd h) {s t : ℝ≥0} (hst : s < t) : fillH (pas h s) < fillH (pas h t) := by
  obtain ⟨r, hr, hgood⟩ := G.exists_good hst
  have hmono : ∀ {a b : ℝ≥0}, a ≤ b → fillH (pas h a) ⊆ fillH (pas h b) := fun hab =>
    fillH_mono (image_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hab)))
  obtain ⟨v, hv, hvO⟩ : ∃ v ∈ Ioo r t, slow h v ∈ Om h r := by
    by_cases h1 : ∃ n, Met h n ∧ r ∈ Ioo (tS h n) (tE h n)
    · obtain ⟨n, hn, hs⟩ := h1
      obtain ⟨w, hw⟩ := exists_between (lt_min hr.2 hs.2)
      exact ⟨w, ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩, G.loop_new K hn hs ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩⟩
    · push Not at h1
      have F := fut_of_none h1 hgood
      obtain ⟨v, hv, hvH, hvp⟩ := G.dense_new F le_rfl hr.2
      exact ⟨v, hv, G.future_mem F hv.1 hvH hvp⟩
  refine ⟨hmono hst.le, fun hle => hvO.2 (hmono hr.1.le (hle ?_))⟩
  exact mem_fillH_of_mem_closure hvO.1 (subset_closure (mem_pas.2 ⟨v, hv.2.le, rfl⟩))

/-- **The driver on a bounded interval.** -/
theorem exists_driver (K : LoopEnd h) {S : ℝ} (hS : 0 < S) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 0 ∧ ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Icc 0 S) ∧ ContinuousOn σ (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, QuantumZipper.fwdHull W (σ t) = fillH (cv h '' Icc 0 t) := by
  refine IGBlueprint.Lib.N1_1.exists_loewner_of_dense hS G.cv_cont.continuousOn G.cv_zero (fun _ _ => G.cv_Hbar _) (fun s hs t ht hst => ?_)
    fun s hs δ hδ => ?_
  · have h1 := G.fill_strict K (s := ⟨s, hs.1⟩) (t := ⟨t, ht.1⟩) hst
    exact h1
  · rcases eq_or_lt_of_le hs.1 with h0 | h0
    · refine ⟨0, le_rfl, hs.1, by linarith, ?_⟩
      have := G.ownFuture K (s := 0) (fun n hn he => ?_) S
      · simpa using this
      · have h1 := (G.contact_pos hn).trans_le (le_sB (h := h) (contact h n))
        rw [← tS, ← he] at h1; exact lt_irrefl _ h1
    · have hlt : (⟨max 0 (s - δ), le_max_left _ _⟩ : ℝ≥0) < ⟨s, hs.1⟩ := max_lt h0 (by linarith)
      obtain ⟨r, hr, hgood⟩ := G.exists_good hlt
      have h1 : max 0 (s - δ) < (r : ℝ) := hr.1
      have h2 : (r : ℝ) < s := hr.2
      exact ⟨r, r.2, h2.le, by linarith [le_max_right 0 (s - δ)], G.ownFuture K hgood S⟩

end Good
end CriticalFK.P461
