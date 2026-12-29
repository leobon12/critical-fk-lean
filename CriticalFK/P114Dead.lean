import CriticalFK.P114Two
import CriticalFK.P114Creep

/-! P114: **a swallowed interval gives a recorded cut**, and so does every excursion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt IsGeneratingTrace)
open MoT.S15A1 (aft)

variable {d : MarkedD} {g : Geometry}

/-! ### The restarted trace -/

theorem restart_full {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w ⊤ η) (q : ℝ≥0) :
    ∃ η₂ : ℝ≥0 → ℂ, IsGeneratingTrace (InteractingSLE.Sec7.shiftNN w q) ⊤ η₂ ∧
      ∀ s : ℝ≥0, η (q + s) = extendFrom H (fwdMapInv (fun r : ℝ => w r.toNNReal) q) (η₂ s) := by
  obtain ⟨η₂, hη₂⟩ := InteractingSLE.Sec7.Positive.exists_isGeneratingTrace_shiftNN_of_isGeneratingTrace hw hw0 hη q
  have hwc : ContinuousOn w {s | (s : ℝ≥0∞) < ⊤} := hw.continuousOn
  have h₁ := InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hη hwc hw0 (σ := q) ENNReal.coe_lt_top
  have hwc' : ContinuousOn w {s | (s : ℝ≥0∞) < (q : ℝ≥0∞) + ⊤} := by rw [add_top]; exact hwc
  obtain ⟨hJ, -⟩ := h₁.join hwc' hw0 hη₂
  rw [add_top] at hJ
  refine ⟨η₂, hη₂, fun s => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · have hlim := h₁.2.2
    have hne : (𝓝[H] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H ▸ (show (0 : ℝ) ≤ (0 : ℂ).im by simp))
    rw [add_zero, hη₂.1]
    exact hlim.limUnder_eq.symm
  · have ht : q < q + s := lt_add_of_pos_right q (pos_iff_ne_zero.2 hs)
    rw [hη.eq_of_le hJ hwc hw0 le_top, InteractingSLE.Sec7.joinTrace_of_lt ht, add_tsub_cancel_left]

theorem aft_zero (r : ℝ≥0) (p : MoT.S15A22.Dr) : aft r p 0 = 0 := by rw [MoT.S15A1.aft_apply, add_zero, sub_self]

theorem ln_aft (hg : Nice g) (i : Bool) (r : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    ln (aft r (pr i g).1) s = sg i * shiftDrive (drv g) r s := by
  show (pr i g).1 (r + s.toNNReal) - (pr i g).1 r = sg i * (g.driver ((r : ℝ) + s).toNNReal - g.driver (r : ℝ).toNNReal)
  rw [(hg.pr i _).1, (hg.pr i _).1, Real.toNNReal_add r.coe_nonneg hs, Real.toNNReal_coe, mul_sub]

theorem alv_side (hg : Nice g) (i : Bool) (r : ℝ≥0) (y t : ℝ) :
    Alv (ln (aft r (pr i g).1)) y t ↔ Alv (shiftDrive (drv g) r) (sg i * y) t := by
  refine (exists_congr fun v => InteractingSLE.isForwardSol_congr_drive fun s hs => ln_aft hg i r hs).trans ?_
  cases i
  · simp only [sg, Bool.false_eq_true, ↓reduceIte, one_mul]; exact Iff.rfl
  · have := alv_neg (W := shiftDrive (drv g) r) (x := -y) (t := t)
    rw [neg_neg] at this
    simp only [sg, ↓reduceIte, neg_one_mul]; exact this

theorem swallow_side (hg : Nice g) (i : Bool) (r : ℝ≥0) (y t : ℝ) :
    RealSwallowAt (ln (aft r (pr i g).1)) y t ↔ RealSwallowAt (shiftDrive (drv g) r) (sg i * y) t :=
  and_congr_right fun _ => and_congr (forall₂_congr fun s _ => alv_side hg i r y s) (not_congr (alv_side hg i r y t))

/-- The trace after `r`, seen from one side. -/
theorem trace_side (hg : Nice g) (i : Bool) (r : ℝ≥0) : ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (aft r (pr i g).1) ⊤ η ∧
    ∀ s t, η s = η t → g.full (r + s) = g.full (r + t) := by
  obtain ⟨η, h1, h2⟩ := restart_full (pr i g).1.continuous (hg.pr0 i) (hg.prt i) r
  refine ⟨η, h1, fun s t e => (trc_eq i g).1 ?_⟩
  rw [h2, h2, e]

/-! ### Strictly increasing swallowing times are excluded -/

/-- Strictly increasing swallowing times survive a restart. -/
theorem Str.push {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {a b a' b' ρ : ℝ} (h : Str W a b) (ha : 0 ≤ a) (h1 : a < a')
    (h2 : a' < b') (h3 : b' < b) (hρ : 0 ≤ ρ) (hal : Alv W a' ρ) :
    0 < (fwdMap W ρ (a' : ℂ)).re ∧ (fwdMap W ρ (a' : ℂ)).re < (fwdMap W ρ (b' : ℂ)).re ∧
      Str (shiftDrive W ρ) (fwdMap W ρ (a' : ℂ)).re (fwdMap W ρ (b' : ℂ)).re := by
  set c : ℝ → ℝ := fun y => (fwdMap W ρ (y : ℂ)).re with hc
  have ha' : 0 < a' := ha.trans_lt h1
  have al : ∀ y, a' ≤ y → Alv W y ρ := fun y hy => alv_mono_pos hW hW0 hρ ha' hy hal
  have hmono : ∀ y y', a' ≤ y → y < y' → c y < c y' := fun y y' h1 h2 => by
    have := rl_lt hW hW0 false (ha'.trans_le h1) h2 hρ (by simpa [sg] using al y h1)
    simpa [rl, sg] using this
  have hlip : ∀ y y', a' ≤ y → y < y' → c y' - c y ≤ y' - y := fun y y' h1 h2 =>
    gap_le hW hW0 hρ (ha'.trans_le h1) h2 (al y h1) (al y' (h1.trans h2.le))
  have hcont : ContinuousOn c (Ici a') := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y hy y' hy' => ?_).continuousOn
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy y y' with k | rfl | k
    · have h1 := hmono y y' hy k; have h2 := hlip y y' hy k
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h1), abs_sub_comm, abs_of_pos (sub_pos.2 k)]; exact h2
    · simp
    · have h1 := hmono y' y hy' k; have h2 := hlip y' y hy' k
      rw [abs_of_pos (sub_pos.2 h1), abs_of_pos (sub_pos.2 k)]; exact h2
  have hsurj : ∀ q, c a' < q → q < c b' → ∃ y, a' < y ∧ y < b' ∧ c y = q := fun q h4 h5 => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc h2.le (hcont.mono fun z hz => hz.1) ⟨h4.le, h5.le⟩
    exact ⟨y, lt_of_le_of_ne hy.1 fun k => by rw [← k] at e; exact h4.ne e,
      lt_of_le_of_ne hy.2 fun k => by rw [k] at e; exact h5.ne e.symm, e⟩
  refine ⟨?_, hmono a' b' le_rfl h2, fun q q' q1 q2 q3 => ?_⟩
  · obtain ⟨v, hv⟩ := hal
    exact InteractingSLE.re_fwdMap_pos hW hW0 ha' hv ⟨hρ, le_rfl⟩
  obtain ⟨y, y1, y2, rfl⟩ := hsurj q q1 (q2.trans q3)
  obtain ⟨y', y1', y2', rfl⟩ := hsurj q' (q1.trans q2) q3
  have hyy : y < y' := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at q2; exact lt_irrefl _ q2
    · exact lt_asymm q2 (hmono y' y y1'.le k)
  obtain ⟨t, ht, a1, a2⟩ := h y y' (h1.trans y1) hyy (y2'.trans h3)
  have hρt : ρ ≤ t := by
    by_contra k
    exact a2 ((al y y1.le).le ht (not_le.1 k).le)
  refine ⟨t - ρ, sub_nonneg.2 hρt, ?_, fun k => a2 ?_⟩
  · rw [← alv_shift hW hW0 (ha'.trans y1') hρ (sub_nonneg.2 hρt) (al y' y1'.le), add_sub_cancel]; exact a1
  · rw [← alv_shift hW hW0 (ha'.trans y1) hρ (sub_nonneg.2 hρt) (al y y1.le), add_sub_cancel] at k; exact k

theorem Str.congr {W V : ℝ → ℝ} (e : ∀ t, 0 ≤ t → W t = V t) {a b : ℝ} (h : Str W a b) : Str V a b := by
  intro q q' h1 h2 h3
  obtain ⟨t, ht, t1, t2⟩ := h q q' h1 h2 h3
  have k : ∀ y, Alv W y t ↔ Alv V y t := fun y => exists_congr fun v => InteractingSLE.isForwardSol_congr_drive e
  exact ⟨t, ht, (k _).1 t1, fun k' => t2 ((k _).2 k')⟩

/-- After no time are the swallowing times of an interval strictly increasing. -/
theorem no_str (hg : Nice g) (hc : Calm g) (i : Bool) (r : ℝ≥0) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) :
    ¬ Str (ln (aft r (pr i g).1)) y₁ y₂ := by
  intro hS
  set w := aft r (pr i g).1 with hw
  have w0 : w 0 = 0 := aft_zero _ _
  obtain ⟨η, hη, hηi⟩ := trace_side hg i r
  have hZ : IsClosed {s : ℝ≥0 | r + s ∈ Zg g} := hg.closed.preimage (continuous_const.add continuous_id)
  have hcount := Str.lone w.continuous w0 hη hZ (fun s t hst hno u hu v hv huv => by
    have h1 := hηi u v huv
    have h2 : InjOn g.full (Icc (r + s) (r + t)) := hg.inj (by gcongr) (fun x hx k => by
      obtain ⟨y, rfl⟩ := exists_add_of_le (le_self_add.trans hx.1)
      exact hno y ⟨le_of_add_le_add_left hx.1, le_of_add_le_add_left hx.2⟩ k)
    have h3 : r + u = r + v := h2 ⟨by gcongr; exact hu.1, by gcongr; exact hu.2⟩ ⟨by gcongr; exact hv.1, by gcongr; exact hv.2⟩ h1
    exact add_left_cancel h3) h0 hS
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Ioo y₁ y₂, ∃ ρ : ℝ≥0, ρ ∈ {s : ℝ≥0 | r + s ∈ Zg g} ∧ Lone (fun s => w s.toNNReal) x ρ := by
    by_contra hn
    push Not at hn
    have hsub : Ioo y₁ y₂ ⊆ {x ∈ Ioo y₁ y₂ | ¬ ∃ ρ : ℝ≥0, ρ ∈ {s : ℝ≥0 | r + s ∈ Zg g} ∧ Lone (fun s => w s.toNNReal) x ρ} :=
      fun x hx => show x ∈ Ioo y₁ y₂ ∧ _ from ⟨hx, fun ⟨ρ, h1, h2⟩ => hn x hx ρ h1 h2⟩
    have hco : (Ioo y₁ y₂).Countable := hcount.mono hsub
    have h1 : (volume : Measure ℝ) (Ioo y₁ y₂) = 0 := hco.measure_zero volume
    rw [Real.volume_Ioo] at h1
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 h12)).ne' h1
  obtain ⟨ρ, hρZ, hL⟩ := hxn
  have hρ : 0 < ρ := by exact_mod_cast hL.1.1
  obtain ⟨m, hm⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_add_of_pos_right r hρ))
  obtain ⟨z1, z2, z3⟩ := hg.zt i (rationalTime m)
  have hle := z3 _ hρZ hm.2.le
  obtain ⟨σ, hσ⟩ := exists_add_of_le (hm.1.le.trans z2)
  have hσρ : σ ≤ ρ := by rw [hσ] at hle; exact le_of_add_le_add_left hle
  obtain ⟨b', hb1, hb2⟩ := exists_between hx.2
  obtain ⟨a', ha1, ha2⟩ := exists_between hb1
  have hal : Alv (ln w) a' σ := (hL.2 a' ha1).le σ.coe_nonneg (by exact_mod_cast hσρ)
  obtain ⟨c1, c2, c3⟩ := Str.push (ln_cont w) (ln_zero w0) hS h0 (hx.1.trans ha1) ha2 hb2 σ.coe_nonneg hal
  refine (hc i _ _ c1.le c2).2 m ((strQ_iff (aft_zero _ _) c1.le).2 (Str.congr (fun t ht => ?_) c3))
  show w ((σ : ℝ) + t).toNNReal - w (σ : ℝ).toNNReal = aft (zt i g (rationalTime m)) (pr i g).1 t.toNNReal
  rw [Real.toNNReal_add σ.coe_nonneg ht, Real.toNNReal_coe, hw, MoT.S15A1.aft_apply, MoT.S15A1.aft_apply, MoT.S15A1.aft_apply, hσ, add_assoc]
  ring

/-- **A swallowed interval contains two points swallowed at one time.** -/
theorem pair_of_dead (hg : Nice g) (hc : Calm g) (i : Bool) (r T : ℝ≥0) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂)
    (hdead : ∀ y ∈ Ioo y₁ y₂, ¬ Alv (shiftDrive (drv g) r) (sg i * y) T) :
    ∃ q q' : ℝ, ∃ ρ : ℝ≥0, y₁ < q ∧ q < q' ∧ q' < y₂ ∧ ρ ≤ T ∧ RealSwallowAt (shiftDrive (drv g) r) (sg i * q) ρ ∧
      RealSwallowAt (shiftDrive (drv g) r) (sg i * q') ρ := by
  by_contra hn
  push Not at hn
  refine no_str hg hc i r h0 h12 fun q q' h1 h2 h3 => ?_
  have hW : Continuous (ln (aft r (pr i g).1)) := ln_cont _
  have hW0 := ln_zero (aft_zero r (pr i g).1)
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.gen.drv_cont r
  have hS0 : shiftDrive (drv g) r 0 = 0 := by simp [shiftDrive]
  have hq := h0.trans_lt h1
  obtain ⟨σ, hσ, s1⟩ := exists_swallow hS hS0 i hq T.coe_nonneg (hdead q ⟨h1, h2.trans h3⟩)
  obtain ⟨σ', hσ', s2⟩ := exists_swallow hS hS0 i (hq.trans h2) T.coe_nonneg (hdead q' ⟨h1.trans h2, h3⟩)
  have hlt : σ < σ' := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at s2
      exact hn q q' ⟨σ, hσ.1.le⟩ h1 h2 h3 (by exact_mod_cast hσ.2) s1 s2
    · exact s2.2.2 (alv_mono hS hS0 i hσ'.1.le hq h2.le (s1.2.1 σ' ⟨hσ'.1.le, k⟩))
  exact ⟨σ, hσ.1.le, (alv_side hg i r _ _).2 (s2.2.1 σ ⟨hσ.1.le, hlt⟩), fun k => s1.2.2 ((alv_side hg i r _ _).1 k)⟩

/-- **A swallowed interval gives a recorded cut.** -/
theorem cut_of_dead (hd : Marks d) (hg : Nice g) (hc : Calm g) (γ : ℝ) (i : Bool) (r T : ℝ≥0) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁)
    (h12 : y₁ < y₂) (hdead : ∀ y ∈ Ioo y₁ y₂, ¬ Alv (shiftDrive (drv g) r) (sg i * y) T) :
    ∃ n x, rawCut γ d g n = some x ∧ r < x.time ∧ x.time ≤ r + T := by
  obtain ⟨q, q', ρ, h1, h2, -, h4, h5, h6⟩ := pair_of_dead hg hc i r T h0 h12 hdead
  obtain ⟨n, x, hx, e⟩ := cut_of_two hd hg.gen γ r i (h0.trans_lt h1) h2 h5 h6
  exact ⟨n, x, hx, by rw [e]; exact lt_add_of_pos_right r (by exact_mod_cast h5.1), by rw [e]; exact add_le_add_right h4 r⟩

/-- **Every excursion gives a recorded cut**, after each time before its end. -/
theorem loop_cut (hd : Marks d) (hg : Nice g) (hc : Calm g) (γ : ℝ) {n : ℕ} {a b : ℝ≥0} (hn : g.excursion n = some (a, b))
    (hab : g.full a = g.full b) {r : ℝ≥0} (har : a ≤ r) (hrb : r < b) :
    ∃ m x, rawCut γ d g m = some x ∧ r < x.time ∧ x.time ≤ b := by
  obtain ⟨r', h1, h2⟩ := exists_between hrb
  obtain ⟨T, rfl⟩ := exists_add_of_le h2.le
  have hT : 0 < T := by
    refine pos_iff_ne_zero.2 fun k => ?_
    rw [k, add_zero] at h2; exact lt_irrefl _ h2
  obtain ⟨-, -, l4⟩ := hg.loop n a _ hn
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.gen.drv_cont r'
  have hS0 : shiftDrive (drv g) r' 0 = 0 := by simp [shiftDrive]
  suffices hy : ∃ y : ℝ, y ≠ 0 ∧ ¬ Alv (shiftDrive (drv g) r') y T by
    obtain ⟨y, hy0, hy⟩ := hy
    obtain ⟨i, u, hu, rfl⟩ : ∃ i : Bool, ∃ u : ℝ, 0 < u ∧ y = sg i * u := by
      rcases lt_or_gt_of_ne hy0 with k | k
      · exact ⟨true, -y, neg_pos.2 k, by simp [sg]⟩
      · exact ⟨false, y, k, by simp [sg]⟩
    obtain ⟨m, x, hx, x1, x2⟩ := cut_of_dead hd hg hc γ i r' T le_rfl hu fun z hz k =>
      hy (alv_mono hS hS0 i T.coe_nonneg hz.1 hz.2.le k)
    exact ⟨m, x, hx, h1.trans x1, x2⟩
  by_contra hall
  push Not at hall
  obtain ⟨η, hη, hF⟩ := restart_full hg.gen.cont hg.gen.zero hg.gen.gen r'
  have hcη : Continuous (InteractingSLE.Sec7.shiftNN g.driver r') := by
    unfold InteractingSLE.Sec7.shiftNN; exact (hg.gen.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have h0η := InteractingSLE.Sec7.shiftNN_zero g.driver r'
  let g' : Geometry := ⟨η, fun _ => 0, InteractingSLE.Sec7.shiftNN g.driver r', fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none⟩
  have hg' : Gen g' := ⟨⟨IGBlueprint.Lib.N38_3Fin.gen_cont hη,
    InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hcη.continuousOn h0η⟩, hη.1, hcη, h0η, hη⟩
  have hs : ∀ t, 0 ≤ t → shiftDrive (drv g) r' t = drv g' t := fun t ht => by
    show g.driver ((r' : ℝ) + t).toNNReal - g.driver (r' : ℝ).toNNReal = g.driver (r' + t.toNNReal) - g.driver r'
    rw [Real.toNNReal_add r'.coe_nonneg ht, Real.toNNReal_coe]
  have him : 0 ≤ (η T).im := hg'.tame.2 T
  have hFT := hF T
  rw [← hab] at hFT
  rcases him.eq_or_lt with k | k
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, η T = x := ⟨(η T).re, Complex.ext rfl (by simpa using k.symm)⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have h3 := hF 0
      rw [hη.1, add_zero] at h3
      rw [hx, Complex.ofReal_zero, ← h3] at hFT
      have har' : a < r' := har.trans_lt h1
      exact l4 a ⟨le_rfl, har'.trans h2⟩ r' ⟨har'.le, h2⟩ har' hFT
    · have h3 := visit_closure hg' hT
      have h4 := (alv_iff hS hS0 hx0 T.coe_nonneg).1 (hall x hx0)
      rw [hull_congr hs, ← hx] at h4
      exact h4 h3
  · have hηH : η T ∈ H := k
    have hF' := InteractingSLE.isConformalBijection_fwdMapInv hg.gen.drv_cont hg.gen.drv_zero r'.coe_nonneg
    have e : g.full a = fwdMapInv (drv g) r' (η T) := by
      rw [hFT]; exact InteractingSLE.extendFrom_H_eq hF'.1.continuousOn hηH
    have h5 := (dom_bij hg.gen r').mapsTo hηH
    rw [← e] at h5
    exact h5.2 (trace_hull hg.gen (har.trans h1.le) h5.1)

end CriticalFK.P114
