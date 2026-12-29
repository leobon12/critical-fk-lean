import CriticalFK.P456GridA

/-! # P456, part 4. The limit of the grids: the two parts of the path are independent -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (shift back leftNeBot Loc Val BackAt FwdAt)
open S42 (IsCauchySide)

/-! ## Deterministic part -/

lemma lim_val (x : SP) {r : ℕ → ℝ≥0} {a : ℝ≥0} {v : ℝ} (hl : Tendsto r atTop (𝓝 a)) (hv : Tendsto (fun n => x.val (r n)) atTop (𝓝 v)) :
    x.val a = v ∨ (0 < a ∧ Function.leftLim x.val a = v) := by
  by_cases hf : ∃ᶠ n in atTop, r n < a
  · right
    obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hf
    have h0 : 0 < a := zero_le.trans_lt (hψ' 0)
    have := leftNeBot h0
    refine ⟨h0, tendsto_nhds_unique ((x.2.tendsto_nhdsLT_leftLim a).comp ?_) (hv.comp hψ.tendsto_atTop)⟩
    exact tendsto_nhdsWithin_iff.2 ⟨hl.comp hψ.tendsto_atTop, .of_forall hψ'⟩
  · left
    have hf' : ∀ᶠ n in atTop, a ≤ r n := by simpa using hf
    have h1 : Tendsto x.val (𝓝[≥] a) (𝓝 (x.val a)) := continuousWithinAt_Ioi_iff_Ici.1 (x.2.isRightContinuous a)
    exact tendsto_nhds_unique (h1.comp (tendsto_nhdsWithin_iff.2 ⟨hl, hf'⟩)) hv

lemma argmin_tendsto {s g : ℝ≥0} {y : SP} (h : At s y g) (hs : mn s y < y.val s) {u : ℕ → ℝ≥0} (hu : ∀ n, u n ≤ s)
    (hv : Tendsto (fun n => y.val (u n)) atTop (𝓝 (mn s y))) : Tendsto u atTop (𝓝 g) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, ha, φ, hφ, hl⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).tendsto_subseq fun n => ⟨zero_le, hu (ns n)⟩
  refine ⟨φ, ?_⟩
  have hag : a = g := by
    by_contra hne
    rcases lim_val y hl (hv.comp (hns.comp hφ.tendsto_atTop)) with h1 | ⟨h0, h1⟩
    · rcases eq_or_lt_of_le ha.2 with e | e
      · rw [e] at h1; exact hs.ne' h1
      · exact (h.gt a e hne).ne' h1
    · exact (h.gtl a h0 ha.2 hne).ne' h1
  rw [← hag]; exact hl

/-- Reading a piece at the dyadic times. -/
def Vr (e : E) : W := (e.1, fun m => e.2.val (dy m))

lemma meas_Vr : Measurable Vr := measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (meas_at _).comp measurable_snd)

lemma idx_div {n m : ℕ} (h : (Nat.unpair m).2 ≤ n) : ((idx n m : ℕ) : ℝ≥0) / 2 ^ n = dy m := by
  have e : dy m * 2 ^ n = (((Nat.unpair m).1 * 2 ^ (n - (Nat.unpair m).2) : ℕ) : ℝ≥0) := by
    rw [dy]; push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [idx, e, Nat.floor_natCast, ← e, mul_div_assoc, div_self (by positivity), mul_one]

lemma pow_tendsto : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
  have := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by
    rw [← NNReal.coe_lt_coe]; norm_num)
  refine this.congr fun n => ?_
  rw [div_pow, one_pow]

lemma dpre_congr {n k : ℕ} {S S' : ℕ → ℝ} (h : ∀ i ≤ k, S i = S' i) : dpre n k S = dpre n k S' := by
  have h1 := dj_mem k S
  have h2 := dj_mem k S'
  have he : dj k S = dj k S' := by
    refine le_antisymm (Nat.sInf_le ⟨h2.1, fun i hi => ?_⟩) (Nat.sInf_le ⟨h1.1, fun i hi => ?_⟩)
    · rw [h _ h2.1, h i hi]; exact h2.2 i hi
    · rw [← h _ h1.1, ← h i hi]; exact h1.2 i hi
  unfold dpre dcut
  rw [← he, h _ h1.1, h 0 (Nat.zero_le _)]
  congr 1
  funext m
  split_ifs with hm
  · rw [h _ (hm.le.trans h1.1)]
  · rfl

/-- **Convergence of the pieces read on the grids**, for samples at `θ n + i / 2^n`, up to a small constant `c n`. -/
theorem dpre_tendsto {s g : ℝ≥0} {y : SP} (h : At s y g) (hs : mn s y < y.val s) (hd : ∀ m, dy m ≠ g) {θ : ℕ → ℝ≥0} {k : ℕ → ℕ}
    {c : ℕ → ℝ} {S : ℕ → ℕ → ℝ} (hθ : ∀ n, θ n < 1 / 2 ^ n) (hk : ∀ n, θ n + k n / 2 ^ n ≤ s) (hk' : ∀ n, s < θ n + (k n + 1) / 2 ^ n)
    (hc : Tendsto c atTop (𝓝 0)) (hS : ∀ n, ∀ i ≤ k n, S n i = y.val (θ n + i / 2 ^ n) + c n) :
    Tendsto (fun n => dpre n (k n) (S n)) atTop (𝓝 (Vr (pre s y))) := by
  have hs0 : 0 < s := h.pos.trans h.lt
  have hθ0 : Tendsto θ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds pow_tendsto (fun _ => zero_le) fun n => (hθ n).le
  set J : ℕ → ℕ := fun n => dj (k n) (S n) with hJ
  have hJk : ∀ n, J n ≤ k n := fun n => (dj_mem _ _).1
  set u : ℕ → ℝ≥0 := fun n => θ n + J n / 2 ^ n with hu
  have hus : ∀ n, u n ≤ s := fun n => (by
    have := hJk n
    simp only [hu]
    gcongr : u n ≤ θ n + k n / 2 ^ n).trans (hk n)
  have hlow : ∀ n, mn s y ≤ y.val (u n) := fun n => by
    rcases eq_or_lt_of_le (hus n) with e | e
    · rw [e]; exact hs.le
    · exact mn_le e y
  have hval : Tendsto (fun n => y.val (u n)) atTop (𝓝 (mn s y)) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (hlow n), fun a ha => ?_⟩
    obtain ⟨r, hr, hra⟩ := exists_lt_of_mn hs0 ha
    have h1 : ∀ᶠ v in 𝓝[>] r, y.val v < a := (y.2.isRightContinuous r).tendsto.eventually (gt_mem_nhds hra)
    obtain ⟨b0, hb0, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hr).1 h1
    set b := min b0 s with hb
    have hrb : r < b := lt_min hb0 hr
    have h2 : ∀ᶠ n in atTop, (1 : ℝ≥0) / 2 ^ n < b - r := pow_tendsto.eventually (gt_mem_nhds (tsub_pos_of_lt hrb))
    filter_upwards [h2] with n hn
    have hp : (0 : ℝ≥0) < 2 ^ n := by positivity
    set i := ⌈(r - θ n) * 2 ^ n⌉₊ with hi
    set t := θ n + (i : ℝ≥0) / 2 ^ n with ht
    have e1 : r - θ n ≤ i / 2 ^ n := by rw [le_div_iff₀ hp]; exact Nat.le_ceil _
    have e2 : r ≤ t := by rw [ht, add_comm]; exact tsub_le_iff_right.1 e1
    have hlt : r + 1 / 2 ^ n < b := by rw [add_comm]; exact lt_tsub_iff_right.1 hn
    have e3 : t < b := by
      rcases le_or_gt r (θ n) with hle | hgt
      · have : i = 0 := by rw [hi, tsub_eq_zero_of_le hle, zero_mul, Nat.ceil_zero]
        rw [ht, this, Nat.cast_zero, zero_div, add_zero]
        exact (hθ n).trans (hn.trans_le tsub_le_self)
      · have h3 : (i : ℝ≥0) < (r - θ n) * 2 ^ n + 1 := Nat.ceil_lt_add_one zero_le
        have h4 : (i : ℝ≥0) / 2 ^ n < (r - θ n) + 1 / 2 ^ n := by
          rw [div_lt_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']; exact h3
        calc t < θ n + ((r - θ n) + 1 / 2 ^ n) := by rw [ht]; gcongr
          _ = r + 1 / 2 ^ n := by rw [← add_assoc, add_tsub_cancel_of_le hgt.le]
          _ < b := hlt
    have hik : i ≤ k n := by
      have h3 : θ n + (i : ℝ≥0) / 2 ^ n < θ n + (k n + 1) / 2 ^ n := (e3.trans_le (min_le_right _ _)).trans (hk' n)
      have h4 := lt_of_add_lt_add_left h3
      rw [div_lt_div_iff_of_pos_right hp] at h4
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    have h5 := (dj_mem (k n) (S n)).2 i hik
    rw [hS n _ (hJk n), hS n _ hik] at h5
    refine lt_of_le_of_lt (by simpa [hu, ht] using h5 : y.val (u n) ≤ y.val t) ?_
    rcases eq_or_lt_of_le e2 with e | e
    · rw [← e]; exact hra
    · exact hsub ⟨e, e3.trans_le (min_le_left _ _)⟩
  have hug : Tendsto u atTop (𝓝 g) := argmin_tendsto h hs hus hval
  have hJg : Tendsto (fun n => (J n : ℝ≥0) / 2 ^ n) atTop (𝓝 g) := by
    have h1 : Tendsto (fun n => u n - θ n) atTop (𝓝 (g - 0)) := hug.sub hθ0
    rw [tsub_zero] at h1
    exact h1.congr fun n => add_tsub_cancel_left _ _
  have hSJ : Tendsto (fun n => S n (J n)) atTop (𝓝 (mn s y)) := by
    have h1 := hval.add hc
    rw [add_zero] at h1
    exact h1.congr fun n => (hS n _ (hJk n)).symm
  have hr : ∀ τ : ℝ≥0, Tendsto (fun n => y.val (θ n + τ) + c n) atTop (𝓝 (y.val τ)) := by
    intro τ
    have h1 : Tendsto y.val (𝓝[≥] τ) (𝓝 (y.val τ)) := continuousWithinAt_Ioi_iff_Ici.1 (y.2.isRightContinuous τ)
    have h2 : Tendsto (fun n => θ n + τ) atTop (𝓝 τ) := by simpa using hθ0.add_const τ
    have h3 := (h1.comp (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun n => (le_add_self : τ ≤ θ n + τ)⟩)).add hc
    rw [add_zero] at h3
    exact h3
  have h0 : Tendsto (fun n => S n 0) atTop (𝓝 (y.val 0)) := (hr 0).congr fun n => by
    rw [hS n 0 (Nat.zero_le _), Nat.cast_zero, zero_div]
  have hg := h.gm_eq
  refine ((h0.sub hSJ).prodMk_nhds ?_).prodMk_nhds (tendsto_pi_nhds.2 fun m => ?_)
  · rw [hg]
    have := (NNReal.continuous_coe.tendsto g).comp hJg
    refine this.congr fun n => ?_
    simp [hJ]
  · change Tendsto _ _ (𝓝 ((cut (gm s y) (mn s y) y).val (dy m)))
    rw [hg]
    have hN : ∀ᶠ n in atTop, ((idx n m : ℕ) : ℝ≥0) / 2 ^ n = dy m :=
      (eventually_ge_atTop (Nat.unpair m).2).mono fun n hn => idx_div hn
    have hcmp : ∀ᶠ n in atTop, (idx n m < J n ↔ dy m < J n / 2 ^ n) := hN.mono fun n hn => by
      rw [← hn, div_lt_div_iff_of_pos_right (by positivity)]
      exact Nat.cast_lt.symm
    change Tendsto _ _ (𝓝 (if dy m < g then y.val (dy m) - mn s y else 0))
    rcases lt_or_gt_of_ne (hd m) with hlt | hgt
    · rw [ite_eq_left hlt]
      refine ((hr (dy m)).sub hSJ).congr' ?_
      filter_upwards [hN, hcmp, hJg.eventually (lt_mem_nhds hlt)] with n h1 h2 h3
      have h4 := h2.2 h3
      rw [ite_eq_left h4, hS n _ (h4.le.trans (hJk n)), h1]
    · rw [ite_eq_right (not_lt.2 hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hcmp, hJg.eventually (gt_mem_nhds hgt)] with n h2 h3
      rw [ite_eq_right fun h => absurd (h2.1 h) (not_lt.2 h3.le)]

/-! ## Good times -/

/-- What is needed of a path at a fixed time `s`. -/
structure Fix (s : ℝ≥0) (w : SP) : Prop where
  good : Good w
  loc : ¬ Loc w.val s
  cont : Function.leftLim w.val s = w.val s
  dyl : ∀ m, 0 < dy m → ¬ Loc w.val (dy m)
  dyc : ∀ m, Function.leftLim w.val (dy m) = w.val (dy m)

variable {μ : Measure SP}

lemma ae_fix (hμ : IsCauchySide μ) {s : ℝ≥0} (hs : 0 < s) : ∀ᵐ w ∂μ, Fix s w := by
  have h1 : ∀ᵐ w ∂μ, ∀ m, 0 < dy m → ¬ Loc w.val (dy m) := ae_all_iff.2 fun m => by
    by_cases h : 0 < dy m
    · exact (no_loc hμ h).mono fun w hw _ => hw
    · exact .of_forall fun w h' => absurd h' h
  filter_upwards [ae_good hμ, no_loc hμ hs, no_jump hμ s, h1, ae_all_iff.2 fun m => no_jump hμ (dy m)] with w a b c d e
  exact ⟨a, b, c, d, e⟩

lemma Fix.ne {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) : Function.leftLim w.val s ≠ mn s w := fun e =>
  h.loc ⟨mn s w, Or.inr e, Or.inl ⟨0, hs, fun _ hr => mn_le hr.2 w⟩⟩

lemma Fix.at {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) : ∃ g, At s w g := h.good.at hs (h.ne hs)

lemma Fix.lt {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) : mn s w < w.val s := by
  rw [← h.cont]; exact lt_of_le_of_ne (mn_le_left hs le_rfl w) (h.ne hs).symm

lemma Fix.dne {s g : ℝ≥0} {w : SP} (h : Fix s w) (hg : At s w g) (m : ℕ) : dy m ≠ g := by
  intro e
  refine h.dyl m (e ▸ hg.pos) ⟨mn s w, ?_, Or.inl ⟨0, e ▸ hg.pos, fun r hr => mn_le ?_ w⟩⟩
  · rw [e]; exact Or.inl hg.val
  · rw [e] at hr; exact hr.2.trans hg.lt

lemma stp_bounds (n : ℕ) (s : ℝ≥0) : (stp n s : ℝ≥0) / 2 ^ n ≤ s ∧ s < (stp n s + 1) / 2 ^ n := (stp_eq n s _).1 rfl

lemma stp_tendsto (s : ℝ≥0) : Tendsto (fun n => (stp n s : ℝ≥0) / 2 ^ n) atTop (𝓝 s) := by
  have h1 : Tendsto (fun n : ℕ => s - 1 / 2 ^ n) atTop (𝓝 (s - 0)) := tendsto_const_nhds.sub pow_tendsto
  rw [tsub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => (stp_bounds n s).1
  have h2 := (stp_bounds n s).2.le
  rw [add_div] at h2
  exact tsub_le_iff_right.2 h2

lemma V1_tendsto {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) :
    Tendsto (fun n => V1 n (s, w)) atTop (𝓝 (Vr (pre s w))) := by
  obtain ⟨g, hg⟩ := h.at hs
  refine dpre_tendsto hg (h.lt hs) (h.dne hg) (θ := fun _ => 0) (k := fun n => stp n s) (c := fun _ => 0) (S := fun n => sm n w)
    (fun n => by positivity) (fun n => ?_) (fun n => ?_) tendsto_const_nhds fun n i _ => ?_
  · rw [zero_add]; exact (stp_bounds n s).1
  · rw [zero_add]; exact (stp_bounds n s).2
  · rw [zero_add, add_zero]; rfl

lemma dy_pair (i n : ℕ) : dy (Nat.pair i n) = i / 2 ^ n := by rw [dy, Nat.unpair_pair]

lemma V2_tendsto {s : ℝ≥0} (hs : 0 < s) {w : SP} (h : Fix s w) (h' : Fix s (back s w)) :
    Tendsto (fun n => V2 n (s, w)) atTop (𝓝 (Vr (pre s (back s w)))) := by
  obtain ⟨g, hg⟩ := h'.at hs
  have hk : ∀ n, (stp n s : ℝ≥0) / 2 ^ n ≤ s := fun n => (stp_bounds n s).1
  have hc : Tendsto (fun n => w.val s - w.val (stp n s / 2 ^ n)) atTop (𝓝 0) := by
    have := leftNeBot hs
    have h1 : Tendsto w.val (𝓝[≤] s) (𝓝 (w.val s)) := by
      have h2 := w.2.tendsto_nhdsLT_leftLim s
      rw [h.cont] at h2
      exact continuousWithinAt_Iio_iff_Iic.1 h2
    have h3 := (h1.comp (tendsto_nhdsWithin_iff.2 ⟨stp_tendsto s, .of_forall hk⟩)).const_sub (w.val s)
    rw [sub_self] at h3
    exact h3
  refine dpre_tendsto hg (h'.lt hs) (h'.dne hg) (θ := fun n => s - stp n s / 2 ^ n) (k := fun n => stp n s)
    (c := fun n => w.val s - w.val (stp n s / 2 ^ n)) (S := fun n => Rv (stp n s) (sm n w)) (fun n => ?_) (fun n => ?_) (fun n => ?_) hc
    fun n i hi => ?_
  · rw [tsub_lt_iff_left (hk n), ← add_div]; exact (stp_bounds n s).2
  · rw [tsub_add_cancel_of_le (hk n)]
  · rw [add_div, ← add_assoc, tsub_add_cancel_of_le (hk n)]; exact lt_add_of_pos_right _ (by positivity)
  · have e0 : ((stp n s - i : ℕ) : ℝ≥0) / 2 ^ n + i / 2 ^ n = stp n s / 2 ^ n := by
      rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hi]
    have e1 : s - stp n s / 2 ^ n + i / 2 ^ n + ((stp n s - i : ℕ) : ℝ≥0) / 2 ^ n = s := by
      rw [add_assoc, add_comm ((i : ℝ≥0) / 2 ^ n), e0, tsub_add_cancel_of_le (hk n)]
    have hv : (back s w).val (s - stp n s / 2 ^ n + i / 2 ^ n) = w.val (((stp n s - i : ℕ) : ℝ≥0) / 2 ^ n) - w.val s := by
      rw [back_val_all]
      split_ifs with hlt
      · have e2 : s - (s - stp n s / 2 ^ n + i / 2 ^ n) = ((stp n s - i : ℕ) : ℝ≥0) / 2 ^ n := by
          rw [tsub_eq_iff_eq_add_of_le hlt.le, add_comm]; exact e1.symm
        have h3 := h.dyc (Nat.pair (stp n s - i) n)
        rw [dy_pair] at h3
        rw [e2, h3]
      · have e3 : s - stp n s / 2 ^ n + i / 2 ^ n = s := le_antisymm (le_self_add.trans_eq e1) (not_lt.1 hlt)
        rw [e3] at e1 ⊢
        rw [add_eq_left.1 e1]
    change sm n w (stp n s - i) - sm n w (stp n s) = _
    rw [hv]
    simp only [sm]
    ring

/-! ## The theorem -/

lemma indep_V (hμ : IsCauchySide μ) (n : ℕ) : IndepFun (V1 n) (V2 n) (PP μ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have h := grid_indep hμ n (measurable_one.indicator hA) (measurable_one.indicator hB)
  have e1 : ∀ {A : Set W} {V : ℝ≥0 × SP → W}, MeasurableSet A → Measurable V → ∫⁻ p, A.indicator 1 (V p) ∂PP μ = PP μ (V ⁻¹' A) := by
    intro A V hA hV
    rw [← lintegral_indicator_one (hV hA)]; rfl
  rw [e1 hA (meas_V1 n), e1 hB (meas_V2 n)] at h
  rw [← h, ← lintegral_indicator_one (((meas_V1 n) hA).inter ((meas_V2 n) hB))]
  refine lintegral_congr fun p => ?_
  rw [inter_indicator_one]; rfl

lemma meas_pre1 : Measurable fun p : ℝ≥0 × SP => pre p.1 p.2 := meas_pre' measurable_fst measurable_snd
lemma meas_pre2 : Measurable fun p : ℝ≥0 × SP => pre p.1 (back p.1 p.2) := meas_pre' measurable_fst (meas_back' measurable_fst measurable_snd)

lemma ex_pos : ∀ᵐ s ∂ex, 0 < s := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [leb]
  refine (ae_map_iff (p := fun s : ℝ≥0 => 0 < s) measurable_real_toNNReal.aemeasurable (measurableSet_lt measurable_const measurable_id)).2 ?_
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using Real.toNNReal_pos.2 hx

/-- Reversal at the independent time. -/
lemma back_PP (hμ : IsCauchySide μ) : MeasurePreserving (fun p : ℝ≥0 × SP => (p.1, back p.1 p.2)) (PP μ) (PP μ) := by
  have := hμ.prob
  have hm : Measurable fun p : ℝ≥0 × SP => (p.1, back p.1 p.2) := measurable_fst.prodMk (meas_back' measurable_fst measurable_snd)
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm]
  refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (Eq.trans ?_ (lintegral_prod _ hf.aemeasurable).symm)
  refine lintegral_congr fun s => ?_
  exact (back_mp hμ s).lintegral_comp (hf.comp measurable_prodMk_left)

lemma indep_Vr (hμ : IsCauchySide μ) : IndepFun (fun p : ℝ≥0 × SP => Vr (pre p.1 p.2)) (fun p => Vr (pre p.1 (back p.1 p.2))) (PP μ) := by
  have := hμ.prob
  have m1 : Measurable fun p : ℝ≥0 × SP => Vr (pre p.1 p.2) := meas_Vr.comp meas_pre1
  have m2 : Measurable fun p : ℝ≥0 × SP => Vr (pre p.1 (back p.1 p.2)) := meas_Vr.comp meas_pre2
  have hfix : ∀ᵐ p ∂PP μ, 0 < p.1 ∧ (Tendsto (fun n => V1 n p) atTop (𝓝 (Vr (pre p.1 p.2)))) ∧
      Tendsto (fun n => V2 n p) atTop (𝓝 (Vr (pre p.1 (back p.1 p.2)))) := by
    have ha : MeasurableSet {p : ℝ≥0 × SP | 0 < p.1 ∧ (Tendsto (fun n => V1 n p) atTop (𝓝 (Vr (pre p.1 p.2)))) ∧
        Tendsto (fun n => V2 n p) atTop (𝓝 (Vr (pre p.1 (back p.1 p.2))))} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_tendsto_fun (fun n => meas_V1 n) m1).inter (measurableSet_tendsto_fun (fun n => meas_V2 n) m2))
    rw [Measure.ae_prod_iff_ae_ae ha]
    filter_upwards [ex_pos] with s hs
    filter_upwards [ae_fix hμ hs, (back_mp hμ s).quasiMeasurePreserving.ae (ae_fix hμ hs)] with w h1 h2
    exact ⟨hs, V1_tendsto hs h1, V2_tendsto hs h1 h2⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable]
  have := (Measure.isProbabilityMeasure_map_iff (μ := PP μ) (m1.aemeasurable)).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := PP μ) (m2.aemeasurable)).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := PP μ) ((m1.prodMk m2).aemeasurable)).2 inferInstance
  refine Measure.eq_prod_of_integral_mul_boundedContinuousFunction fun f g => ?_
  rw [integral_map (m1.prodMk m2).aemeasurable (by fun_prop), integral_map m1.aemeasurable (by fun_prop), integral_map m2.aemeasurable (by fun_prop)]
  have hlim : ∀ {F : ℕ → ℝ≥0 × SP → ℝ} {F' : ℝ≥0 × SP → ℝ} (C : ℝ), (∀ n, Measurable (F n)) → (∀ n p, ‖F n p‖ ≤ C) →
      (∀ᵐ p ∂PP μ, Tendsto (fun n => F n p) atTop (𝓝 (F' p))) → Tendsto (fun n => ∫ p, F n p ∂PP μ) atTop (𝓝 (∫ p, F' p ∂PP μ)) :=
    fun C hF hb hl => tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hF n).aestronglyMeasurable) (integrable_const C)
      (fun n => .of_forall (hb n)) hl
  have l1 := hlim (F := fun n p => f (V1 n p)) ‖f‖ (fun n => f.continuous.measurable.comp (meas_V1 n)) (fun n p => f.norm_coe_le_norm _)
    (hfix.mono fun p hp => (f.continuous.tendsto _).comp hp.2.1)
  have l2 := hlim (F := fun n p => g (V2 n p)) ‖g‖ (fun n => g.continuous.measurable.comp (meas_V2 n)) (fun n p => g.norm_coe_le_norm _)
    (hfix.mono fun p hp => (g.continuous.tendsto _).comp hp.2.2)
  have l3 := hlim (F := fun n p => f (V1 n p) * g (V2 n p)) (‖f‖ * ‖g‖)
    (fun n => (f.continuous.measurable.comp (meas_V1 n)).mul (g.continuous.measurable.comp (meas_V2 n)))
    (fun n p => (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
    (hfix.mono fun p hp => ((f.continuous.tendsto _).comp hp.2.1).mul ((g.continuous.tendsto _).comp hp.2.2))
  refine tendsto_nhds_unique l3 ((l1.mul l2).congr fun n => ?_)
  exact (((indep_V hμ n).comp f.continuous.measurable g.continuous.measurable).integral_fun_mul_eq_mul_integral
    (f.continuous.measurable.comp (meas_V1 n)).aestronglyMeasurable (g.continuous.measurable.comp (meas_V2 n)).aestronglyMeasurable).symm

/-- The dyadic values determine a piece. -/
lemma comap_Vr : (inferInstance : MeasurableSpace E) ≤ MeasurableSpace.comap Vr inferInstance := by
  have h1 : Measurable[MeasurableSpace.comap Vr inferInstance] fun e : E => e.1 :=
    fun A hA => ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  have hd : ∀ m, Measurable[MeasurableSpace.comap Vr inferInstance] fun e : E => e.2.val (dy m) :=
    fun m A hA => ⟨(fun w : W => w.2 m) ⁻¹' A, ((measurable_pi_apply m).comp measurable_snd) hA, rfl⟩
  have h2 : ∀ t, Measurable[MeasurableSpace.comap Vr inferInstance] fun e : E => e.2.val t := by
    intro t
    have ht : ∀ n : ℕ, ((stp n t : ℝ≥0) + 1) / 2 ^ n = dy (Nat.pair (stp n t + 1) n) := fun n => by rw [dy_pair]; push_cast; rfl
    refine @measurable_of_tendsto_metrizable _ _ (MeasurableSpace.comap Vr inferInstance) _ _ _ _
      (fun n e => e.2.val (dy (Nat.pair (stp n t + 1) n))) _ (fun n => hd _) (tendsto_pi_nhds.2 fun e => ?_)
    refine (e.2.2.isRightContinuous t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩)
    · have h3 := (stp_tendsto t).add pow_tendsto
      rw [add_zero] at h3
      exact h3.congr fun n => by rw [← ht, add_div]
    · rw [← ht]; exact (stp_bounds n t).2
  have h3 : Measurable[MeasurableSpace.comap Vr inferInstance] fun e : E => e.2 := by
    have h4 : @Measurable E (ℝ≥0 → ℝ) (MeasurableSpace.comap Vr inferInstance) _ fun e => e.2.val :=
      (@measurable_pi_iff E ℝ≥0 (fun _ => ℝ) (MeasurableSpace.comap Vr inferInstance) _ _).2 h2
    rintro _ ⟨B, hB, rfl⟩
    exact h4 hB
  have h5 : Measurable[MeasurableSpace.comap Vr inferInstance] fun e : E => (e.1, e.2) := h1.prodMk h3
  intro A hA
  exact h5 hA

/-- The law of the piece before the minimum, up to an exponential time. -/
def pl (μ : Measure SP) : Measure E := (PP μ).map fun p => pre p.1 p.2

/-- **The parts before and after the minimum are independent and have one law** (the second part is read backwards). -/
theorem split (hμ : IsCauchySide μ) {F : E → E → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p, F (pre p.1 p.2) (pre p.1 (back p.1 p.2)) ∂PP μ = ∫⁻ e, ∫⁻ e', F e e' ∂pl μ ∂pl μ := by
  have := hμ.prob
  have hi : IndepFun (fun p : ℝ≥0 × SP => pre p.1 p.2) (fun p => pre p.1 (back p.1 p.2)) (PP μ) := by
    have h := indep_Vr hμ
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro A B hA hB
    obtain ⟨A', hA', rfl⟩ := comap_Vr A hA
    obtain ⟨B', hB', rfl⟩ := comap_Vr B hB
    exact h A' B' hA' hB'
  have e2 : (PP μ).map (fun p => pre p.1 (back p.1 p.2)) = pl μ := by
    have h := back_PP hμ
    rw [pl]
    conv_rhs => rw [← h.map_eq]
    rw [Measure.map_map meas_pre1 h.measurable]; rfl
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map meas_pre1.aemeasurable meas_pre2.aemeasurable).1 hi
  have : IsProbabilityMeasure (pl μ) := (Measure.isProbabilityMeasure_map_iff meas_pre1.aemeasurable).2 inferInstance
  rw [e2] at h3
  refine Eq.trans ?_ (lintegral_prod _ hF.aemeasurable)
  refine Eq.trans ?_ (congrArg (fun ν => ∫⁻ z, Function.uncurry F z ∂ν) h3)
  exact (lintegral_map hF (meas_pre1.prodMk meas_pre2)).symm

end CriticalFK.P456
