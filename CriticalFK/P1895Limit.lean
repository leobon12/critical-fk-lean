import CriticalFK.P1895Disk

/-! P1895: **the field of a disk is the limit in L² of the signed counts of the large loops** (`disk_l2`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1241 P203 P38 P201 P1165 P1166

/-- Addresses with small code and bounded length. -/
def bx (n N : ℕ) : Finset (List ℕ) :=
  ((Finset.range N).preimage Encodable.encode Encodable.encode_injective.injOn).filter fun u => u.length ≤ n + 1

theorem mem_bx {u : List ℕ} {n N : ℕ} : u ∈ bx n N ↔ Encodable.encode u < N ∧ u.length ≤ n + 1 := by simp [bx]

theorem sq_sum_le (a b : ℝ) : ENNReal.ofReal ((a + b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

theorem two_int {X : Type} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, 2 * ENNReal.ofReal (f x ^ 2) + 2 * ENNReal.ofReal (g x ^ 2) ∂μ = 2 * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ + 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  rw [lintegral_add_left ((hf.pow_const 2).ennreal_ofReal.const_mul _), lintegral_const_mul _ (hf.pow_const 2).ennreal_ofReal,
    lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal]

section
variable {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (χ : PlaneTest)

/-- Second moment of the weight of one slot. -/
def mom (U : Window) (c : ℝ) (r : ST3.Loop → ℝ) (u : List ℕ) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (sw (tr U c) (sn U c) r (Encodable.encode u) h ^ 2) ∂gffLaw U (fun _ => c)

/-- Generation sum. -/
def gen (U : Window) (c : ℝ) (χ : PlaneTest) (n : ℕ) (h : Fld U) : ℝ := generationScalar U c (asTest U χ) n (generationLayer U c n h)

variable (hF : S43.U6_1a) (hD : DiskSignFactorization)
include hU hF hD

theorem fairT : Fair (gffLaw U (fun _ => c)) (tr U c) (sn U c) := fair_field hF hD hU c

theorem gen_limit (hχ : tsupport χ ⊆ points U) {h : Fld U} (hf : Fine U c h) (n : ℕ) :
    Tendsto (fun N => ∑ u ∈ bx n N, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h) atTop (𝓝 (gen U c χ n h - c * mass χ)) := by
  have e : gen U c χ n h = ∫ z, layerMean U (generationLayer U c n h) z * χ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [clip_eq (mean_abs (generationBound_nonneg c n) (hf.good.bound n) z), Lib.N2_3.coe_asTest χ hχ]
  rw [e]
  refine (sum_tendsto hf hχ n (F := bx n) (fun N s hs => (mem_bx.1 hs).2) fun s _ hs => ?_).congr fun N =>
    Finset.sum_congr rfl fun u _ => (sw_node hU.2 hf χ u).symm
  filter_upwards [eventually_gt_atTop (Encodable.encode s)] with N hN using mem_bx.2 ⟨hN, hs⟩

theorem sum_moment {r : ST3.Loop → ℝ} (hr : Measurable r) {C : ℝ} (h : ∀ L, |r L| ≤ C) (F : Finset (List ℕ)) :
    ∫⁻ h, ENNReal.ofReal ((∑ u ∈ F, sw (tr U c) (sn U c) r (Encodable.encode u) h) ^ 2) ∂gffLaw U (fun _ => c) = ∑ u ∈ F, mom U c r u := by
  have := P201.gff_prob hU.2 c
  have hf := fairT hU c hF hD
  rw [orth hf hr h Encodable.encode_injective F, lintegral_finsetSum _ fun u _ => ((measurable_sw hf hr _).pow_const 2).ennreal_ofReal]
  rfl

theorem measurable_gen (n : ℕ) : Measurable (gen U c χ n) :=
  (measurable_generationScalar hU.2 c _ n).comp (generationLayer_reveals hF hU c n).meas

/-- The second moments of the generations are bounded. -/
theorem gen_moment : ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ n, ∫⁻ h, ENNReal.ofReal ((gen U c χ n h - c * mass χ) ^ 2) ∂gffLaw U (fun _ => c) ≤ K := by
  have := P201.gff_prob hU.2 c
  let φ := asTest U χ
  let μ := gffLaw U (fun _ => c)
  let q : ℕ → ℝ≥0∞ := fun n => ∫⁻ h, ENNReal.ofReal ((h φ - gen U c χ n h) ^ 2) ∂μ
  have hq : ∀ n, q n = ENNReal.ofReal (∫ h, gv (points (off U (generationLayer U c n h))) φ ∂μ) := fun n => by
    obtain ⟨h1, h2⟩ := generation_error_square hF hU c φ n
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => sq_nonneg _)]; rfl
  obtain ⟨M, hM⟩ := (generation_variance_integral_tendsto hF hU c φ).bddAbove_range
  have hqM : ∀ n, q n ≤ ENNReal.ofReal M := fun n => by rw [hq]; exact ENNReal.ofReal_le_ofReal (hM ⟨n, rfl⟩)
  have hgm := measurable_gen hU c χ hF hD
  have hφ : Measurable fun h : Fld U => h φ := meas_ev φ
  -- the zeroth generation is bounded
  let C0 : ℝ := generationBound c 0 * (∫ z, |φ z|) + |c * mass χ|
  have h0 : ∀ h, |gen U c χ 0 h - c * mass χ| ≤ C0 := fun h => by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    have hi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (hi.abs.const_mul _) (ae_of_all _ fun z => ?_)
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (clip_abs (generationBound_nonneg c 0) _) (abs_nonneg _)
  have h1 : ∫⁻ h, ENNReal.ofReal ((gen U c χ 0 h - c * mass χ) ^ 2) ∂μ ≤ ENNReal.ofReal (C0 ^ 2) := by
    refine (lintegral_mono fun h => ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.1 (h0 h)).1 (abs_le.1 (h0 h)).2)).trans ?_
    simp
  let K2 : ℝ≥0∞ := 2 * ENNReal.ofReal M + 2 * ENNReal.ofReal (C0 ^ 2)
  have h2 : ∫⁻ h, ENNReal.ofReal ((h φ - c * mass χ) ^ 2) ∂μ ≤ K2 := by
    calc _ ≤ ∫⁻ h, 2 * ENNReal.ofReal ((h φ - gen U c χ 0 h) ^ 2) + 2 * ENNReal.ofReal ((gen U c χ 0 h - c * mass χ) ^ 2) ∂μ := by
          refine lintegral_mono fun h => ?_
          have := sq_sum_le (h φ - gen U c χ 0 h) (gen U c χ 0 h - c * mass χ)
          rwa [sub_add_sub_cancel] at this
      _ = 2 * q 0 + 2 * ∫⁻ h, ENNReal.ofReal ((gen U c χ 0 h - c * mass χ) ^ 2) ∂μ := by
          exact two_int μ (f := fun h : Fld U => h φ - gen U c χ 0 h) (hφ.sub (hgm 0)) ((hgm 0).sub_const _)
      _ ≤ _ := add_le_add (mul_le_mul_right (hqM 0) _) (mul_le_mul_right h1 _)
  refine ⟨2 * ENNReal.ofReal M + 2 * K2, by simp [K2, ENNReal.mul_lt_top_iff, ENNReal.add_lt_top], fun n => ?_⟩
  calc _ ≤ ∫⁻ h, 2 * ENNReal.ofReal ((h φ - gen U c χ n h) ^ 2) + 2 * ENNReal.ofReal ((h φ - c * mass χ) ^ 2) ∂μ := by
        refine lintegral_mono fun h => ?_
        have := sq_sum_le (gen U c χ n h - h φ) (h φ - c * mass χ)
        rw [sub_add_sub_cancel, show (gen U c χ n h - h φ) ^ 2 = (h φ - gen U c χ n h) ^ 2 by ring] at this
        exact this
    _ = 2 * q n + 2 * ∫⁻ h, ENNReal.ofReal ((h φ - c * mass χ) ^ 2) ∂μ := by
        exact two_int μ (f := fun h : Fld U => h φ - gen U c χ n h) (hφ.sub (hgm n)) (hφ.sub_const _)
    _ ≤ _ := add_le_add (mul_le_mul_right (hqM n) _) (mul_le_mul_right h2 _)

/-- The second moments of all loops are summable. -/
theorem mom_summable (hχ : tsupport χ ⊆ points U) : ∑' u, mom U c (wt χ) u ≠ ∞ := by
  have := P201.gff_prob hU.2 c
  let μ := gffLaw U (fun _ => c)
  obtain ⟨K, hK, hKn⟩ := gen_moment hU c χ hF hD
  have hf := fairT hU c hF hD
  have hm := measurable_sw hf (measurable_wt χ)
  have key : ∀ n N, ∑ u ∈ bx n N, mom U c (wt χ) u ≤ K := fun n N => by
    refine le_trans ?_ (hKn n)
    have hmono : Monotone fun N => ∑ u ∈ bx n N, mom U c (wt χ) u := fun a b hab =>
      Finset.sum_le_sum_of_subset fun u hu => mem_bx.2 ⟨(mem_bx.1 hu).1.trans_le hab, (mem_bx.1 hu).2⟩
    refine hmono.ge_of_tendsto ?_ N
    simp_rw [← sum_moment hU c hF hD (measurable_wt χ) (abs_wt χ)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ((((n + 1 : ℕ) + 1) * bd χ) ^ 2))
      (fun N => ((Finset.measurable_fun_sum _ fun u _ => hm _).pow_const 2).ennreal_ofReal) (fun N => ?_) (by simp) ?_
    · filter_upwards [ae_fine hF hU c] with h hh
      have h1 := abs_le.1 (sum_bounded hU.2 hh χ (n := n + 1) (bx n N) fun u hu => (mem_bx.1 hu).2)
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' h1.1 h1.2)
    · filter_upwards [ae_fine hF hU c] with h hh
      exact ENNReal.tendsto_ofReal ((gen_limit hU c χ hF hD hχ hh n).pow 2)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine ne_top_of_le_ne_top hK.ne (iSup_le fun S => ?_)
  obtain ⟨n, hn⟩ := (S.image List.length).bddAbove
  obtain ⟨N, hN⟩ := (S.image Encodable.encode).bddAbove
  refine (Finset.sum_le_sum_of_subset fun u hu => mem_bx.2 ⟨?_, ?_⟩).trans (key n (N + 1))
  · exact Nat.lt_succ_of_le (hN (Finset.mem_image_of_mem _ hu))
  · exact (hn (Finset.mem_image_of_mem _ hu)).trans (Nat.le_succ _)

/-- The small loops have small second moments. -/
theorem small_moment (hχ : tsupport χ ⊆ points U) :
    Tendsto (fun k : ℕ => ∑' u, mom U c (wtS χ (1 / ((k : ℝ) + 1))) u) atTop (𝓝 0) := by
  have := P201.gff_prob hU.2 c
  let μ := gffLaw U (fun _ => c)
  have hf := fairT hU c hF hD
  have hle : ∀ ε L, |wtS χ ε L| ≤ |wt χ L| := fun ε L => by unfold wtS; split_ifs <;> simp
  have hsw : ∀ ε n h, sw (tr U c) (sn U c) (wtS χ ε) n h ^ 2 ≤ sw (tr U c) (sn U c) (wt χ) n h ^ 2 := fun ε n h => by
    unfold sw; split_ifs
    · rw [← sq_abs, ← sq_abs (_ * wt χ _), abs_mul, abs_mul, abs_sg, one_mul, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle _ _) 2
    · exact le_rfl
  have h1 : ∀ u, Tendsto (fun k : ℕ => mom U c (wtS χ (1 / ((k : ℝ) + 1))) u) atTop (𝓝 0) := fun u => by
    have h2 : (0 : ℝ≥0∞) = ∫⁻ h : Fld U, 0 ∂μ := by simp
    rw [h2]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (bd χ ^ 2))
      (fun k => ((measurable_sw hf (measurable_wtS χ _) _).pow_const 2).ennreal_ofReal) (fun k => ae_of_all _ fun h => ?_) (by simp) ?_
    · have h3 := abs_le.1 (abs_sw_le (T := tr U c) (σ := sn U c) (bd_nonneg χ) (abs_wtS χ (1 / ((k : ℝ) + 1))) (Encodable.encode u) h)
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' h3.1 h3.2)
    · filter_upwards [ae_fine hF hU c] with h hh
      refine tendsto_const_nhds.congr' ?_
      by_cases hu : u ≠ [] ∧ ActiveNode U c h u
      · have hd : 0 < (nodeWall U c h u).loop.diameter := P38.simple_loop_positive_diameter (good_valid hU.2 hh.good hu.1 hu.2).1
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)] with k hk
        have e1 : slotLoop (tr U c h) (Encodable.encode u) = (nodeWall U c h u).loop := slot_loop hu
        unfold sw
        rw [e1, wtS, ite_eq_right (not_lt.2 hk.le)]; simp
      · refine Eventually.of_forall fun k => ?_
        have e0 : ¬ (tr U c h (Encodable.encode u)).isSome := fun h' => hu ((slot_iff u).1 h')
        have e1 : sw (tr U c) (sn U c) (wtS χ (1 / ((k : ℝ) + 1))) (Encodable.encode u) h = 0 := ite_eq_right e0
        dsimp only; rw [e1]; simp
  have h2 : (0 : ℝ≥0∞) = ∫⁻ u : List ℕ, 0 ∂Measure.count := by simp
  simp_rw [← lintegral_count]
  rw [h2]
  refine tendsto_lintegral_of_dominated_convergence (mom U c (wt χ)) (fun _ => measurable_of_countable _)
    (fun k => ae_of_all _ fun u => lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hsw _ _ _)) ?_ (ae_of_all _ h1)
  rw [lintegral_count]
  exact mom_summable hU c χ hF hD hχ

/-- **The field of the disk is the limit of the signed counts.** -/
theorem disk_bound {p : Bool} (hv : ∀ᵐ h ∂gffLaw U (fun _ => c), ValidSystem p (signedDiskSystem U c h)) (hχ : tsupport χ ⊆ points U) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ h, ENNReal.ofReal ((h (asTest U χ) - c * mass χ - cut χ ε (signedDiskSystem U c h)) ^ 2) ∂gffLaw U (fun _ => c) ≤
      ∑' u, mom U c (wtS χ ε) u := by
  have := P201.gff_prob hU.2 c
  let φ := asTest U χ
  let μ := gffLaw U (fun _ => c)
  have hf := fairT hU c hF hD
  have hm := measurable_sw hf (measurable_wt χ)
  have hmS := measurable_sw hf (measurable_wtS χ ε)
  -- part of the large loops up to a depth
  let D : ℕ → ℕ → Fld U → ℝ := fun n N h => ∑ u ∈ bx n N, sw (tr U c) (sn U c) (wtS χ ε) (Encodable.encode u) h
  have hDm : ∀ n N, Measurable (D n N) := fun n N => Finset.measurable_fun_sum _ fun u _ => hmS _
  have hDb : ∀ n N, ∫⁻ h, ENNReal.ofReal (D n N h ^ 2) ∂μ ≤ ∑' u, mom U c (wtS χ ε) u := fun n N => by
    rw [sum_moment hU c hF hD (measurable_wtS χ ε) (abs_wtS χ ε)]; exact ENNReal.sum_le_tsum _
  -- diagonal choice
  obtain ⟨ns, hns, hrec⟩ := (generation_error_tendstoInMeasure hF hU c φ).exists_seq_tendsto_ae
  have step : ∀ n, TendstoInMeasure μ (fun N h => (∑ u ∈ bx n N, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h) - (gen U c χ n h - c * mass χ)) atTop fun _ => 0 := fun n => by
    refine tendstoInMeasure_of_tendsto_ae (fun N => ((Finset.measurable_fun_sum _ fun u _ => hm _).sub ((measurable_gen hU c χ hF hD n).sub_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_fine hF hU c] with h hh
    simpa using (gen_limit hU c χ hF hD hχ hh n).sub_const (gen U c χ n h - c * mass χ)
  have hch : ∀ j : ℕ, ∃ N, j ≤ N ∧ μ {h : Fld U | 1 / ((j : ℝ) + 1) ≤ |(∑ u ∈ bx (ns j) N, sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h) - (gen U c χ (ns j) h - c * mass χ)|} ≤ (1 / 2) ^ j := fun j => by
    have h1 := (tendstoInMeasure_iff_norm.1 (step (ns j))) (1 / ((j : ℝ) + 1)) (by positivity)
    have h2 := h1.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2) ^ j from ENNReal.pow_pos (by simp) j))
    obtain ⟨N, h3, h4⟩ := (h2.and (eventually_ge_atTop j)).exists
    exact ⟨N, h4, by simpa using h3⟩
  choose N hN1 hN2 using hch
  have hBC : ∀ᵐ h ∂μ, ∀ᶠ j : ℕ in atTop, h ∉ {h : Fld U | 1 / ((j : ℝ) + 1) ≤ |(∑ u ∈ bx (ns j) (N j), sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h) - (gen U c χ (ns j) h - c * mass χ)|} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hN2))
    rw [ENNReal.tsum_geometric]; norm_num
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun j => D (ns j) (N j) h) atTop (𝓝 (h φ - c * mass χ - cut χ ε (signedDiskSystem U c h))) := by
    filter_upwards [hBC, hrec, ae_fine hF hU c, hv] with h h1 h2 hh hvh
    have h3 : Tendsto (fun j => ∑ u ∈ bx (ns j) (N j), sw (tr U c) (sn U c) (wt χ) (Encodable.encode u) h) atTop (𝓝 (h φ - c * mass χ)) := by
      have h4 : Tendsto (fun j => gen U c χ (ns j) h - c * mass χ) atTop (𝓝 (h φ - c * mass χ)) := by
        have h0 : Tendsto (fun _ : ℕ => h φ) atTop (𝓝 (h φ)) := tendsto_const_nhds
        have h5 := h0.sub h2
        simp only [sub_sub_cancel, sub_zero] at h5
        exact h5.sub_const _
      refine (tendsto_iff_of_dist ?_).2 h4
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [h1] with j hj
      rw [Real.dist_eq]; exact (not_le.1 hj).le
    refine (h3.sub_const (cut χ ε (signedDiskSystem U c h))).congr' ?_
    have hfin := big_finite hvh hε
    have h6 : ∀ᶠ j in atTop, ∀ u ∈ hfin.toFinset, u ∈ bx (ns j) (N j) := by
      refine (Finset.eventually_all _).2 fun u _ => ?_
      filter_upwards [eventually_gt_atTop (Encodable.encode u), eventually_ge_atTop u.length] with j a b
      exact mem_bx.2 ⟨a.trans_le (hN1 j), by have := hns.id_le j; simp only [id] at this; omega⟩
    filter_upwards [h6] with j hj
    rw [cut_node hU.2 hh χ (bx (ns j) (N j)) fun u hu => hj u (hfin.mem_toFinset.2 hu)]
    simp only [sub_sub_cancel]; rfl
  calc _ = ∫⁻ h, liminf (fun j => ENNReal.ofReal (D (ns j) (N j) h ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with h hh
        exact (ENNReal.tendsto_ofReal (hh.pow 2)).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ h, ENNReal.ofReal (D (ns j) (N j) h ^ 2) ∂μ) atTop := lintegral_liminf_le fun j => ((hDm _ _).pow_const 2).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun j => hDb _ _)

theorem disk_l2 {p : Bool} (hv : ∀ᵐ h ∂gffLaw U (fun _ => c), ValidSystem p (signedDiskSystem U c h)) (hχ : tsupport χ ⊆ points U) :
    Tendsto (fun k : ℕ => ∫⁻ h, ENNReal.ofReal ((h (asTest U χ) - c * mass χ - cut χ (1 / ((k : ℝ) + 1)) (signedDiskSystem U c h)) ^ 2) ∂gffLaw U (fun _ => c)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (small_moment hU c χ hF hD hχ) (fun _ => zero_le) fun k =>
    disk_bound hU c χ hF hD hv hχ (by positivity)

end
end CriticalFK.P1895
