import CriticalFK.P466Stop

/-!
# The scene of a lifted path

A trace `η` of the half-plane, a chart `F` of a component of the complement of `Λ`, and a path `Z` with `F(Z s) = η s` after the time `T`.
At each time `t > T` with `Z t` in the open half-plane this is a scene `Scn`, with the driver of the path `Z` in the chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N79_1RulWst IGBlueprint.Lib.ExtYu
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.YuanCorollary13
open QuantumZipper (fwdHull fwdMap)
open IGBlueprint.Lib.N29_8Fin (cap_strict Run runPath ck kp ck_pos ck_mono ck_kp kp_ck ck_cont kp_mem kp_le run_valid run_inj)

local notation "QH" => QuantumZipper.H

theorem run_at {I : Set ℝ} {Z : ℝ → ℂ} (h : Run I Z) {t : ℝ} (ht : t ∈ I) : (runPath I Z).η (ck I Z t).toNNReal = Z t := by
  have h1 : (ck I Z t).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (ck_pos h ht)).ne'
  show (if _ = _ then _ else _) = _
  rw [if_neg h1, kp_ck h ht]

/-- The track of the path on its clock. -/
theorem run_track {T : ℝ} {Z : ℝ → ℂ} (h : Run (Ioi T) Z) {t : ℝ} (ht : T < t) :
    (runPath (Ioi T) Z).track (ck (Ioi T) Z t).toNNReal = insert 0 (Z '' Ioc T t) := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases eq_or_ne r 0 with h0 | h0
    · left; rw [h0]; exact (run_valid h).2.1
    · right
      have hr0 : 0 < r := pos_iff_ne_zero.2 h0
      refine ⟨kp (Ioi T) Z r, ⟨kp_mem h hr0, (kp_le h hr0 ht).2 ?_⟩, ?_⟩
      · exact (NNReal.coe_le_coe.2 hr.2).trans_eq (Real.coe_toNNReal _ (ck_pos h ht).le)
      · show _ = (if _ = _ then _ else _)
        rw [if_neg h0]
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le⟩, (run_valid h).2.1⟩
    · exact ⟨_, ⟨zero_le, Real.toNNReal_le_toNNReal ((ck_mono h).monotoneOn hr.1 ht hr.2)⟩, run_at h hr.1⟩

variable {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {F A : ℂ → ℂ} {Λ : Set ℂ} {T : ℝ≥0} {Z : ℝ → ℂ}

/-- **The scene.** -/
theorem mk_scn (hW : Continuous W) (hW0 : W 0 = 0) (hηc : Continuous η) (hηi : Function.Injective η)
    (htr : IsLoewnerTrace (rpath W) (fun r => η r.toNNReal)) (hgen : ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, η r ∈ QH)
    (hFd : DifferentiableOn ℂ F QH) (hFc : ContinuousOn F QuantumZipper.Hbar) (hFi : InjOn F QH)
    (thin : ∀ (p : ℂ) (a b : ℝ), a < b → ∃ x ∈ Ioo a b, F (x : ℂ) ≠ p)
    (comp : ∃ z₀ ∈ QH \ Λ, F '' QH = connectedComponentIn (QH \ Λ) z₀)
    (bdry : ∀ x : ℝ, x ≠ 0 → F x ∈ Λ ∪ {z : ℂ | z.im = 0}) (log : IsDerivLog F A QH)
    (hF0 : F 0 = η T) (hb : ∀ x : ℝ, F x ∉ F '' QH) (hold : ∀ r ≤ T, η r ∉ F '' QH)
    (hR : Run (Ioi (T : ℝ)) Z) (hval : ∀ r : ℝ, (T : ℝ) < r → F (Z r) = η r.toNNReal)
    {d : ℝ≥0 → ℝ} (hd : (runPath (Ioi (T : ℝ)) Z).driven d) {t : ℝ≥0} (hTt : T < t) (hZ : Z t ∈ QH) :
    ∃ (c : ℝ≥0) (v : ℝ≥0 → ℝ), (ck (Ioi (T : ℝ)) Z t).toNNReal ≤ c ∧ Fv (runPath (Ioi (T : ℝ)) Z) c v ∧
      (∀ r ≤ c, v ((runPath (Ioi (T : ℝ)) Z).cap r) = d r) ∧
      Scn (rpath W) t ((fun r : ℝ => η r.toNNReal) '' Icc 0 (t : ℝ)) (rpath v)
        ((runPath (Ioi (T : ℝ)) Z).cap (ck (Ioi (T : ℝ)) Z t).toNNReal)
        ((runPath (Ioi (T : ℝ)) Z).track (ck (Ioi (T : ℝ)) Z t).toNNReal) Λ F A := by
  set I : Set ℝ := Ioi (T : ℝ) with hI
  set a := runPath I Z with ha'
  have ha : a.valid := run_valid hR
  have hi : Function.Injective a.η := run_inj hR
  set k : ℝ → ℝ≥0 := fun u => (ck I Z u).toNNReal with hk
  have htI : (t : ℝ) ∈ I := by exact_mod_cast hTt
  set c : ℝ≥0 := k t + 1 with hc
  obtain ⟨v, ζ, hv, hζ, hζe, hvd⟩ := stopped ha hi hd c
  have hcs := cap_strict ha hi
  have htc : k t < c := lt_add_one _
  have hWc : Continuous (rpath W) := hW.comp continuous_real_toNNReal
  have hW0' : rpath W 0 = 0 := by simp [rpath, hW0]
  have hVc : Continuous (rpath v) := hv.cont.comp continuous_real_toNNReal
  have hV0 : rpath v 0 = 0 := by simp [rpath, hv.zero]
  have hηr : Continuous fun r : ℝ => η r.toNNReal := hηc.comp continuous_real_toNNReal
  have hηI : ∀ S : ℝ, InjOn (fun r : ℝ => η r.toNNReal) (Icc 0 S) := fun S x hx y hy h => by
    have := congrArg ((↑) : ℝ≥0 → ℝ) (hηi h)
    rwa [Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1] at this
  have hζI : InjOn ζ (Icc 0 (a.cap c : ℝ)) := fun x hx y hy h => by
    obtain ⟨r, hr, rfl⟩ := exists_time ha (T := c) hx
    obtain ⟨s, hs, rfl⟩ := exists_time ha (T := c) hy
    rw [hζe r hr, hζe s hs] at h
    rw [hi h]
  have hat : ∀ u ∈ I, a.η (k u) = Z u := fun u hu => run_at hR hu
  have hmaps : MapsTo F QH (QH \ Λ) := fun z hz => by
    obtain ⟨z₀, -, he⟩ := comp
    have : F z ∈ F '' QH := mem_image_of_mem F hz
    rw [he] at this
    exact connectedComponentIn_subset _ _ this
  have hkc : ContinuousAt k t :=
    continuous_real_toNNReal.continuousAt.comp ((ck_cont hR).continuousAt (isOpen_Ioi.mem_nhds htI))
  -- the points shortly after `t`
  have hsoon : ∀ᶠ u in 𝓝[>] (t : ℝ), (t : ℝ) < u ∧ k t < k u ∧ k u ≤ c := by
    have h1 : ∀ᶠ u in 𝓝[>] (t : ℝ), k u < c := (hkc.eventually (Iio_mem_nhds htc)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with u h2 h3
    have h3' : (t : ℝ) < u := h3
    have huI : u ∈ I := lt_trans htI h3'
    exact ⟨h3', (Real.toNNReal_lt_toNNReal_iff (ck_pos hR huI)).2 (ck_mono hR htI huI h3'), h2.le⟩
  have hin : ∀ u : ℝ, (t : ℝ) < u ∧ k t < k u ∧ k u ≤ c → Z u ∈ QH →
      Z u ∈ QH \ fwdHull (rpath v) (a.cap (k t)) ∧ F (Z u) ∈ QH \ fwdHull (rpath W) t := by
    rintro u ⟨h1, h2, h3⟩ hu
    have huI : u ∈ I := lt_trans htI h1
    constructor
    · have h5 := later_notMem hVc hV0 hζ hζI (a.cap (k t)).coe_nonneg (NNReal.coe_lt_coe.2 (hcs h2))
        (NNReal.coe_le_coe.2 (cap_mono ha h3)) (by rw [hζe _ h3, hat u huI]; exact hu)
      rwa [hζe _ h3, hat u huI] at h5
    · have h5 := later_notMem hWc hW0' htr (hηI u) t.coe_nonneg h1 le_rfl (by
        rw [← hval u huI]; exact (hmaps hu).1)
      rwa [← hval u huI] at h5
  set F₀ : Filter ℝ := 𝓝[>] (t : ℝ) ⊓ 𝓟 {u | Z u ∈ QH} with hF₀
  have hne : F₀.NeBot := by
    rw [hF₀, inf_principal_neBot_iff]
    intro U hU
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (t : ℝ))).1 hU
    obtain ⟨r, hr, h⟩ := hR.dense t u hu fun x hx => lt_of_lt_of_le htI hx.1
    exact ⟨r, hsub hr, h⟩
  have hall : ∀ᶠ u in F₀, ((t : ℝ) < u ∧ k t < k u ∧ k u ≤ c) ∧ Z u ∈ QH :=
    (hsoon.filter_mono inf_le_left).and ((eventually_principal.2 fun _ h => h : ∀ᶠ u in 𝓟 {u | Z u ∈ QH}, Z u ∈ QH).filter_mono inf_le_right)
  have hE2 : F '' a.track (k t) ⊆ (fun r : ℝ => η r.toNNReal) '' Icc 0 (t : ℝ) := by
    rw [run_track hR htI]
    rintro _ ⟨z, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · exact ⟨T, ⟨T.coe_nonneg, htI.le⟩, by simp only [Real.toNNReal_coe]; exact hF0.symm⟩
    · exact ⟨r, ⟨T.coe_nonneg.trans hr.1.le, hr.2⟩, (hval r hr.1).symm⟩
  have hbet := tip_between ha hi hd (t := k t) (by rw [hat _ htI]; exact hZ)
  have hsid := lft_rgt hv htc.le
  refine ⟨c, v, htc.le, hv, hvd, hWc, hW0', t.coe_nonneg, isCompact_Icc.image hηr, htr.2.2 t t.coe_nonneg, hVc, hV0,
    NNReal.coe_nonneg _, isCompact_Icc.image ha.1, ?_, (hv.hull _ htc.le).symm, ⟨0, ⟨le_rfl, zero_le⟩, ha.2.1⟩, hFd, hFc, hFi, thin, comp,
    bdry, log, hE2.trans subset_union_left, ?_, ?_, fun x v' hv' => ?_, fun _ => ?_, fun _ => ?_, fun _ => ⟨hE2, F₀.map Z, hne.map Z, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨r, -, rfl⟩; exact ha.2.2.1 r
  · rintro z ⟨⟨r, hr, rfl⟩, hz⟩
    simp only at hz ⊢
    have hTr : (T : ℝ) < r := by
      by_contra h
      exact hold r.toNNReal (Real.toNNReal_le_iff_le_coe.2 (not_lt.1 h)) hz
    rw [← hval r hTr] at hz ⊢
    refine mem_image_of_mem F ⟨by rw [run_track hR htI]; exact Or.inr ⟨r, ⟨hTr, hr.2⟩, rfl⟩, ?_⟩
    have h1 : 0 ≤ (Z r).im := by rw [← hat r hTr]; exact ha.2.2.1 _
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact absurd hz (by
        rw [show Z r = ((Z r).re : ℂ) from Complex.ext (by simp) (by simp [← h])]; exact hb _)
  · obtain ⟨u, h1, h2⟩ := hall.exists
    exact ⟨Z u, hin u h1 h2⟩
  · refine trace_not_alive hWc hW0' htr t.coe_nonneg (fun x y hx hxy hy => ?_) hv'
    obtain ⟨r, hr, h⟩ := hgen _ _ ((Real.toNNReal_lt_toNNReal_iff (hx.trans_lt hxy)).2 hxy)
    refine ⟨r, ⟨(Real.toNNReal_lt_iff_lt_coe hx).1 hr.1, (Real.lt_toNNReal_iff_coe_lt).1 hr.2⟩, ?_⟩
    simp only [Real.toNNReal_coe]; exact h
  · rw [hsid.1, hvd _ htc.le]; linarith [hbet.1]
  · rw [hsid.2, hvd _ htc.le]; linarith [hbet.2]
  · rw [eventually_map]; exact hall.mono fun u h => (hin u h.1 h.2).1
  · rw [tendsto_map'_iff]
    have h1 : Tendsto (fun u => (a.cap (k u) : ℝ)) F₀
        (𝓝[>] (a.cap (k t) : ℝ) ⊓ 𝓟 {r | ζ r ∈ QH \ fwdHull (rpath v) (a.cap (k t))}) := by
      refine tendsto_inf.2 ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, tendsto_principal.2 ?_⟩
      · exact ((NNReal.continuous_coe.comp (cap_cont ha)).continuousAt.comp hkc).tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
      · exact hall.mono fun u h => NNReal.coe_lt_coe.2 (hcs h.1.2.1)
      · exact hall.mono fun u h => by
          rw [mem_setOf_eq, hζe _ h.1.2.2, hat u (lt_trans htI h.1.1)]; exact (hin u h.1 h.2).1
    refine ((later_tendsto hVc hV0 hζ (a.cap (k t)).coe_nonneg).comp h1).congr' ?_
    filter_upwards [hall] with u h
    show fwdMap _ _ (ζ _) = fwdMap _ _ (Z u)
    rw [hζe _ h.1.2.2, hat u (lt_trans htI h.1.1)]
  · rw [tendsto_map'_iff]
    have h1 : Tendsto (fun u : ℝ => u) F₀ (𝓝[>] (t : ℝ) ⊓ 𝓟 {r | η r.toNNReal ∈ QH \ fwdHull (rpath W) t}) := by
      refine tendsto_inf.2 ⟨tendsto_id.mono_left inf_le_left, tendsto_principal.2 ?_⟩
      exact hall.mono fun u h => by
        rw [mem_setOf_eq, ← hval u (lt_trans htI h.1.1)]; exact (hin u h.1 h.2).2
    refine ((later_tendsto hWc hW0' htr t.coe_nonneg).comp h1).congr' ?_
    filter_upwards [hall] with u h
    show fwdMap _ _ (η u.toNNReal) = fwdMap _ _ (F (Z u))
    rw [hval u (lt_trans htI h.1.1)]

end CriticalFK.P466
