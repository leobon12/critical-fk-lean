import CriticalFK.P114Coord
import CriticalFK.P114Two
import CriticalFK.P114Untouched

/-! P114: **labels in the coordinates of the half-plane.** The tip has coordinate `0`, the target is at infinity, side
`i` is the half-line of the points `sg i * w`, `w > 0`; the labels of a side decrease strictly in `w`. The trace after a
state approaches a point of the boundary only if the flow after this state swallows its coordinate. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- The chart of the state at `s` is `a z + b` over the Loewner chart. -/
structure Aff (d : MarkedD) (g : Geometry) (s : ℝ≥0) (a b : ℝ) : Prop where
  pos : 0 < a
  inv : ∀ z ∈ H, inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z)) = tgt d g s * S04.cayley (a * z + b)
  map : ∀ z ∈ H, tch d g s (tgt d g s * S04.cayley (a * z + b)) = Ma d (fwdMapInv (drv g) s z)

theorem exists_aff (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : ∃ a b, Aff d g s a b := by
  obtain ⟨a, b, h1, h2⟩ := chart_affine hd hg s
  exact ⟨a, b, h1, fun z hz => (h2 z hz).1, fun z hz => (h2 z hz).2⟩

theorem cayley_at (x : ℝ) : ContinuousAt S04.cayley (x : ℂ) := by
  unfold S04.cayley
  refine (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) ?_
  intro h; have := congrArg Complex.im h; simp at this

variable {s : ℝ≥0} {a b : ℝ}

/-- Along the half-plane the chart tends to the point of the circle. -/
theorem Aff.lim (_ : Aff d g s a b) {ι : Type*} {l : Filter ι} {f : ι → ℂ} {y : ℝ} (hf : Tendsto f l (𝓝 (y : ℂ))) :
    Tendsto (fun n => tgt d g s * S04.cayley (a * f n + b)) l (𝓝 (pp (tgt d g s) (a * y + b))) := by
  have h1 : Tendsto (fun n => (a : ℂ) * f n + b) l (𝓝 ((a * y + b : ℝ) : ℂ)) := by
    push_cast; exact (hf.const_mul _).add_const _
  exact ((cayley_at _).tendsto.comp h1).const_mul _

/-- **The tip has coordinate `0`.** -/
theorem tip_eq (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) : (stateAt γ d g s).source = pp (tgt d g s) b := by
  have hz : ∀ n : ℕ, Complex.I / ((n : ℂ) + 1) ∈ H := fun n => by
    show 0 < (Complex.I / ((n : ℂ) + 1)).im
    have e : Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
  have h1 : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 ((0 : ℝ) : ℂ)) := by
    have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
    rw [Complex.ofReal_zero, zero_mul] at h2
    rw [Complex.ofReal_zero]
    refine h2.congr fun n => ?_
    push_cast; ring
  have h3 := hA.lim h1
  rw [mul_zero, zero_add] at h3
  show tipPrime d g s (tch d g s) = _
  unfold tipPrime
  refine (h3.congr fun n => ?_).limUnder_eq
  have h4 : 0 ≤ (fwdMapInv (drv g) s (Complex.I / ((n : ℂ) + 1))).im := le_of_lt ((dom_bij hg s).mapsTo (hz n)).1
  rw [show (fun u : ℝ => g.driver u.toNNReal) = drv g from rfl, ma_chart hd h4]
  exact (hA.inv _ (hz n)).symm

/-! ### The trace after a state -/

/-- After `s` the trace in the coordinates of the state lies in the hull of the shifted driver. -/
theorem hull_after (hg : Gen g) {s t u : ℝ≥0} (hsu : s ≤ u) (htu : t ≤ u) (h : g.full t ∈ dom g s) :
    fwdMap (drv g) s (g.full t) ∈ fwdHull (shiftDrive (drv g) s) ((u : ℝ) - s) := by
  by_contra hn
  have hW := hg.drv_cont
  have hS := QuantumZipper.RS.continuous_shiftDrive hW s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  have hT : (0 : ℝ) ≤ (u : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hsu)
  have h1 := (P106.fwd_bij hg s).mapsTo h
  have h2 : fwdMap (drv g) s (g.full t) ∈ H \ fwdHull (shiftDrive (drv g) s) ((u : ℝ) - s) := ⟨h1, hn⟩
  have h3 := QuantumZipper.FwdHolo.mapsTo_fwdMap hS hT h2
  have h4 := QuantumZipper.RS.fwdMapInv_add_shift hW hg.drv_zero s.coe_nonneg hT h3
  rw [Lib.N5_4Fin.fwdMapInv_fwdMap hS hS0 hT h2, Lib.N5_4Fin.fwdMapInv_fwdMap hW hg.drv_zero s.coe_nonneg h, add_sub_cancel] at h4
  have h5 := P106.inv_mem hg u h3
  rw [h4] at h5
  exact h5.2 (trace_hull hg htu h5.1)

/-- **A touched point is swallowed.** -/
theorem touch_dead (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) {u : ℝ≥0} (hsu : s ≤ u) {y : ℝ} (hy : y ≠ 0)
    (h : pp (tgt d g s) (a * y + b) ∈ closure (IGBlueprint.D ∩ tch d g s ⁻¹' (parentTrace d g '' Ioc s u))) :
    ¬ Alv (shiftDrive (drv g) s) y ((u : ℝ) - s) := by
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  rw [alv_iff hS hS0 hy (sub_nonneg.2 (NNReal.coe_le_coe.2 hsu)), not_not]
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 h
  choose t ht1 ht2 using fun n => (hz n).2
  have hch := tch_cht hd hg.tame hg.full0 s
  -- the points of the trace in the half-plane
  have hdom : ∀ n, g.full (t n) ∈ dom g s := fun n => by
    have h1 := hch.bij.mapsTo (hz n).1
    rw [← ht2 n, target_ma hd hg s, ma_trace hd hg.tame] at h1
    obtain ⟨w, hw, e⟩ := h1
    rwa [ma_inj hd (show 0 ≤ w.im from le_of_lt hw.1) (hg.tame.2 _) e] at hw
  let ζ : ℕ → ℂ := fun n => fwdMap (drv g) s (g.full (t n))
  have hζH : ∀ n, ζ n ∈ H := fun n => (P106.fwd_bij hg s).mapsTo (hdom n)
  have hζ : ∀ n, ζ n ∈ fwdHull (shiftDrive (drv g) s) ((u : ℝ) - s) := fun n => hull_after hg hsu (ht1 n).2 (hdom n)
  have hzζ : ∀ n, z n = tgt d g s * S04.cayley (a * ζ n + b) := fun n => by
    rw [← hA.inv _ (hζH n)]
    show _ = inverseChart _ (Ma d (fwdMapInv (drv g) s (fwdMap (drv g) s (g.full (t n)))))
    rw [Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg (hdom n), ← ma_trace hd hg.tame, ht2 n]
    have h1 := hch.bij.mapsTo (hz n).1
    have h2 := P112.inv_spec (isChart hch) h1
    exact (hch.bij.injOn h2.1 (hz n).1 h2.2).symm
  have ha := hA.pos.ne'
  have h0 := star_mul ht
  have hback : ∀ n, ζ n = (S04.uncayley ((starRingEnd ℂ) (tgt d g s) * z n) - b) / a := fun n => by
    rw [hzζ n, ← mul_assoc, h0, one_mul, P101.uncayley_cayley, add_sub_cancel_right, mul_div_cancel_left₀]
    · exact_mod_cast ha
    · have : 0 < (ζ n).im := hζH n
      simp; exact (mul_pos hA.pos this).le
  have hlim : Tendsto ζ atTop (𝓝 (y : ℂ)) := by
    have h1 : Tendsto (fun n => (starRingEnd ℂ) (tgt d g s) * z n) atTop (𝓝 (S04.cayley ((a * y + b : ℝ) : ℂ))) := by
      have := hzl.const_mul ((starRingEnd ℂ) (tgt d g s))
      rwa [pp, ← mul_assoc, h0, one_mul] at this
    have h2 := ((unc_diff (cayley_ne (a * y + b))).continuousAt.tendsto.comp h1)
    rw [P101.uncayley_cayley (by simp)] at h2
    have h3 := (h2.sub_const (b : ℂ)).div_const (a : ℂ)
    have e : (((a * y + b : ℝ) : ℂ) - b) / a = y := by
      push_cast; rw [add_sub_cancel_right, mul_div_cancel_left₀]; exact_mod_cast ha
    rw [e] at h3
    exact h3.congr fun n => (hback n).symm
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hζ)

/-- The target is never approached. -/
theorem target_free (hd : Marks d) (hg : Gen g) (s u : ℝ≥0) :
    tgt d g s ∉ closure (IGBlueprint.D ∩ tch d g s ⁻¹' (parentTrace d g '' Ioc s u)) := by
  intro h
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 h
  have hch := tch_cht hd hg.tame hg.full0 s
  obtain ⟨h1, h2⟩ := tgt_spec hd hg.tame hg.full0 s
  have h3 : Tendsto (fun n => tch d g s (z n)) atTop (𝓝 d.2) := by
    rw [← h2]
    refine (hch.cont _ (mem_closedBall_zero_iff.2 h1.le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hzl, Eventually.of_forall fun n => ?_⟩)
    exact Metric.ball_subset_closedBall (hz n).1
  obtain ⟨t, -, e⟩ := (trk hg.tame u).isClosed.mem_of_tendsto h3 (Eventually.of_forall fun n => by
    obtain ⟨t, ht, e⟩ := (hz n).2
    exact ⟨t, ⟨zero_le, ht.2⟩, e⟩)
  exact P112.trace_ne hd hg.tame t e

/-- **Two states of one run.** -/
theorem rel_line (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {a b a' b' : ℝ} (hA : Aff d g s a b) (hA' : Aff d g (s + ρ) a' b') {y : ℝ}
    (hy : Alv (shiftDrive (drv g) s) y ρ) :
    rel d g s (s + ρ) (pp (tgt d g (s + ρ)) (a' * (fwdMap (shiftDrive (drv g) s) ρ y).re + b')) = pp (tgt d g s) (a * y + b) := by
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨r1, r2, r3, -⟩ := rel_spec hd hg.tame hg.full0 (le_self_add : s ≤ s + ρ)
  have hre : fwdMap (shiftDrive (drv g) s) ρ (y : ℂ) = (((fwdMap (shiftDrive (drv g) s) ρ y).re : ℝ) : ℂ) := by
    obtain ⟨v, hv⟩ := hy
    exact InteractingSLE.fwdMap_eq_ofReal_re hS hv ⟨ρ.coe_nonneg, le_rfl⟩
  set y' := (fwdMap (shiftDrive (drv g) s) ρ y).re with hy'
  -- points above `y` which are not swallowed
  have hB : ∃ᶠ w in 𝓝[H] (y : ℂ), w ∈ H \ fwdHull (shiftDrive (drv g) s) ρ := by
    have h2 : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H ▸ (show (0 : ℝ) ≤ (y : ℂ).im by simp))
    refine Eventually.frequently ?_
    obtain ⟨v, hv⟩ := hy
    have h3 := InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hS ρ.coe_nonneg hv
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h3)] with w h4 h5
    exact ⟨h4, fun k => h5 (subset_closure k)⟩
  have hF : ((𝓝[H] (y : ℂ)) ⊓ 𝓟 (H \ fwdHull (shiftDrive (drv g) s) ρ)).NeBot := frequently_mem_iff_neBot.1 hB
  set F := (𝓝[H] (y : ℂ)) ⊓ 𝓟 (H \ fwdHull (shiftDrive (drv g) s) ρ) with hFdef
  have hid : Tendsto (fun w : ℂ => w) F (𝓝 (y : ℂ)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mono_left inf_le_left
  have hmap : Tendsto (fwdMap (shiftDrive (drv g) s) ρ) F (𝓝 (y' : ℂ)) := by
    have := (alv_limit hS ρ.coe_nonneg hy).mono_left (inf_le_left (b := 𝓟 (H \ fwdHull (shiftDrive (drv g) s) ρ)))
    rwa [hre] at this
  have hFm : ∀ᶠ w in F, w ∈ H \ fwdHull (shiftDrive (drv g) s) ρ := mem_inf_of_right (mem_principal_self _)
  have hin : ∀ w ∈ H \ fwdHull (shiftDrive (drv g) s) ρ, tgt d g (s + ρ) * S04.cayley (a' * fwdMap (shiftDrive (drv g) s) ρ w + b') ∈
      Metric.ball (0 : ℂ) 1 := fun w hw => by
    have h1 := QuantumZipper.FwdHolo.mapsTo_fwdMap hS ρ.coe_nonneg hw
    have h3 : 0 < (fwdMap (shiftDrive (drv g) s) ρ w).im := h1
    have h2 := P106.cayley_bij.mapsTo (show (a' : ℂ) * fwdMap (shiftDrive (drv g) s) ρ w + b' ∈ H by
      show 0 < ((a' : ℂ) * fwdMap (shiftDrive (drv g) s) ρ w + b').im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hA'.pos h3)
    rw [mem_ball_zero_iff] at h2 ⊢
    rw [norm_mul, (tgt_spec hd hg.tame hg.full0 (s + ρ)).1, one_mul]; exact h2
  have L1 : Tendsto (fun w => rel d g s (s + ρ) (tgt d g (s + ρ) * S04.cayley (a' * fwdMap (shiftDrive (drv g) s) ρ w + b'))) F
      (𝓝 (rel d g s (s + ρ) (pp (tgt d g (s + ρ)) (a' * y' + b')))) := by
    refine (r1 _ (mem_closedBall_zero_iff.2 (pp_norm (tgt_spec hd hg.tame hg.full0 (s + ρ)).1 _).le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hA'.lim hmap, ?_⟩)
    filter_upwards [hFm] with w hw using Metric.ball_subset_closedBall (hin w hw)
  have L2 := hA.lim (l := F) hid
  refine tendsto_nhds_unique L1 (L2.congr' ?_)
  filter_upwards [hFm] with w hw
  have h1 := QuantumZipper.FwdHolo.mapsTo_fwdMap hS ρ.coe_nonneg hw
  have h2 := QuantumZipper.RS.fwdMapInv_add_shift hg.drv_cont hg.drv_zero s.coe_nonneg ρ.coe_nonneg h1
  rw [Lib.N5_4Fin.fwdMapInv_fwdMap hS hS0 ρ.coe_nonneg hw] at h2
  have h3 := hA'.map _ h1
  rw [show ((s + ρ : ℝ≥0) : ℝ) = (s : ℝ) + ρ from NNReal.coe_add _ _, h2] at h3
  rw [← hA.inv w hw.1, ← h3, rel, P112.radial_ball _ (hin w hw)]
  rfl

end CriticalFK.P114
