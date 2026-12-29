import CriticalFK.P1290Gap2

/-! P1291: open and closed conditions on root paths in the installed J1 topology. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1291
open I01

/-- Both side lengths are at least `δ` up to the time `s`. -/
def Held (w : S12.SidePath) (s : ℝ≥0) (δ : ℝ) : Prop := ∀ q ≤ s, ∀ i : Fin 2, δ ≤ w q i

theorem held_interior {w : S12.SidePath} {s s' : ℝ≥0} {δ δ' : ℝ} (hs : s < s') (hd : δ < δ')
    (h : Held w s' δ') : w ∈ interior {v : S12.SidePath | Held v s δ} := by
  refine mem_interior_iff_mem_nhds.2 ?_
  have hs' : (s : ℝ) < s' := by exact_mod_cast hs
  have he : 0 < min (δ' - δ) (s' - s : ℝ) := lt_min (by linarith) (by linarith)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp
    (tendsto_id (α := S12.SidePath) (x := 𝓝 w)) _ he s'] with v hv
  obtain ⟨l, hl, hx⟩ := hv
  intro q hq i
  have hq' : (q : ℝ) ≤ s := by exact_mod_cast hq
  have hlt : l.symm q ≤ s' := by
    have hu := (abs_le.mp (hl (l.symm q))).1
    rw [l.apply_symm_apply] at hu
    have := min_le_right (δ' - δ) (s' - s : ℝ)
    rw [← NNReal.coe_le_coe]
    linarith
  have hd := (PiLp.dist_apply_le (v (l (l.symm q))) (w (l.symm q)) i).trans (hx (l.symm q) hlt)
  rw [l.apply_symm_apply, Real.dist_eq, abs_le] at hd
  have hm := min_le_left (δ' - δ) (s' - s : ℝ)
  linarith [hd.1, h (l.symm q) hlt i]

theorem tendsto_zero {ι : Type*} {F : Filter ι} {v : ι → S12.SidePath} {w : S12.SidePath}
    (h : Tendsto v F (𝓝 w)) : Tendsto (fun n => v n 0) F (𝓝 (w 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h (ε / 2) (by positivity) 0]
    with n hn
  obtain ⟨l, -, hx⟩ := hn
  have := hx 0 le_rfl
  rw [show l 0 = 0 from l.map_bot] at this
  linarith

/-- Values slightly to the right converge up to a small error, for every time. -/
theorem near_right {ι : Type*} {F : Filter ι} {v : ι → S12.SidePath} {w : S12.SidePath}
    (h : Tendsto v F (𝓝 w)) (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ m, q < m → m < q + η → ∀ᶠ n in F, dist (v n m) (w q) < ε := by
  have hc := continuousWithinAt_Ioi_iff_Ici.1 (w.cadlag.isRightContinuous q)
  obtain ⟨m0, hm0, hm⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (hc (Metric.ball_mem_nhds (w q) (show 0 < ε / 2 by positivity)))
  have hm0 : q < m0 := hm0
  refine ⟨m0 - q, tsub_pos_of_lt hm0, fun m h1 h2 => ?_⟩
  rw [add_tsub_cancel_of_le hm0.le] at h2
  have h1' : (q : ℝ) < m := by exact_mod_cast h1
  have h2' : (m : ℝ) < m0 := by exact_mod_cast h2
  have he : 0 < min (ε / 4) (min ((m - q : ℝ) / 2) ((m0 - m : ℝ) / 2)) :=
    lt_min (by positivity) (lt_min (by linarith) (by linarith))
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h _ he m0] with n hn
  obtain ⟨l, hl, hx⟩ := hn
  have hu := abs_le.mp (hl (l.symm m))
  rw [l.apply_symm_apply] at hu
  have e1 := min_le_left (ε / 4) (min ((m - q : ℝ) / 2) ((m0 - m : ℝ) / 2))
  have e2 := (min_le_right (ε / 4) (min ((m - q : ℝ) / 2) ((m0 - m : ℝ) / 2))).trans (min_le_left _ _)
  have e3 := (min_le_right (ε / 4) (min ((m - q : ℝ) / 2) ((m0 - m : ℝ) / 2))).trans (min_le_right _ _)
  have i1 : q ≤ l.symm m := by rw [← NNReal.coe_le_coe]; linarith [hu.2]
  have i2 : l.symm m < m0 := by rw [← NNReal.coe_lt_coe]; linarith [hu.1]
  have d1 := hx (l.symm m) i2.le
  rw [l.apply_symm_apply] at d1
  have d2 : dist (w (l.symm m)) (w q) < ε / 2 := hm ⟨i1, i2⟩
  linarith [dist_triangle (v n m) (w (l.symm m)) (w q)]

/-- Duration at least `s'`, and the same increments before `s'`. -/
def Agreeing (s : ℝ≥0) (p : S12.SidePath × S12.SidePath × ℝ≥0∞) : Prop :=
  (s : ℝ≥0∞) ≤ p.2.2 ∧ ∀ q < s, p.1 q - p.1 0 = p.2.1 q - p.2.1 0

theorem isClosed_agreeing (s : ℝ≥0) : IsClosed {p | Agreeing s p} := by
  refine isClosed_iff_clusterPt.2 fun p hp => ?_
  have hF : (𝓝 p ⊓ 𝓟 {p | Agreeing s p}).NeBot := hp
  set F := 𝓝 p ⊓ 𝓟 {p | Agreeing s p}
  have hid : Tendsto id F (𝓝 p) := inf_le_left
  have hA : ∀ᶠ x in F, Agreeing s x := mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun x : S12.SidePath × S12.SidePath × ℝ≥0∞ => x.1) F (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hid
  have h2 : Tendsto (fun x : S12.SidePath × S12.SidePath × ℝ≥0∞ => x.2.1) F (𝓝 p.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p).comp hid
  have h3 : Tendsto (fun x : S12.SidePath × S12.SidePath × ℝ≥0∞ => x.2.2) F (𝓝 p.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p).comp hid
  refine ⟨ge_of_tendsto h3 (hA.mono fun x hx => hx.1), fun q hq => ?_⟩
  rw [← dist_le_zero]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨η1, hη1, k1⟩ := near_right h1 q (show 0 < ε / 4 by positivity)
  obtain ⟨η2, hη2, k2⟩ := near_right h2 q (show 0 < ε / 4 by positivity)
  obtain ⟨m, hm, hm'⟩ := exists_between (show q < min s (min (q + η1) (q + η2)) from
    lt_min hq (lt_min (lt_add_of_pos_right _ hη1) (lt_add_of_pos_right _ hη2)))
  have hms := hm'.trans_le (min_le_left _ _)
  have hm1 := hm'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hm2 := hm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨x, hx, a1, a2, b1, b2⟩ := (hA.and ((k1 m hm hm1).and ((k2 m hm hm2).and
    ((Metric.tendsto_nhds.1 (tendsto_zero h1) (ε / 4) (by positivity)).and
      (Metric.tendsto_nhds.1 (tendsto_zero h2) (ε / 4) (by positivity)))))).exists
  have e := hx.2 m hms
  have t1 := dist_sub_sub_le (p.1 q) (p.1 0) (x.1 m) (x.1 0)
  have t2 := dist_sub_sub_le (x.2.1 m) (x.2.1 0) (p.2.1 q) (p.2.1 0)
  rw [dist_comm (p.1 q), dist_comm (p.1 0)] at t1
  rw [← e] at t2
  linarith [dist_triangle (p.1 q - p.1 0) (x.1 m - x.1 0) (p.2.1 q - p.2.1 0)]

theorem continuous_rootPath : Continuous rootPath := by
  have h : rootPath = (Sum.elim (fun _ => stepWordPath 0 []) fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) ∘
      fun T : S12.PrimaryInput => T [] := by
    funext T; unfold rootPath; simp only [Function.comp]; cases T [] <;> rfl
  rw [h]
  exact (continuous_const.sumElim (by fun_prop)).comp (continuous_apply _)

theorem continuous_rootDuration : Continuous rootDuration := by
  have h : rootDuration = (Sum.elim (fun _ => 0) fun v : S12.PrimaryNode => v.2.2.2.2.1) ∘
      fun T : S12.PrimaryInput => T [] := by
    funext T; unfold rootDuration; simp only [Function.comp]; cases T [] <;> rfl
  rw [h]
  exact (continuous_const.sumElim (by fun_prop)).comp (continuous_apply _)

theorem continuous_start (i : Fin 2) : Continuous fun w : S12.SidePath => w 0 i :=
  continuous_iff_continuousAt.2 fun _ =>
    ((PiLp.continuous_apply 2 _ i).tendsto _).comp (tendsto_zero tendsto_id)

end CriticalFK.P1291
