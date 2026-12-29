import CriticalFK.P104Lip

/-! P104: the unique preimage of a free boundary point, and its continuity in the map. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P104

variable {f g : ℂ → ℂ} {q : ℂ} {ε : ℝ}

theorem cap_neBot (hq : ‖q‖ = 1) (hε : 0 < ε) : (𝓝[cap q ε] q).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : q ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simp [hq]
  exact isOpen_ball.closure_inter ⟨h1, mem_ball_self hε⟩

theorem lipC_pos {r : ℝ} (h : r < 1) : 0 < lipC r := div_pos (by norm_num) (by linarith)

theorem CapMap.zero_lt (H : CapMap f g q ε) : ‖f 0‖ < 1 := by simpa using H.maps (mem_ball_self one_pos)

/-- The inverse has a limit at `q`, on the circle. -/
theorem CapMap.exists_lim (H : CapMap f g q ε) : ∃ L : ℂ, ‖L‖ = 1 ∧ ∀ p ∈ cap q (ε / 2), ‖g p - L‖ ≤ lipC ‖f 0‖ * ‖p - q‖ := by
  have hε : 0 < ε / 2 := half_pos H.pos
  have hne := cap_neBot H.unit hε
  have hC := lipC_pos H.zero_lt
  have hl : LipschitzOnWith (lipC ‖f 0‖).toNNReal g (cap q (ε / 2)) :=
    LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => by
      rw [Real.coe_toNNReal _ hC.le, dist_eq_norm, dist_eq_norm]; exact H.lip hp' hp
  obtain ⟨L, hL⟩ := CompleteSpace.complete ((cauchy_nhds.mono' hne nhdsWithin_le_nhds).map_of_le hl.uniformContinuousOn inf_le_right)
  have hL' : Tendsto g (𝓝[cap q (ε / 2)] q) (𝓝 L) := hL
  have hself : ∀ᶠ p in 𝓝[cap q (ε / 2)] q, p ∈ cap q (ε / 2) := eventually_mem_nhdsWithin
  have hid : Tendsto (fun p : ℂ => p) (𝓝[cap q (ε / 2)] q) (𝓝 q) := nhdsWithin_le_nhds
  refine ⟨L, le_antisymm ?_ ?_, fun p hp => ?_⟩
  · refine le_of_tendsto hL'.norm (hself.mono fun p hp => ?_)
    have := H.gmaps (cap_mono (by linarith [H.pos]) hp); rw [mem_ball, dist_zero_right] at this; exact this.le
  · -- `1 - |g p| ≤ 4 (1 - |p|)/(1 - |f 0|)`
    have h0 : 0 < 1 - ‖f 0‖ := by linarith [H.zero_lt]
    have h1 : Tendsto (fun p : ℂ => 1 - 4 * (1 - ‖p‖) / (1 - ‖f 0‖)) (𝓝[cap q (ε / 2)] q) (𝓝 (1 - 4 * (1 - ‖q‖) / (1 - ‖f 0‖))) :=
      (((hid.norm.const_sub 1).const_mul 4).div_const _).const_sub 1
    rw [H.unit, sub_self, mul_zero, zero_div, sub_zero] at h1
    refine le_of_tendsto_of_tendsto h1 hL'.norm (hself.mono fun p hp => ?_)
    have hpc : p ∈ cap q ε := cap_mono (by linarith [H.pos]) hp
    have h2 := one_sub_le H.diff H.maps (z := g p) (by simpa using H.gmaps hpc)
    rw [H.right p hpc] at h2
    have h3 : 1 - ‖g p‖ ≤ 4 * (1 - ‖p‖) / (1 - ‖f 0‖) := by rw [le_div_iff₀ h0]; linarith
    show 1 - 4 * (1 - ‖p‖) / (1 - ‖f 0‖) ≤ ‖g p‖
    linarith
  · refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hL').norm ((tendsto_const_nhds.sub hid).norm.const_mul _) (hself.mono fun p' hp' => ?_)
    exact H.lip hp' hp

open Classical in
/-- The preimage of `q`. -/
def tip (f g : ℂ → ℂ) (q : ℂ) (ε : ℝ) : ℂ := if h : CapMap f g q ε then h.exists_lim.choose else 0

theorem CapMap.tip_norm (H : CapMap f g q ε) : ‖tip f g q ε‖ = 1 := by
  unfold tip; rw [dite_eq_left H]; exact H.exists_lim.choose_spec.1

theorem CapMap.tip_le (H : CapMap f g q ε) {p : ℂ} (hp : p ∈ cap q (ε / 2)) : ‖g p - tip f g q ε‖ ≤ lipC ‖f 0‖ * ‖p - q‖ := by
  unfold tip; rw [dite_eq_left H]; exact H.exists_lim.choose_spec.2 p hp

/-- Points of the disk whose images tend to `q` tend to the preimage. -/
theorem CapMap.tendsto_tip (H : CapMap f g q ε) {ι : Type*} {l : Filter ι} {w : ι → ℂ} (hw : ∀ᶠ i in l, ‖w i‖ < 1)
    (h : Tendsto (fun i => f (w i)) l (𝓝 q)) : Tendsto w l (𝓝 (tip f g q ε)) := by
  have h1 : ∀ᶠ i in l, f (w i) ∈ cap q (ε / 2) := by
    filter_upwards [hw, h.eventually (ball_mem_nhds q (half_pos H.pos))] with i hi hi'
    exact ⟨H.maps (by simpa using hi), hi'⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun i => lipC ‖f 0‖ * ‖f (w i) - q‖) l (𝓝 0) := by
    simpa using ((h.sub_const q).norm).const_mul (lipC ‖f 0‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [h1, hw] with i hi hi'
  have := H.tip_le hi
  rwa [H.left _ (by simpa using hi') (cap_mono (by linarith [H.pos]) hi)] at this

/-- **A continuous extension takes the value `q` exactly at the preimage.** -/
theorem CapMap.ext_iff (H : CapMap f g q ε) {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1)) (he : EqOn F f (ball 0 1))
    {v : ℂ} (hv : ‖v‖ = 1) : F v = q ↔ v = tip f g q ε := by
  have hcl : ∀ v : ℂ, ‖v‖ = 1 → (𝓝[ball (0 : ℂ) 1] v).NeBot := fun v hv => by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp [hv]
  have hlim : ∀ v : ℂ, ‖v‖ = 1 → Tendsto f (𝓝[ball (0 : ℂ) 1] v) (𝓝 (F v)) := fun v hv => by
    have h1 : Tendsto F (𝓝[ball (0 : ℂ) 1] v) (𝓝 (F v)) := (hF v (by simp [hv])).mono_left (nhdsWithin_mono _ ball_subset_closedBall)
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun z hz => he hz)
  constructor
  · intro h
    have hne := hcl v hv
    have h1 := H.tendsto_tip (l := 𝓝[ball (0 : ℂ) 1] v) (w := fun z => z)
      (eventually_mem_nhdsWithin.mono fun z hz => by simpa using hz) (h ▸ hlim v hv)
    have h2 : Tendsto (fun z : ℂ => z) (𝓝[ball (0 : ℂ) 1] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h2 h1
  · rintro rfl
    have hne := cap_neBot H.unit (half_pos H.pos)
    have hself : ∀ᶠ p in 𝓝[cap q (ε / 2)] q, p ∈ cap q (ε / 2) := eventually_mem_nhdsWithin
    have h1 : Tendsto g (𝓝[cap q (ε / 2)] q) (𝓝[ball (0 : ℂ) 1] (tip f g q ε)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hself.mono fun p hp => H.gmaps (cap_mono (by linarith [H.pos]) hp)⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun p => lipC ‖f 0‖ * ‖p - q‖) (𝓝[cap q (ε / 2)] q) (𝓝 0) := by
        have : Tendsto (fun p : ℂ => lipC ‖f 0‖ * ‖p - q‖) (𝓝 q) (𝓝 (lipC ‖f 0‖ * ‖q - q‖)) :=
          ((continuous_id.sub continuous_const).norm.const_mul _).tendsto q |>.congr fun _ => rfl
        rw [sub_self, norm_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hself.mono fun p hp => H.tip_le hp) h2
    have h3 : Tendsto (fun p => f (g p)) (𝓝[cap q (ε / 2)] q) (𝓝 (F (tip f g q ε))) := (hlim _ H.tip_norm).comp h1
    have h5 : Tendsto (fun p : ℂ => p) (𝓝[cap q (ε / 2)] q) (𝓝 q) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun p => f (g p)) (𝓝[cap q (ε / 2)] q) (𝓝 q) :=
      h5.congr'
        (hself.mono fun p hp => (H.right p (cap_mono (by linarith [H.pos]) hp)).symm)
    exact tendsto_nhds_unique h3 h4

/-- **The preimages converge** when the inverses converge on the cap and the centres of the images are fixed. -/
theorem tip_tendsto {fn gn : ℕ → ℂ → ℂ} (H : CapMap f g q ε) (Hn : ∀ᶠ n in atTop, CapMap (fn n) (gn n) q ε)
    (h0 : ∀ᶠ n in atTop, ‖fn n 0‖ = ‖f 0‖) (hg : ∀ p ∈ cap q ε, Tendsto (fun n => gn n p) atTop (𝓝 (g p))) :
    Tendsto (fun n => tip (fn n) (gn n) q ε) atTop (𝓝 (tip f g q ε)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hC := lipC_pos H.zero_lt
  have hne := cap_neBot H.unit (half_pos H.pos)
  obtain ⟨p, hp, hpq⟩ : ∃ p ∈ cap q (ε / 2), lipC ‖f 0‖ * ‖p - q‖ < δ / 3 := by
    have h2 : Tendsto (fun p : ℂ => lipC ‖f 0‖ * ‖p - q‖) (𝓝[cap q (ε / 2)] q) (𝓝 0) := by
      have : Tendsto (fun p : ℂ => lipC ‖f 0‖ * ‖p - q‖) (𝓝 q) (𝓝 (lipC ‖f 0‖ * ‖q - q‖)) :=
        ((continuous_id.sub continuous_const).norm.const_mul _).tendsto q |>.congr fun _ => rfl
      rw [sub_self, norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin).and (h2.eventually_lt_const (by linarith))).exists
  have h3 := (tendsto_iff_dist_tendsto_zero.1 (hg p (cap_mono (by linarith [H.pos]) hp))).eventually_lt_const (show 0 < δ / 3 by linarith)
  filter_upwards [Hn, h0, h3] with n h4 h5 h6
  have a1 := h4.tip_le hp
  have a2 := H.tip_le hp
  rw [h5] at a1
  rw [dist_eq_norm] at h6 ⊢
  calc ‖tip (fn n) (gn n) q ε - tip f g q ε‖
      = ‖-(gn n p - tip (fn n) (gn n) q ε) + (gn n p - g p) + (g p - tip f g q ε)‖ := by congr 1; ring
    _ ≤ ‖gn n p - tip (fn n) (gn n) q ε‖ + ‖gn n p - g p‖ + ‖g p - tip f g q ε‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _) |>.trans le_rfl
        refine (norm_add_le _ _).trans (by rw [norm_neg])
    _ < δ := by linarith

end CriticalFK.P104
