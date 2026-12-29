import CriticalFK.P223Transit
import CriticalFK.P223EdgeLocal
import CriticalFK.P88Moved
import CriticalFK.S05DefsSurfaces

/-! P223: two callers with the same Liouville field and the same domain inside the open set `O`
have the same boundary length on `O`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04 MoT MoT.Anc P88

/-! ### The circle and the line -/

theorem unc_im {w : ℂ} (hw : w ≠ 1) (h : ‖w‖ = 1) : (uncayley w).im = 0 := by
  have h1 := cayley_uncayley hw
  set z := uncayley w
  have h2 : z + Complex.I ≠ 0 := fun h0 => by
    unfold S04.cayley at h1; rw [h0, div_zero] at h1; rw [← h1, norm_zero] at h; exact zero_ne_one h
  have h3 : ‖z - Complex.I‖ = ‖z + Complex.I‖ := by
    unfold S04.cayley at h1
    rw [← h1, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h2)] at h; exact h
  have h4 := congrArg (fun t : ℝ => t ^ 2) h3
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im] at h4
  linarith

theorem unc_real {w : ℂ} (hw : w ≠ 1) (h : ‖w‖ = 1) : (((uncayley w).re : ℝ) : ℂ) = uncayley w :=
  Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, unc_im hw h])

theorem unc_cont {w : ℂ} (hw : w ≠ 1) : ContinuousAt uncayley w := by
  unfold uncayley
  exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hw.symm))

theorem cay_cB {z : ℂ} (hz : 0 ≤ z.im) : S04.cayley z ∈ cB := by
  rcases hz.lt_or_eq with h | h
  · exact D_cB (mem_D.2 (P88.cayley_lt h))
  · have : z = (z.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, h])
    rw [this]; exact mem_cB.2 (cayley_real _).le

theorem cay_cont : ContinuousOn S04.cayley {z | 0 ≤ z.im} := by
  intro z hz
  have h : z + Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    have hz : 0 ≤ z.im := hz
    linarith
  unfold S04.cayley
  exact ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) h).continuousWithinAt

theorem cay_inj : InjOn S04.cayley {z | 0 ≤ z.im} := fun z hz w hw h => by
  rw [← uncayley_cayley hz, ← uncayley_cayley hw, h]

/-! ### The change of chart on the half-plane -/

section Chart
variable {q₁ q₂ : QuantumChart} {D₁ D₂ O : Window}

def hv (q : QuantumChart) (O : Window) : Window := win {z | 0 < z.im ∧ q.embed (S04.cayley z) ∈ onSphere O}

theorem up_open (q : QuantumChart) (O : Window) : ∀ z, 0 ≤ z.im → q.embed (S04.cayley z) ∈ onSphere O →
    ∃ r > 0, ∀ w ∈ Metric.ball z r, 0 ≤ w.im → q.embed (S04.cayley w) ∈ onSphere O := by
  intro z hz h
  have h1 : ContinuousWithinAt (fun w => q.embed (S04.cayley w)) {z | 0 ≤ z.im} z :=
    q.continuous_embed.continuousAt.comp_continuousWithinAt (cay_cont z hz)
  have h2 := h1.preimage_mem_nhdsWithin ((open_on O).mem_nhds h)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨r, hr, fun w hw h0 => hb ⟨hw, h0⟩⟩

theorem points_hv (q : QuantumChart) (O : Window) :
    points (hv q O) = {z | 0 < z.im ∧ q.embed (S04.cayley z) ∈ onSphere O} := by
  refine IsOpen.interior_eq (Metric.isOpen_iff.2 fun z hz => ?_)
  obtain ⟨r, hr, hb⟩ := up_open q O z hz.1.le hz.2
  obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const Complex.continuous_im) z hz.1
  refine ⟨min r r', lt_min hr hr', fun w hw => ?_⟩
  have h1 : 0 < w.im := hb' (Metric.ball_subset_ball (min_le_right _ _) hw)
  exact ⟨h1, hb w (Metric.ball_subset_ball (min_le_left _ _) hw) h1.le⟩

theorem hv_le (q : QuantumChart) (O : Window) : hv q O ≤ hWin := fun z hz => by
  have hz : z ∈ points (hv q O) := hz
  rw [points_hv] at hz; exact hz.1

def hψ (q₁ q₂ : QuantumChart) (z : ℂ) : ℂ := uncayley (transit q₁ q₂ (S04.cayley z))

def hI (q₁ q₂ : QuantumChart) (O : Window) : Set ℝ :=
  {x | x ≠ 0 ∧ q₁.embed (S04.cayley x) ∈ onSphere O ∧ transit q₁ q₂ (S04.cayley x) ≠ 1 ∧
    transit q₁ q₂ (S04.cayley x) ≠ S04.cayley (0:ℝ)}

variable (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points O = points D₂ ∩ points O)
include h₁ h₂ hO

theorem hψ_spec {z : ℂ} (hz : 0 < z.im) (hp : q₁.embed (S04.cayley z) ∈ onSphere O) :
    0 < (hψ q₁ q₂ z).im ∧ q₂.embed (S04.cayley (hψ q₁ q₂ z)) = q₁.embed (S04.cayley z) := by
  have h := transit_spec h₁ h₂ hO (cay_cB hz.le) hp
  have h3 : transit q₁ q₂ (S04.cayley z) ∈ IGBlueprint.D := h.2.2.1 (mem_D.2 (P88.cayley_lt hz))
  have h4 := ne_one_of (mem_D.1 h3)
  unfold hψ
  refine ⟨conf_uncayley.maps (P88.mem_disk.2 (mem_D.1 h3)), ?_⟩
  rw [cayley_uncayley h4]; exact h.2.1

theorem rim_transit {x : ℝ} (hp : q₁.embed (S04.cayley x) ∈ onSphere O) :
    ‖transit q₁ q₂ (S04.cayley x)‖ = 1 := by
  have h := transit_spec h₁ h₂ hO (cay_cB (z := (x:ℂ)) (by simp)) hp
  refine le_antisymm (mem_cB.1 h.1) (not_lt.1 fun h3 => ?_)
  exact absurd (mem_D.1 (h.2.2.2 (mem_D.2 h3))) (by rw [cayley_real]; exact lt_irrefl _)

theorem hψ_real {x : ℝ} (hx : x ∈ hI q₁ q₂ O) : (((hψ q₁ q₂ x).re : ℝ) : ℂ) = hψ q₁ q₂ x :=
  unc_real hx.2.2.1 (rim_transit h₁ h₂ hO hx.2.1)

theorem hψ_rim {x : ℝ} (hx : x ∈ hI q₁ q₂ O) : S04.cayley ((hψ q₁ q₂ x).re : ℝ) = transit q₁ q₂ (S04.cayley x) := by
  rw [hψ_real h₁ h₂ hO hx]; exact cayley_uncayley hx.2.2.1

theorem transit_cay {z : ℂ} (hz : 0 ≤ z.im) (hp : q₁.embed (S04.cayley z) ∈ onSphere O) :
    ContinuousWithinAt (fun w => transit q₁ q₂ (S04.cayley w)) {w | 0 ≤ w.im} z := by
  have h1 := transit_cont h₁ h₂ hO (S04.cayley z) ⟨cay_cB hz, hp⟩
  obtain ⟨r, hr, hb⟩ := up_open q₁ O z hz hp
  have h2 : ContinuousWithinAt (fun w => transit q₁ q₂ (S04.cayley w)) ({w | 0 ≤ w.im} ∩ Metric.ball z r) z :=
    h1.comp ((cay_cont z hz).mono inter_subset_left) fun w hw => ⟨cay_cB hw.1, hb w hw.2 hw.1⟩
  exact h2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z hr))

theorem hψ_cont {z : ℂ} (hz : 0 ≤ z.im) (hp : q₁.embed (S04.cayley z) ∈ onSphere O)
    (h1 : transit q₁ q₂ (S04.cayley z) ≠ 1) : ContinuousWithinAt (hψ q₁ q₂) {w | 0 ≤ w.im} z :=
  ContinuousAt.comp_continuousWithinAt (f := fun w => transit q₁ q₂ (S04.cayley w)) (g := uncayley)
    (unc_cont h1) (transit_cay h₁ h₂ hO hz hp)

theorem hI_open : IsOpen (hI q₁ q₂ O) := by
  rw [Metric.isOpen_iff]
  intro x hx
  have h0 : (0:ℝ) ≤ (x:ℂ).im := by simp
  obtain ⟨r, hr, hb⟩ := up_open q₁ O x h0 hx.2.1
  have h1 := (transit_cay h₁ h₂ hO h0 hx.2.1).preimage_mem_nhdsWithin
    (inter_mem (isOpen_compl_singleton.mem_nhds hx.2.2.1) (isOpen_compl_singleton.mem_nhds hx.2.2.2))
  obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r'', hr'', hb''⟩ := Metric.isOpen_iff.1 (isOpen_compl_singleton (x := (0:ℝ))) x hx.1
  refine ⟨min r (min r' r''), lt_min hr (lt_min hr' hr''), fun y hy => ?_⟩
  have hy' : dist (y:ℂ) x < min r (min r' r'') := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hy
  have hy0 : (0:ℝ) ≤ (y:ℂ).im := by simp
  have h3 := hb' ⟨(hy'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _), hy0⟩
  exact ⟨hb'' ((Metric.mem_ball.1 hy |>.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)),
    hb y (hy'.trans_le (min_le_left _ _)) hy0, h3.1, h3.2⟩

theorem hψ_conf : Conf (hψ q₁ q₂) (hv q₁ O) hWin := by
  have hm : ∀ {z : ℂ}, z ∈ points (hv q₁ O) → 0 < z.im ∧ q₁.embed (S04.cayley z) ∈ onSphere O := fun {z} hz => by
    rw [points_hv] at hz; exact hz
  refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun z hz w hw h => ?_, fun z hz =>
    (hψ_spec h₁ h₂ hO (hm hz).1 (hm hz).2).1⟩
  · -- the inverse of `q₂.coord` near the image point
    obtain ⟨h0, hp⟩ := hm hz
    have hs := transit_spec h₁ h₂ hO (cay_cB h0.le) hp
    have hcD : S04.cayley z ∈ IGBlueprint.D := mem_D.2 (P88.cayley_lt h0)
    have hT := hs.2.2.1 hcD
    have hp2 : q₂.embed (transit q₁ q₂ (S04.cayley z)) ∈ onSphere O := by rw [hs.2.1]; exact hp
    have hoff : ∀ {q : QuantumChart} {w : ℂ}, w ∈ IGBlueprint.D → q.embed w ∈ onSphere O → w ∈ points (offPole q) :=
      fun {q w} hw hq => by rw [points_offPole, poles_closed]; exact ⟨hw, ne_pole hq⟩
    have hcf := h₂.coord_conf
    have h4 : DifferentiableAt ℂ (sourceInverse (offPole q₂) q₂.coord) (q₂.coord (transit q₁ q₂ (S04.cayley z))) :=
      P88.source_hasDeriv hcf (mem_image_of_mem _ (hoff hT hp2))
    have h5 : q₂.coord (transit q₁ q₂ (S04.cayley z)) = q₁.coord (S04.cayley z) := by
      unfold QuantumChart.coord; rw [hs.2.1]
    rw [h5] at h4
    have h6 : DifferentiableAt ℂ (fun w => sourceInverse (offPole q₂) q₂.coord (q₁.coord (S04.cayley w))) z :=
      (h4.comp (S04.cayley z) (h₁.coord_diff hcD (ne_pole hp))).comp z
        ((conf_cayley.diff z h0).differentiableAt (hWin.isOpen.mem_nhds h0))
    have h7 : (fun w => sourceInverse (offPole q₂) q₂.coord (q₁.coord (S04.cayley w))) =ᶠ[𝓝 z]
        fun w => transit q₁ q₂ (S04.cayley w) := by
      filter_upwards [(hv q₁ O).isOpen.mem_nhds hz] with w hw
      obtain ⟨g0, gp⟩ := hm hw
      have gs := transit_spec h₁ h₂ hO (cay_cB g0.le) gp
      have g5 : q₂.coord (transit q₁ q₂ (S04.cayley w)) = q₁.coord (S04.cayley w) := by
        unfold QuantumChart.coord; rw [gs.2.1]
      rw [← g5]
      exact sourceInverse_left hcf (hoff (gs.2.2.1 (mem_D.2 (P88.cayley_lt g0))) (by rw [gs.2.1]; exact gp))
    have h8 := h7.differentiableAt_iff.1 h6
    have h9 : DifferentiableAt ℂ uncayley (transit q₁ q₂ (S04.cayley z)) :=
      (conf_uncayley.diff _ (P88.mem_disk.2 (mem_D.1 hT))).differentiableAt (dWin.isOpen.mem_nhds (P88.mem_disk.2 (mem_D.1 hT)))
    exact h9.comp z h8
  · obtain ⟨hz1, hz2⟩ := hm hz
    obtain ⟨hw1, hw2⟩ := hm hw
    have e : q₁.embed (S04.cayley z) = q₁.embed (S04.cayley w) := by
      rw [← (hψ_spec h₁ h₂ hO hz1 hz2).2, ← (hψ_spec h₁ h₂ hO hw1 hw2).2, h]
    exact cay_inj hz1.le hw1.le (h₁.2 (cay_cB hz1.le) (cay_cB hw1.le) e)

theorem hψ_edge : EdgeChart (hψ q₁ q₂) (hv q₁ O) hWin (hI q₁ q₂ O) {0}ᶜ fun x => (hψ q₁ q₂ x).re := by
  refine ⟨hψ_conf h₁ h₂ hO, ⟨hI_open h₁ h₂ hO, fun x hx => ?_⟩, fun x hx => ⟨fun h0 => ?_, ?_⟩⟩
  · obtain ⟨r, hr, hb⟩ := up_open q₁ O x (by simp) hx.2.1
    refine ⟨r, hr, ?_⟩
    rw [points_hv]
    ext w
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hb w h.1 (le_of_lt h.2)⟩, h.1⟩⟩
  · have h1 := hψ_rim h₁ h₂ hO hx
    have h0 : (hψ q₁ q₂ x).re = 0 := h0
    rw [h0] at h1
    exact hx.2.2.2 h1.symm
  · show Tendsto _ _ (𝓝 (((hψ q₁ q₂ x).re : ℝ) : ℂ))
    rw [hψ_real h₁ h₂ hO hx]
    refine (hψ_cont h₁ h₂ hO (by simp) hx.2.1 hx.2.2.1).tendsto.mono_left (nhdsWithin_mono _ fun z hz => ?_)
    rw [points_hv] at hz; exact le_of_lt hz.1

end Chart
end CriticalFK.P223
