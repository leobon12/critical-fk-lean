import CriticalFK.P432Move
import CriticalFK.P431Chart
import MoT.S13GD
import IGBlueprint.Lib.N77_3FinPull

/-! P432, part 4 (geometry): the situation of `Q7_target` is a `Nest`. `X` trunk from 0 to ∞, `X' = c.map mv` trunk from 0 to -1; `p` the left piece
of `X` at -1; the rest of `X'` in `p` is the line `Z`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open IGBlueprint.Lib.N29_7Fin (Clock run_ofFun)
open CriticalFK.P431 (mv mv_inj inv_mv mv_inv mv_half mv_image mv_cont mv_chart mv_pole mv_one mv_real mv_zero mvH view_pole view_zero view_pt)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-! ## Clocks -/

theorem Clock.inv {ψ : ℝ → ℝ} (h : Clock ψ) : ∃ φ, Clock φ ∧ (∀ u ∈ Icc (0 : ℝ) 1, ψ (φ u) = u) ∧ ∀ u ∈ Icc (0 : ℝ) 1, φ (ψ u) = u := by
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, ψ v = u := fun u hu =>
    intermediate_value_Icc zero_le_one h.cont (by rw [h.zero, h.one]; exact hu)
  choose! φ h1 h2 using hs
  have h3 : ∀ u ∈ Icc (0 : ℝ) 1, φ (ψ u) = u := fun u hu => h.mono.injOn (h1 _ (h.maps hu)) hu (h2 _ (h.maps hu))
  have hm : StrictMonoOn φ (Icc 0 1) := fun u hu v hv huv => by
    by_contra hn
    have := h.mono.monotoneOn (h1 v hv) (h1 u hu) (not_lt.1 hn)
    rw [h2 u hu, h2 v hv] at this; linarith
  refine ⟨φ, ⟨hm, S16C3A.cont_of_surj hm.monotoneOn h1 fun t ht => ⟨ψ t, h.maps ht, h3 t ht⟩, ?_, ?_⟩, h2, h3⟩
  · have := h3 0 ⟨le_rfl, zero_le_one⟩; rwa [h.zero] at this
  · have := h3 1 ⟨zero_le_one, le_rfl⟩; rwa [h.one] at this

theorem map_clock {F : SphereMap} {C : Curve} (hC : C.Simple) (hF : ContinuousOn F C.trace) (hi : InjOn F C.trace) :
    ∃ ψ, Clock ψ ∧ ∀ u ∈ Icc (0 : ℝ) 1, (C.map F).run u = F (C.run (ψ u)) := by
  have hm : MapsTo C.run (Icc 0 1) C.trace := fun t ht => ⟨t, ht, rfl⟩
  rw [N77_3Fin.Sup.map_run hF]
  exact run_ofFun (hF.comp (N17_2Window.continuous_run C).continuousOn hm) fun a ha b hb h => hC ha hb (hi (hm ha) (hm hb) h)

theorem part_clock {C : Curve} (hC : C.Simple) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ∃ ψ, Clock ψ ∧ ∀ u ∈ Icc (0 : ℝ) 1, (C.part a 1).run u = C.run (a + (1 - a) * ψ u) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, a + (1 - a) * t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine run_ofFun (f := fun x => C.run (a + (1 - a) * x)) ((N17_2Window.continuous_run C).comp (by fun_prop)).continuousOn fun x hx y hy h => ?_
  have := hC (hm x hx) (hm y hy) h
  have h2 : (1 - a) ≠ 0 := by linarith
  exact mul_left_cancel₀ h2 (by linarith)

/-! ## The view -/

theorem view_real {v x : ℝ} (hx : x ≠ 0) : S41.viewSphere v (realPt x) = realPt (-v - v / x) := by
  rw [realPt, view_pt v (by exact_mod_cast hx), realPt]; push_cast; rfl

theorem view_half {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : z ∈ H) : (-(v : ℂ) - v / z) ∈ H ∧ -(v : ℂ) - v / z ≠ -v := by
  have h0 : 0 < z.im := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at h0
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  refine ⟨?_, fun h => ?_⟩
  · show 0 < (-(v : ℂ) - v / z).im
    rw [Complex.sub_im, Complex.div_im]
    simp only [Complex.neg_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_mul, zero_div, zero_sub, neg_neg]
    positivity
  · have h1 : (v : ℂ) / z = 0 := by linear_combination -h
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hv.ne' (by exact_mod_cast h1)
    · exact hz0 h1

/-- The inverse of the view. -/
theorem view_back {v : ℝ} (hv : 0 < v) {w : ℂ} (hw : w ∈ H) : ∃ z ∈ H, S41.viewSphere v (pt z) = pt w := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h0 : 0 < w.im := hw
  have h1 : (v : ℂ) + w ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; exact h0.ne' this
  have hz : -(v : ℂ) / (v + w) ∈ H := by
    show 0 < (-(v : ℂ) / (v + w)).im
    have hn : 0 < Complex.normSq (v + w) := Complex.normSq_pos.2 h1
    rw [Complex.div_im]
    simp only [Complex.neg_im, Complex.neg_re, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, Complex.add_re, neg_zero, zero_mul, zero_div, zero_add, zero_sub]
    rw [← neg_div]; exact div_pos (by nlinarith) hn
  refine ⟨_, hz, ?_⟩
  have hz0 : -(v : ℂ) / (v + w) ≠ 0 := div_ne_zero (neg_ne_zero.2 hv') h1
  rw [view_pt v hz0]; congr 1; field_simp; ring

theorem view_inj {v : ℝ} (hv : 0 < v) : Function.Injective (S41.viewSphere v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have e : Function.Injective (atInfinity fun z => (v : ℂ) * z) := Option.map_injective fun a b h => mul_left_cancel₀ hv' h
  have e2 : Function.Injective (IGBlueprint.translate (-(v : ℂ))) := Option.map_injective fun a b h => add_right_cancel h
  have e3 : Function.Injective exchange := fun a b h => by
    rw [← N3_2.exchange_exchange a, h, N3_2.exchange_exchange]
  exact e2.comp (e.comp e3)

theorem view_image {v : ℝ} (hv : 0 < v) : S41.viewSphere v '' half = half := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hz))
    rw [view_pt v hz0]; exact ⟨_, (view_half hv hz).1, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, e⟩ := view_back hv hw
    exact ⟨_, ⟨z, hz, rfl⟩, e⟩

theorem view_cont (v : ℝ) (hv : 0 < v) : Continuous (S41.viewSphere v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  refine (N30_2Trace.continuous_translate _).comp ((?_ : Continuous (atInfinity fun z => (v : ℂ) * z)).comp N17_2Rev.continuous_exchange)
  exact N17_2Rev.continuous_dilation hv

theorem view_chart {v : ℝ} (hv : 0 < v) : ChordChart (S41.viewSphere v) half pole (realPt (-v)) := by
  refine ⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, ⟨fun z hz => view_image hv ▸ mem_image_of_mem _ hz, (view_inj hv).injOn, (view_image hv).ge⟩,
    (view_cont v hv).continuousOn, fun z hz _ => ?_⟩, (view_cont v hv).continuousOn⟩, view_zero v, view_pole v⟩
  have hz : z ∈ H := S13C0.pt_mem.1 hz
  have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hz))
  have h1 : DifferentiableAt ℂ (fun z : ℂ => -(v : ℂ) - v / z) z := by
    have := (differentiableAt_const (v : ℂ)).div differentiableAt_id hz0
    exact (differentiableAt_const (-(v : ℂ))).sub this
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  show value (S41.viewSphere v (pt w)) = _
  rw [view_pt v hw]; rfl

end CriticalFK.P432
