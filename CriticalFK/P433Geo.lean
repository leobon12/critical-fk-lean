import CriticalFK.P433Median
import CriticalFK.P99Affine
import CriticalFK.P99Codes
import CriticalFK.S41DefsCut
import MoT.S06P9A

/-! P433, part C: the state of a surface built from its data in ANY chart: field, length and area on the half-plane, new opening mark
at the real point `p`. It is a continuous function of these data (`tendsto_geoC`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.For
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P433
open S04 (DiskState StripField)

/-- The closed upper half-plane as a retract. -/
def clamp (z : ℂ) : ℂ := (z.re : ℂ) + (max z.im 0 : ℝ) * Complex.I

theorem continuous_clamp : Continuous clamp :=
  (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.max continuous_const)).mul continuous_const)

theorem clamp_eq {z : ℂ} (h : 0 ≤ z.im) : clamp z = z := by
  unfold clamp; rw [max_eq_left h]; exact Complex.re_add_im z

theorem clamp_im (z : ℂ) : 0 ≤ (clamp z).im := by simp [clamp]

theorem cay_den {z : ℂ} (h : 0 ≤ z.im) : z + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e; simp at this; linarith

theorem continuous_cay : Continuous fun z => S04.cayley (clamp z) := by
  unfold S04.cayley
  exact (continuous_clamp.sub continuous_const).div (continuous_clamp.add continuous_const) fun z => cay_den (clamp_im z)

/-- The chart of the closed disk: the mark `θ.1` goes to `-1`, and `e^{θ.2}` is the unit of length. -/
def dsk (θ : ℝ × ℝ) (z : ℂ) : ℂ := S04.cayley (clamp ((z - θ.1) * (Real.exp (-θ.2) : ℝ)))

theorem continuous_dsk : Continuous (Function.uncurry dsk) := by
  refine continuous_cay.comp ?_
  exact (continuous_snd.sub (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_snd.comp continuous_fst).neg))

def dskR (θ : ℝ × ℝ) (x : ℝ) : ℂ := dsk θ x

theorem dskR_eq : Function.uncurry dskR = Function.uncurry dsk ∘ fun q : (ℝ × ℝ) × ℝ => (q.1, (q.2 : ℂ)) := by
  funext ⟨θ, x⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, dskR]

theorem continuous_dskR : Continuous (Function.uncurry dskR) := by
  rw [dskR_eq]
  exact continuous_dsk.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))

/-- The state from field, length and area. -/
def Geo (γ : ℝ) (θ : ℝ × ℝ) (k : HField) (L : FiniteMeasure ℝ) (A : FiniteMeasure ℂ) : DiskState :=
  (chg γ quantumStrip Complex.exp (chg γ hWin (affChart (Real.exp θ.2) θ.1) k), A.map (dsk θ), L.map (dskR θ))

theorem conv_iff {k : ℕ → StripField} {k₀ : StripField} : Tendsto k atTop (𝓝 k₀) ↔ P99.Conv k k₀ :=
  P99.tendsto_dist_iff quantumStrip

theorem tendsto_geo {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) {θ : ℕ → ℝ × ℝ} {θ₀ : ℝ × ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ₀)) {k : ℕ → HField} {k₀ : HField} (hk : P99.Conv k k₀) {L : ℕ → FiniteMeasure ℝ} {L₀ : FiniteMeasure ℝ}
    (hL : Tendsto L atTop (𝓝 L₀)) {A : ℕ → FiniteMeasure ℂ} {A₀ : FiniteMeasure ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => Geo (γ n) (θ n) (k n) (L n) (A n)) atTop (𝓝 (Geo γ₀ θ₀ k₀ L₀ A₀)) :=
  (conv_iff.2 (P99.conv_chg S06P9.conf_exp hγ h0
    (P99.conv_aff hγ h0 ((continuous_snd.tendsto _).comp hθ) ((continuous_fst.tendsto _).comp hθ) hk))).prodMk_nhds
    ((tendsto_map hA continuous_dsk hθ).prodMk_nhds (tendsto_map hL continuous_dskR hθ))

/-- The parameters of the canonical chart with the opening mark at `p`. -/
def cen (p : ℝ) (L : FiniteMeasure ℝ) : ℝ × ℝ := (p, Real.log (med ((L.map fun x => x - p : FiniteMeasure ℝ) : Measure ℝ)))

/-- **The state with the opening mark at `p`.** -/
def GeoC (γ p : ℝ) (k : HField) (L : FiniteMeasure ℝ) (A : FiniteMeasure ℂ) : DiskState := Geo γ (cen p L) k L A

theorem Dif.moved {L : FiniteMeasure ℝ} (h : Dif (L : Measure ℝ)) (p : ℝ) :
    Dif ((L.map fun x => x - p : FiniteMeasure ℝ) : Measure ℝ) := by
  have hm : Measurable fun x : ℝ => x - p := measurable_id.sub_const p
  refine ⟨inferInstance, fun x => ?_, fun O hO hn => ?_⟩
  · rw [FiniteMeasure.toMeasure_map, Measure.map_apply hm (measurableSet_singleton x)]
    refine measure_mono_null (fun y hy => ?_) (h.atom (x + p))
    have : y - p = x := hy
    exact mem_singleton_iff.2 (by linarith)
  · rw [FiniteMeasure.toMeasure_map, Measure.map_apply hm hO.measurableSet]
    refine h.supp _ (hO.preimage (continuous_id.sub continuous_const)) ?_
    obtain ⟨y, hy⟩ := hn
    exact ⟨y + p, by simpa using hy⟩

theorem tendsto_cen {p : ℕ → ℝ} {p₀ : ℝ} (hp : Tendsto p atTop (𝓝 p₀)) {L : ℕ → FiniteMeasure ℝ} {L₀ : FiniteMeasure ℝ}
    (hd : Dif (L₀ : Measure ℝ)) (hL : Tendsto L atTop (𝓝 L₀)) : Tendsto (fun n => cen (p n) (L n)) atTop (𝓝 (cen p₀ L₀)) := by
  refine hp.prodMk_nhds ?_
  have h1 : Tendsto (fun n => ((L n).map fun x => x - p n : FiniteMeasure ℝ)) atTop (𝓝 (L₀.map fun x => x - p₀)) :=
    tendsto_map (Θ := ℝ) (F := fun s x => x - s) hL (continuous_snd.sub continuous_fst) hp
  exact (Real.continuousAt_log (hd.moved p₀).med_pos.ne').tendsto.comp (tendsto_med (hd.moved p₀) h1)

/-- **Continuity of the state**, with the mark and all data moving. -/
theorem tendsto_geoC {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) {p : ℕ → ℝ} {p₀ : ℝ}
    (hp : Tendsto p atTop (𝓝 p₀)) {k : ℕ → HField} {k₀ : HField} (hk : P99.Conv k k₀) {L : ℕ → FiniteMeasure ℝ} {L₀ : FiniteMeasure ℝ}
    (hd : Dif (L₀ : Measure ℝ)) (hL : Tendsto L atTop (𝓝 L₀)) {A : ℕ → FiniteMeasure ℂ} {A₀ : FiniteMeasure ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => GeoC (γ n) (p n) (k n) (L n) (A n)) atTop (𝓝 (GeoC γ₀ p₀ k₀ L₀ A₀)) :=
  tendsto_geo hγ h0 (tendsto_cen hp hd hL) hk hL hA

end CriticalFK.P433
