import CriticalFK.P971Base

/-! Two independent analytic inputs for invariance of a negative cut's side. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P971
open S05 P474

/-- Identify surviving chart transitions by `InteractingSLE.HChart.exists_realMobius`
(PrimeEnd/Basic). Common future hulls, `QuantumZipper.fwdHull_add_diff`, and
`InteractingSLE.fwdHull_ne_of_lt` give points sent to zero in both charts.
Use small-hull bounds and `GW2Olm.realMobius_b_eq_zero_of_tendsto`
(Spec/Supplement/GW2OlmDil). The reciprocal transition is positive affine.
A point surviving at `s` and continuity on the compact interval bound the
translation divided by the slope. Use `P114.target_ma` and `P100.inverse_pt`. -/
def Gap1 : Prop := ∀ (d e : MarkedD) (g h : Geometry)
  (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0),
  ClockPrefix d e g h s φ → d.1 = e.1 → P106.Gen g → P106.Gen h →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ≥0, r < s →
    ∃ a b : ℝ, 0 < a ∧ |b| ≤ a * C ∧
      ∀ q ∈ targetComponent d g r,
        reciprocal e h (φ r) q = (a : ℂ) * reciprocal d g r q + (b : ℂ)

/-- A swallowed open region approaches the real axis tangentially to the
driver in Loewner coordinates. Apply `P105.CutOff.one_side` (P105Side) with
angular error below pi/4. Its point is off the terminal trace, so the logarithmic
barrier is finite. `QuantumZipper.fwdHull_add_diff` puts the forward image in
the remaining hull; the continuous driver's small-hull bounds force its norm
to zero. Thus the absolute real part of its reciprocal diverges.
This is independent of chart transitions. -/
def Gap2 : Prop := ∀ (W : ℝ → ℝ) (η : ℝ → ℂ) (s : ℝ) (U : Set ℂ),
  InteractingSLE.IsLoewnerTrace W η → Continuous W → W 0 = 0 → 0 < s →
  P105.CutOff W η s U → ∀ q ∈ U,
    Tendsto (fun u : ℝ => |((QuantumZipper.fwdMap W u q)⁻¹).re|)
      (𝓝[<] s) atTop

theorem Gap2_of_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P929.Gap2 := by
  intro d e g h s φ hp hd hg hh q hq hb hn
  have k : P114.Off d g q := ⟨hq.2.2.1, hq.2.2.2⟩
  have hb0 := k.pos hp.marks hg
  have hn' := negative_transfer hp hq hb hn
  have hprobe : probe d q ∈ P114.Hu d (bornRegion d g q) := by
    obtain ⟨w, hw, _, he⟩ := k.probe hp.marks
    simpa only [probe, he] using hw
  have hescape := h2 (P106.drv g) (P114.tl g)
    (birthTime d g q).toNNReal (P114.Hu d (bornRegion d g q))
    (P114.tl_trace hg) hg.drv_cont hg.drv_zero hb0 (k.cutOff hp.marks hg)
    (probe d q) hprobe
  change Tendsto (fun u : ℝ => |(reciprocal d g u q).re|)
    (𝓝[<] ((birthTime d g q).toNNReal : ℝ)) atTop at hescape
  obtain ⟨C, _, hC⟩ := h1 d e g h s φ hp hd hg hh
  have hsign :
      (∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ),
        (reciprocal d g u q).re < 0) ↔
      ∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ),
        (reciprocal e h (φ u.toNNReal) q).re < 0 := by
    apply eventually_congr
    filter_upwards [hescape (eventually_gt_atTop C),
      Ioo_mem_nhdsLT (show (0 : ℝ) < (birthTime d g q).toNNReal from hb0)]
      with u hu huI
    have he : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ huI.1.le
    have hur : u.toNNReal < (birthTime d g q).toNNReal := by
      change (u.toNNReal : ℝ) < (birthTime d g q).toNNReal
      simpa only [he] using huI.2
    have hqu : q ∈ targetComponent d g u.toNNReal :=
      mem_target_before_birth d g q ((ENNReal.coe_lt_coe.2 hur).trans_eq
        (ENNReal.coe_toNNReal hq.2.1.ne))
    obtain ⟨a, b, ha, hab, hmap⟩ := hC u.toNNReal (hur.trans_le hb)
    have hu' : C < |(reciprocal d g u.toNNReal q).re| := by rwa [he]
    simpa only [he] using (reciprocal_sign ha hab hu' (hmap q hqu)).symm
  have hclock := late_prefix hp.cont hp.mono hp.zero hb hb0
    (P := fun u : ℝ => (reciprocal e h (φ u.toNNReal) q).re < 0)
    (Q := fun v : ℝ => (reciprocal e h v q).re < 0)
    (fun r _ => by simp only [Real.toNNReal_coe])
  have hs : S05.birthSide d g q = true ↔ S05.birthSide e h q = true := by
    rw [side_reciprocal hn, side_reciprocal hn', hp.birth hq hb,
      ENNReal.toNNReal_coe]
    exact hsign.trans hclock
  simpa using hs

end CriticalFK.P971
