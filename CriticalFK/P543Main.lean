import CriticalFK.P543Germ
import CriticalFK.P555Laws
import CriticalFK.P325
import CriticalFK.I01TopCharts

/-! P543: U8.5-transverse, P8.3 and E8.1 (pp. 145--147). The array of germ readings is `I01.germArray` in its repaired
form, which is `P541.germArray` by definition. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P543
open CriticalFK.S15 CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The germ sample over one outcome. -/
def sampleOf (x : RawSurfaceData Ω) (ω : Ω) (w : S10.WallSample) : GermSample PalmSample :=
  ((x.realField ω, w.1), (fun j => ⟨primaryCoordinate x.primary ω j,
    (primaryCoordinate x.primary ω j).continuous⟩), fun j => x.primary.finite j ω)

/-- From the germ law back to the sample space. -/
theorem ae_sample (h : I01.FieldCompanionExtension) (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x)
    {p : GermSample PalmSample → Prop} (hp : ∀ᵐ s ∂rawGermLaw x, p s) :
    ∀ᵐ ω ∂x.primary.law, ∃ w, p (sampleOf x ω w) := by
  have : IsMarkovKernel fieldCompanionKernel := h.1
  have hs : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have hr : Measurable x.realField := Lib.N25_2.measurable_shiftMap.comp
    (((P11.measurable_localField 2).comp (hs.comp hx.1.2.1.fst.fst.fst)).prodMk hx.1.2.2.1)
  have hc : Measurable (fun ω => fun j => (⟨primaryCoordinate x.primary ω j,
      (primaryCoordinate x.primary ω j).continuous⟩ : I01.SphereMap)) :=
    measurable_pi_iff.2 fun j => (hx.2.1 j).1
  have hf : Measurable (fun ω => fun j => x.primary.finite j ω) :=
    measurable_pi_iff.2 fun j => (hx.1.1.1.2.1 j).2.1
  have hm : Measurable (fun q : Ω × S10.WallSample => sampleOf x q.1 q.2) :=
    ((hr.comp measurable_fst |>.prodMk measurable_snd.fst).prodMk
      ((hc.comp measurable_fst).prodMk (hf.comp measurable_fst)))
  have hK := P555.measurable_kernel_readout fieldCompanionKernel hx.1.2.1.fst.fst hm
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ᵐ s ∂(fieldCompanionKernel (x.sphere ω).1.1).map (fun w => sampleOf x ω w), p s :=
    Measure.ae_ae_of_ae_bind hK.aemeasurable hp
  filter_upwards [h1] with ω hω
  exact (ae_of_ae_map (hm.comp measurable_prodMk_left).aemeasurable hω).exists

/-- The core: at record scales the tangent germs contradict L8.2 and reciprocity. A row of a record array has the shared
input and all readings in the units `lengthUnits`, as L8.2 asks. -/
theorem no_record (hg : I01.L8_2_similarity_actual) (hc : I01.FieldCompanionExtension)
    (x : RawSurfaceData Ω) (ε : ℝ) (hx : IsRecordExtraction x ε) (hs : IsSharedInput (inputLaw x))
    (hl : HasSurfaceLimits x (lengthUnits ((rawPrototype x).quantile ε)))
    (ht : S15.U8_5_tangent (rawPrototype x) ε prototypeCompact tangentAxis
      (rawDirectionalCost x ((rawPrototype x).quantile ε) 32)) : False := by
  classical
  obtain ⟨hraw, hu, h0, -, -⟩ := hx
  set b := (rawPrototype x).quantile ε
  have hprob : IsProbabilityMeasure x.primary.law := hraw.1.1.1.2.2.1.1
  -- the bounded germ reading
  let Φ : GermSample PalmSample → ℝ := indicator {s | Small b s} fun _ => 1
  have hΦ : ∀ s, Φ s = 1 ↔ Small b s := fun s => by
    by_cases h : Small b s
    · simp [Φ, h]
    · simp [Φ, h]
  obtain ⟨c, hc1⟩ := hg Ω x hraw hs (lengthUnits b) (fun _ j => ⟨one_pos, hu j⟩) hl Φ (measurable_const.indicator (measurableSet_small hu))
    ⟨1, fun s => by
      by_cases h : Small b s
      · simp [Φ, h]
      · simp [Φ, h]⟩
    fun n => Measurable.indicator (m := (P541.germDataOf (rawGermLaw x) b).localProfileSigma 0 n)
      (@measurable_const _ _ _ ((P541.germDataOf (rawGermLaw x) b).localProfileSigma 0 n) _) (localSet_small _ b n)
  -- the reading on the sample space
  have key : ∀ a : ℂ, a ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ ω ∂x.primary.law,
      ((∀ᶠ m in atTop, upper x b ω (recentering a z) (P541.code m 0) < ∞) ↔ c = 1) := by
    intro a ha
    filter_upwards [hc1 a ha] with z hz
    filter_upwards [ae_sample hc x hraw hz] with ω ⟨w, hw⟩
    rw [← small_iff x hu ω (g := recentering a z) (s := sampleOf x ω w) ha fun _ _ => rfl, ← hΦ, hw]
  -- the value is one
  have hc2 : c = 1 := by
    by_contra hne
    obtain ⟨hm, -, i, hi⟩ := ht
    refine hi.ne' (((P571.law_ac x).prod Measure.AbsolutelyContinuous.rfl) ?_)
    rw [Measure.prod_apply_symm (hm i)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (key _ (Complex.exp_ne_zero (-(tangentAxis i) * Complex.I)))] with z hz
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hz)
    exact fun h => hne (h.1 (upper_of_directional x b ω z _ hω))
  -- two perpendicular directions at one point
  obtain ⟨z, h1, h2⟩ := ((key 1 one_ne_zero).and (key (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))).exists
  obtain ⟨ω, h3, h4⟩ := (h1.and h2).exists
  exact not_both x hu h0 ω z (h3.2 hc2) (h4.2 hc2)

/-- **U8.5-transverse**, p. 147. -/
theorem U8_5_transverse_of (h1 : CriticalFK.I01.RawRecordExtraction_repaired)
    (h2 : CriticalFK.I01.U8_5_tangent_repaired) (h3 : CriticalFK.I01.L8_2_similarity_actual)
    (h4 : CriticalFK.I01.FieldCompanionExtension) : CriticalFK.I01.U8_5_transverse := by
  intro Ω _ x hx hs hbad
  have hq : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 5) ∧ (1 : ℝ) / ((n : ℝ) + 5) ≤ 1/4 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  choose ε h5 h6 h7 using fun n : ℕ => hbad _ (hq n).1 (hq n).2
  obtain ⟨Ω', m, y, hy⟩ := h1 Ω x hx hs ε fun n => ⟨h5 n, (h6 n).trans_le (hq n).2, h7 n⟩
  obtain ⟨ε₁, e1, -, e3⟩ := h2 Ω' y ε hy
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε₁)
  have hlt : ε n < ε₁ := (h6 n).trans (by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ e1] at hn
    nlinarith)
  have h8 := (hy.1.2.1 (Nat.pair n 0)).2.2.1
  simp only [Nat.unpair_pair] at h8
  exact no_record h3 h4 (y n 0) (ε n) (hy.row n) (hy.1.2.2 n 0).2.2.2 h8 (e3 n hlt)

theorem P8_3_of (h1 : CriticalFK.I01.U8_5_transverse) : CriticalFK.I01.P8_3 := I01.P8_3_of h1

theorem E8_1_of (h1 : CriticalFK.I01.P8_3) : CriticalFK.I01.E8_1 :=
  I01.E8_1_of h1 P325.U8_5_scale_equivalence_of

end CriticalFK.P543

#print axioms CriticalFK.P543.U8_5_transverse_of
#print axioms CriticalFK.P543.P8_3_of
#print axioms CriticalFK.P543.E8_1_of
#print axioms CriticalFK.I01.U8_5_transverse
