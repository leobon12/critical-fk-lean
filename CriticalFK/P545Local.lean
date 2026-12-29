import CriticalFK.P545Surface
import CriticalFK.P701Zoom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! P545: locality and smooth comparison for the kernels of the surface, from `SharedWall`, `SmoothClass` and L7.26. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

theorem restrict_congr {U : Window} {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ (U : Set ℂ), f z = g z) (F : PlaneField) :
    restrictField U (F + regular ⊤ f) = restrictField U (F + regular ⊤ g) := by
  ext φ
  rw [P701.restrict_apply, P701.restrict_apply]
  change F _ + regular ⊤ f _ = F _ + regular ⊤ g _
  rw [Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _),
    Lib.N25_2.regular_apply (hg.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ (U : Set ℂ)
  · simp only [h z hz]
  · have : InteractingSLE.GFF.testIncl U ⊤ φ z = 0 := by
      rw [InteractingSLE.GFF.coe_testIncl le_top]
      exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    simp [this]

/-- Cut-off: equal to f on the ball of radius n, compact support. -/
theorem exists_cutoff {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ∃ g : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ z ∈ Metric.ball (0 : ℂ) n, g z = f z) ∧
      ∀ z, f z = 0 → g z = 0 := by
  let χ : ContDiffBump (0 : ℂ) := ⟨n + 1,n + 2,by positivity,by linarith⟩
  refine ⟨fun z => χ z * f z, χ.contDiff.mul hf, χ.hasCompactSupport.mul_right, fun z hz => ?_, fun z hz => by simp [hz]⟩
  have h1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by change (n : ℝ) ≤ n + 1; linarith) hz))
  simp [h1]

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}
namespace Carrier

theorem nu_prob (c : Carrier x ξ i) (hi : FieldInputMeasurable) : IsProbabilityMeasure c.nu := by
  have := c.prob hi
  exact (Measure.isProbabilityMeasure_map_iff (c.fields_aem hi)).2 inferInstance

theorem nu_snd (c : Carrier x ξ i) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) :
    c.nu.map Prod.snd ≪ S10.auxiliaryLaw := by
  have h := (c.nu_ac hS hU).map measurable_snd
  have h1 : (P701.freeRealLaw.prod S10.auxiliaryLaw).map Prod.snd ≪ S10.auxiliaryLaw :=
    Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  exact h.trans h1

/-- (i) On the event of a whole wall around K in U the kernel is a function of the fields on U. -/
theorem local_on (c : Carrier x ξ i) (hw : SharedWall) (h : P8_7_actual) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (hh : S10.U6_1h) [IsFiniteMeasure c.law] {K : Set ℂ} (hK : IsCompact K) (U : Window) :
    ∃ Q : Kernel (S15.LocalPair U) (ℕ → ℝ≥0∞ × ℝ≥0∞), IsMarkovKernel Q ∧
      ∀ᵐ F ∂c.nu, Walled K U F.2 → c.ker K F = Q (S16.localFields U F) := by
  have hi := fieldInputs hS hU
  have := c.nu_prob hi
  have : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  refine local_kernel (P589.localFields_measurable U) (c.ker K) {F | Walled K U F.2} fun P hP h1 h2 hl => ?_
  obtain ⟨A, -, hA, hAe⟩ := (walled_null hh hK U).exists_measurable_superset_ae_eq
  have hJ : ∀ᵐ p ∂P, p.1.2 ∈ A ↔ Walled K U p.1.2 := by
    have h3 : ∀ᵐ J ∂c.nu.map Prod.snd, J ∈ A ↔ Walled K U J :=
      (c.nu_snd hS hU).ae_le (hAe.mono fun J hJ => by simpa using hJ.to_iff)
    exact ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le (ae_of_ae_map measurable_snd.aemeasurable h3))
  let B : Set (Fields × Fields) := {p | p.1.2 ∈ A}
  have hB : MeasurableSet B := measurable_fst.snd hA
  by_cases h0 : P B = 0
  · filter_upwards [hJ, measure_eq_zero_iff_ae_notMem.1 h0] with p a b d
    exact (b (a.2 d)).elim
  have hc : cond P B ≪ P := cond_absolutelyContinuous
  have hcp : IsProbabilityMeasure (cond P B) := cond_isProbabilityMeasure h0
  have hcB : ∀ᵐ p ∂cond P B, p ∈ B := ae_cond_mem hB
  rw [c.nu_eq hi] at h1 h2
  obtain ⟨Q, q1, q2, q3, q4⟩ := hw _ c.surface c.units c.isSurface c.positive c.limits K U hK (cond P B) hcp
    ((hc.map measurable_fst).trans h1) ((hc.map measurable_snd).trans h2) (by
      filter_upwards [hc.ae_le hl, hc.ae_le hJ, hcB] with p a b d
      exact ⟨a, b.1 d⟩)
  have h5 := c.ker_coupling h hi hK U q1 q2 q3 q4
  have h6 : ∀ᵐ p ∂P.restrict B, c.ker K p.1 = c.ker K p.2 := by
    refine Measure.AbsolutelyContinuous.ae_le ?_ h5
    exact (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top P B)))
  filter_upwards [(ae_restrict_iff' hB).1 h6, hJ] with p a b d
  exact a (b.2 d)

/-- The class of the fields is kept by smooth changes with compact support. -/
theorem nu_change (c : Carrier x ξ i) (hs : SmoothClass) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) {f : ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : c.nu.map (S16.changedFields f) ≪ c.nu := by
  obtain ⟨h1, h2⟩ := c.nu_class hS hU hB
  have hT := P544.measurable_changedFields f
  have hadd : Measurable fun h : PlaneField => h + regular ⊤ f := Lib.N25_2.measurable_add_fld _
  have hq : Measurable fun s : ST2.State => ST2.localField 2 s.1 :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  have hSh : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have hu : IsProbabilityMeasure P701.unitRealLaw := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have e : P701.freeRealLaw = ((ST2.Pcrit : Measure ST2.State).prod (gaussianReal 0 1)).map
      fun p => shift (ST2.localField 2 p.1.1) p.2 := by
    have a1 := Measure.map_prod_map (ST2.Pcrit : Measure ST2.State) (gaussianReal 0 1) hq measurable_id
    rw [Measure.map_id] at a1
    unfold P701.freeRealLaw
    rw [show P701.unitRealLaw = (ST2.Pcrit : Measure ST2.State).map fun s => ST2.localField 2 s.1 from rfl, a1,
      Measure.map_map hSh (hq.prodMap measurable_id)]
    rfl
  have h3 : P701.freeRealLaw.map (fun h => h + regular ⊤ f) ≪ P701.freeRealLaw := by rw [e]; exact hs f hf hc
  have hfr : IsProbabilityMeasure P701.freeRealLaw := (Measure.isProbabilityMeasure_map_iff hSh.aemeasurable).2 inferInstance
  have h4 : (P701.freeRealLaw.prod S10.auxiliaryLaw).map (S16.changedFields f) =
      (P701.freeRealLaw.map fun h => h + regular ⊤ f).prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map P701.freeRealLaw S10.auxiliaryLaw hadd measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  refine (h1.map hT).trans (Measure.AbsolutelyContinuous.trans ?_ h2)
  rw [h4]
  exact h3.prod Measure.AbsolutelyContinuous.rfl

/-- (ii) A smooth change with compact support which vanishes near K does not change the kernel. -/
theorem ker_change (c : Carrier x ξ i) (hs : SmoothClass) (h26 : L7_26_actual) (h : P8_7_actual)
    (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) [IsFiniteMeasure c.law] {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hn : S16.ConstantNear K f 0) :
    ∀ᵐ F ∂c.nu, c.ker K (S16.changedFields f F) = c.ker K F := by
  have hi := fieldInputs hS hU
  have := c.nu_prob hi
  obtain ⟨V, hV, hKV, hfV⟩ := hn
  have hT := P544.measurable_changedFields f
  have hm : Measurable fun F : Fields => (F,S16.changedFields f F) := measurable_id.prodMk hT
  have hscale := c.isSurface.1.1.1.2.1
  have hr : Tendsto (fun j => c.surface.primary.scale j / c.surface.primary.scale j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (div_self (hscale j).1.ne').symm
  have e1 : (c.nu.map fun F => (F,S16.changedFields f F)).map Prod.fst = c.nu := by
    rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  have e2 : (c.nu.map fun F => (F,S16.changedFields f F)).map Prod.snd = c.nu.map (S16.changedFields f) := by
    rw [Measure.map_map measurable_snd hm]; rfl
  obtain ⟨Q, q1, q2, q3, -, -, q4⟩ := h26 .free .free _ _ c.surface c.surface c.units 1 c.isSurface c.isSurface c.positive
    c.limits c.limits one_pos hr K ⟨V,hV⟩ hK hKV (c.nu.map fun F => (F,S16.changedFields f F))
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance)
    (by rw [e1, c.nu_eq hi]) (by rw [e2, ← c.nu_eq hi]; exact c.nu_change hs hS hU hB hf hc) (by
      have hG : MeasurableSet {p : Fields × Fields | p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ f} :=
        (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).inter
          (measurableSet_eq_fun measurable_snd.fst ((Lib.N25_2.measurable_add_fld _).comp measurable_fst.fst))
      exact ((ae_map_iff hm.aemeasurable hG).2 (ae_of_all _ fun F => ⟨rfl, rfl⟩)).mono fun p hp =>
        ⟨hp.1, f, ⟨hf, ⟨0, by simpa using hc⟩, fun z hz => by simpa using hfV z hz⟩, hp.2⟩)
  exact (ae_of_ae_map hm.aemeasurable (c.ker_coupling h hi hK ⟨V,hV⟩ q1 q2 q3 q4)).mono fun F hF => hF.symm

/-- (iii) The same for every smooth change, bounded or not, along laws of typical fields. -/
theorem ker_smooth (c : Carrier x ξ i) (hw : SharedWall) (hs : SmoothClass) (h26 : L7_26_actual) (h : P8_7_actual)
    (he : WholeWallExhaustion) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hh : S10.U6_1h)
    (hB : P705.BothColours) [IsFiniteMeasure c.law]
    {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hn : S16.ConstantNear K f 0)
    {μ : Measure Fields} (h1 : μ ≪ c.nu) (h2 : μ.map (S16.changedFields f) ≪ c.nu) :
    ∀ᵐ F ∂μ, c.ker K (S16.changedFields f F) = c.ker K F := by
  choose g g1 g2 g3 g4 using exists_cutoff hf
  choose Q hQ hloc using fun n => c.local_on hw h hS hU hh hK (ballWindow n)
  have hloc' := ae_all_iff.2 hloc
  have a1 : ∀ᵐ F ∂μ, ∀ n, c.ker K (S16.changedFields (g n) F) = c.ker K F := h1.ae_le (ae_all_iff.2 fun n =>
    c.ker_change hs h26 h hS hU hB hK (g1 n) (g2 n) (by
      obtain ⟨V, hV, hKV, hfV⟩ := hn
      exact ⟨V, hV, hKV, fun z hz => g4 n z (hfV z hz)⟩))
  have a2 := ae_of_ae_map (P544.measurable_changedFields f).aemeasurable (h2.ae_le hloc')
  have a3 : ∀ᵐ F ∂μ, ∀ m n, Walled K (ballWindow n) F.2 →
      c.ker K (S16.changedFields (g m) F) = Q n (S16.localFields (ballWindow n) (S16.changedFields (g m) F)) :=
    ae_all_iff.2 fun m => ae_of_ae_map (P544.measurable_changedFields (g m)).aemeasurable
      (((h1.map (P544.measurable_changedFields _)).trans (c.nu_change hs hS hU hB (g1 m) (g2 m))).ae_le hloc')
  have a4 : ∀ᵐ F ∂μ, ∃ n, Walled K (ballWindow n) F.2 :=
    h1.ae_le (ae_of_ae_map measurable_snd.aemeasurable ((c.nu_snd hS hU).ae_le (walled_some he hK)))
  filter_upwards [a1, a2, a3, a4] with F b1 b2 b3 ⟨n, b4⟩
  have e : S16.localFields (ballWindow n) (S16.changedFields f F) =
      S16.localFields (ballWindow n) (S16.changedFields (g n) F) :=
    Prod.ext (restrict_congr hf.continuous (g1 n).continuous (fun z hz => (g3 n z hz).symm) F.1) rfl
  rw [b2 n b4, e, ← b3 n n b4, b1 n]

end Carrier
end
end CriticalFK.P545
