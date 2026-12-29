import CriticalFK.P1949Facts
import CriticalFK.P1949Area
import CriticalFK.P887Parameter
import CriticalFK.I01StatementsActualCharts

/-! P1949: the actual block against the reference law. For events of the outside data the law of (parameter, payload) of an actual block has a density
against the reference law which reads the parameter only (`transfer`). So the facts and the law of the costs hold for the actual block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- Parameter and payload of an actual block. -/
def blockAt (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) : Block :=
  (scaleParameter c b (L.cut c z).1,(L.actual c b z).2)

theorem out_measurable (hex : IsBlockExtraction p F L) : Measurable fun z => outsideOf c (L.cut c z) := by
  have h := hex.2.2.2.2.1 c
  have h1 : Measurable (outsideOf c) := by
    unfold outsideOf
    refine measurable_fst.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun b => ?_) (by fun_prop))
    split_ifs
    · fun_prop
    · exact measurable_const
  exact h1.comp h

theorem payload_measurable (hex : IsBlockExtraction p F L) (b : Fin c.blocks) : Measurable fun z => (L.actual c b z).2 := (hex.2.2.2.1 c b).snd

/-- A pair (o,u) whose second member has the conditional law of ρ given the parameter s(o), and s(o) has null sets of ρ: for events of o the pair
(s(o),u) has a density against ρ which reads s only. -/
theorem density_of {Z O S U : Type} [MeasurableSpace Z] [MeasurableSpace O] [MeasurableSpace S] [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    {Q : Measure Z} [IsFiniteMeasure Q] {o : Z → O} (ho : Measurable o) {u : Z → U} (hu : Measurable u) {s : O → S} (hs : Measurable s)
    {ρ : Measure (S × U)} [IsFiniteMeasure ρ] (key : Q.map (fun z => (o z,u z)) = (Q.map o) ⊗ₘ ρ.condKernel.comap s hs)
    (hac : Q.map (fun z => s (o z)) ≪ ρ.fst) {A : Set O} (hA : MeasurableSet A) :
    ∃ d : S → ℝ≥0∞, Measurable d ∧ ∀ G : S × U → ℝ≥0∞, Measurable G →
      ∫⁻ z in o ⁻¹' A, G (s (o z),u z) ∂Q = ∫⁻ x, d x.1 * G x ∂ρ := by
  let θ : Measure S := ((Q.map o).restrict A).map s
  have hθ : θ ≪ ρ.fst := by
    refine Measure.AbsolutelyContinuous.trans ?_ hac
    have h2 : Q.map (fun z => s (o z)) = (Q.map o).map s := (Measure.map_map hs ho).symm
    rw [h2]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hs
  refine ⟨θ.rnDeriv ρ.fst,Measure.measurable_rnDeriv _ _,fun G hG => ?_⟩
  have hO : IsFiniteMeasure (Q.map o) := Measure.isFiniteMeasure_map _ _
  have hd : ρ.fst.withDensity (θ.rnDeriv ρ.fst) = θ := Measure.withDensity_rnDeriv_eq _ _ hθ
  have hg : Measurable fun s => ∫⁻ w, G (s,w) ∂ρ.condKernel s := hG.lintegral_kernel_prod_right'
  have mG : Measurable fun q : O × U => A.indicator (fun _ => (1:ℝ≥0∞)) q.1 * G (s q.1,q.2) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul (hG.comp ((hs.comp measurable_fst).prodMk measurable_snd))
  have e1 : ∫⁻ z in o ⁻¹' A, G (s (o z),u z) ∂Q = ∫⁻ z, A.indicator (fun _ => (1:ℝ≥0∞)) (o z) * G (s (o z),u z) ∂Q := by
    rw [← lintegral_indicator (ho hA)]
    refine lintegral_congr fun z => ?_
    by_cases hz : o z ∈ A
    · rw [indicator_of_mem (show z ∈ o ⁻¹' A from hz), indicator_of_mem hz, one_mul]
    · rw [indicator_of_notMem (show z ∉ o ⁻¹' A from hz), indicator_of_notMem hz, zero_mul]
  have e2 := lintegral_map (μ := Q) mG (ho.prodMk hu)
  rw [e1]
  refine e2.symm.trans ?_
  rw [key, Measure.lintegral_compProd mG]
  have e3 : ∀ a : O, ∫⁻ w, A.indicator (fun _ => (1:ℝ≥0∞)) a * G (s a,w) ∂ρ.condKernel.comap s hs a =
      A.indicator (fun a => ∫⁻ w, G (s a,w) ∂ρ.condKernel (s a)) a := fun a => by
    have hGa : Measurable fun w => G (s a,w) := hG.comp measurable_prodMk_left
    rw [Kernel.comap_apply, lintegral_const_mul _ hGa]
    by_cases ha : a ∈ A <;> simp [ha]
  simp only [e3]
  rw [lintegral_indicator hA]
  have e4 : ∫⁻ a in A, ∫⁻ w, G (s a,w) ∂ρ.condKernel (s a) ∂Q.map o = ∫⁻ s, ∫⁻ w, G (s,w) ∂ρ.condKernel s ∂θ := (lintegral_map hg hs).symm
  have mT : Measurable fun x : S × U => θ.rnDeriv ρ.fst x.1 * G x := ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul hG
  have e5 : ∫⁻ x, θ.rnDeriv ρ.fst x.1 * G x ∂ρ = ∫⁻ s, θ.rnDeriv ρ.fst s * ∫⁻ w, G (s,w) ∂ρ.condKernel s ∂ρ.fst := by
    have h1 : ∫⁻ x, θ.rnDeriv ρ.fst x.1 * G x ∂ρ = ∫⁻ x, θ.rnDeriv ρ.fst x.1 * G x ∂(ρ.fst ⊗ₘ ρ.condKernel) :=
      congrArg (fun m : Measure (S × U) => ∫⁻ x, θ.rnDeriv ρ.fst x.1 * G x ∂m) (ρ.disintegrate ρ.condKernel).symm
    rw [h1, Measure.lintegral_compProd mT]
    refine lintegral_congr fun s => ?_
    have hGs : Measurable fun w => G (s,w) := hG.comp measurable_prodMk_left
    exact lintegral_const_mul (θ.rnDeriv ρ.fst s) hGs
  have e6 := lintegral_withDensity_eq_lintegral_mul ρ.fst (Measure.measurable_rnDeriv θ ρ.fst) hg
  rw [hd] at e6
  rw [e4, e5, e6]
  rfl

/-- The payload of the block b given the outside data. -/
theorem block_law (hR : L7_15_readers) (hf : U7_4_factorization_actual) (hex : IsBlockExtraction p F L) (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ)
    [hr : IsFiniteMeasure (L.reference c b)] (hs : Measurable fun o : OutsideData => scaleParameter c b o.1) :
    (limitChartMeasure p c bound).map (fun z => (outsideOf c (L.cut c z),(L.actual c b z).2)) =
      ((limitChartMeasure p c bound).map fun z => outsideOf c (L.cut c z)) ⊗ₘ (L.reference c b).condKernel.comap (fun o => scaleParameter c b o.1) hs := by
  obtain ⟨R,hR⟩ := hR Ω p F L hex
  have hfac := hf Ω p F L hex R hR c hc bound
  have hbor := (I01.data_of hex hR hc bound).1
  have := finite_limitChart (c := c) hex bound
  let D := chartExperiment p L R c bound
  have hrf : ∀ b, IsFiniteMeasure (D.reference b) := hbor.1
  have ho := out_measurable (c := c) hex
  have hu := fun b => payload_measurable (c := c) hex b
  have hO : IsFiniteMeasure ((limitChartMeasure p c bound).map fun z => outsideOf c (L.cut c z)) := Measure.isFiniteMeasure_map _ _
  have hac : D.actual = ((limitChartMeasure p c bound).map fun z => outsideOf c (L.cut c z)) ⊗ₘ F08.priorKernel D.reference D.parameter hbor.2.1 := by
    have h1 : D.actual = D.actual.fst ⊗ₘ D.prior := hfac
    have h2 : D.prior = F08.priorKernel D.reference D.parameter hbor.2.1 := by
      unfold S13.ChartExperiment.prior; rw [dite_eq_left hbor]
    have h3 : D.actual.fst = (limitChartMeasure p c bound).map fun z => outsideOf c (L.cut c z) := by
      change ((limitChartMeasure p c bound).map fun z => (outsideOf c (L.cut c z),fun b => (L.actual c b z).2)).fst = _
      rw [Measure.fst, Measure.map_map measurable_fst (ho.prodMk (measurable_pi_iff.2 hu))]
      rfl
    rw [h2, h3] at h1; exact h1
  have h1 := congrArg (Measure.map (Prod.map id fun u : Fin c.blocks → BlockPayload => u b)) hac
  change ((limitChartMeasure p c bound).map fun z => (outsideOf c (L.cut c z),fun b => (L.actual c b z).2)).map _ = _ at h1
  rw [Measure.map_map (measurable_id.prodMap (measurable_pi_apply b)) (ho.prodMk (measurable_pi_iff.2 hu)),
    ← Measure.compProd_map (measurable_pi_apply b)] at h1
  refine h1.trans ?_
  congr 1
  ext1 o
  rw [Kernel.map_apply _ (measurable_pi_apply b)]
  change (Measure.pi fun i => (D.reference i).condKernel (D.parameter i o)).map (Function.eval b) = _
  rw [(measurePreserving_eval _ b).map_eq]
  rfl

theorem transfer (hR : L7_15_readers) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists)
    (hex : IsBlockExtraction p F L) (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ) {A : Set OutsideData} (hA : MeasurableSet A) :
    ∃ d : BlockParameter → ℝ≥0∞, Measurable d ∧ ∀ G : Block → ℝ≥0∞, Measurable G →
      ∫⁻ z in (fun z => outsideOf c (L.cut c z)) ⁻¹' A, G (blockAt L c b z) ∂limitChartMeasure p c bound = ∫⁻ x, d x.1 * G x ∂L.reference c b := by
  have := finite_limitChart (c := c) hex bound
  have hr : IsProbabilityMeasure (L.reference c b) := (hex.2.2.1 c b).1
  have hs : Measurable fun o : OutsideData => scaleParameter c b o.1 := by
    obtain ⟨R,hR⟩ := hR Ω p F L hex
    exact ((hR c hc).1 b).comp measurable_fst
  exact density_of (out_measurable hex) (payload_measurable hex b) hs (block_law hR hf hex hc b bound hs)
    (P887.parameter_ac P967.readout_borel h16 hcomplete hex hc b bound) hA

/-- Null sets of the reference law are null for the actual block. -/
theorem actual_ae (hR : L7_15_readers) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists)
    (hex : IsBlockExtraction p F L) (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ) {S : Block → Prop} (hS : ∀ᵐ x ∂L.reference c b, S x) :
    ∀ᵐ z ∂limitChartMeasure p c bound, S (blockAt L c b z) := by
  obtain ⟨d,-,h⟩ := transfer hR hf h16 hcomplete hex hc b bound (A := univ) .univ
  let N := toMeasurable (L.reference c b) {x | ¬S x}
  have hN : L.reference c b N = 0 := by rw [measure_toMeasurable]; exact hS
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h1 := h (N.indicator 1) (measurable_one.indicator hm)
  have h2 : ∫⁻ x, d x.1 * N.indicator 1 x ∂L.reference c b = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
    rw [indicator_of_notMem hx, mul_zero]; rfl
  have hma : Measurable (blockAt L c b) := by
    obtain ⟨R,hR⟩ := hR Ω p F L hex
    exact ((hR c hc).1 b |>.comp (hex.2.2.2.2.1 c).fst).prodMk (payload_measurable hex b)
  rw [h2, show (fun z => outsideOf c (L.cut c z)) ⁻¹' (univ : Set OutsideData) = univ from rfl, Measure.restrict_univ] at h1
  have h3 := (lintegral_eq_zero_iff ((measurable_one.indicator hm).comp hma)).1 h1
  filter_upwards [h3] with z hz
  by_contra hcon
  have : blockAt L c b z ∈ N := subset_toMeasurable _ _ hcon
  simp [indicator_of_mem this] at hz

end CriticalFK.P1949
