import CriticalFK.P563Density
import CriticalFK.P563BlockReindex
import CriticalFK.F08Operations

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P563

theorem map_withDensity_read {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (H : Ω → X) (hH : Measurable H)
    (d : X → ℝ≥0∞) (hd : Measurable d) :
    (P.withDensity (d ∘ H)).map H = (P.map H).withDensity d := by
  ext A hA
  rw [Measure.map_apply hH hA, withDensity_apply _ (hH hA), withDensity_apply _ hA,
    setLIntegral_map hA hd hH]
  rfl

/-- A density that reads only the conditioning variable preserves its kernel,
including when the resulting finite measure has mass zero. -/
theorem weighted_kernel_projection {E X S U : Type}
    [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    (R A : Measure E) [IsFiniteMeasure R] [IsFiniteMeasure A]
    (x : E → X) (u : E → U) (s : X → S)
    (hx : Measurable x) (hu : Measurable u) (hs : Measurable s)
    (K : Kernel S U) [IsMarkovKernel K] (w : X → ℝ≥0∞) (hw : Measurable w)
    (hA : A = R.withDensity (w ∘ x))
    (hR : R.map (fun e => (x e, u e)) =
      (R.map x) ⊗ₘ K.comap s hs) :
    let Q := A.map (fun e => (s (x e), u e))
    Q = Q.fst ⊗ₘ K := by
  let M := (R.map x).withDensity w
  have hM : A.map x = M := by
    rw [hA]
    exact map_withDensity_read R x hx w hw
  have : IsFiniteMeasure M := hM ▸ inferInstance
  have hAU : A.map (fun e => (x e, u e)) = M ⊗ₘ K.comap s hs := by
    rw [hA]
    change (R.withDensity ((fun z : X × U => w z.1) ∘ (fun e => (x e, u e)))).map
      (fun e => (x e, u e)) = _
    calc
      _ = (R.map (fun e => (x e, u e))).withDensity (fun z => w z.1) :=
        map_withDensity_read R _ (hx.prodMk hu) _ (hw.comp measurable_fst)
      _ = M ⊗ₘ K.comap s hs := by
        rw [hR]
        exact (Measure.withDensity_compProd hw).symm
  have hQ : A.map (fun e => (s (x e), u e)) = (M.map s) ⊗ₘ K := by
    calc
      _ = (A.map (fun e => (x e, u e))).map (fun z : X × U => (s z.1, z.2)) :=
        (Measure.map_map (hs.comp measurable_fst |>.prodMk measurable_snd)
          (hx.prodMk hu)).symm
      _ = (M.map s) ⊗ₘ K := by
        rw [hAU]
        exact F08.map_condition M (K.comap s hs) s hs K (ae_of_all _ fun _ => rfl)
  dsimp only
  rw [hQ, Measure.fst_compProd]

theorem completion_axes {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (F : I01.LocalReaders) (L : I01.BlockLimits Ω)
    (c : I01.FiniteChartCode) (bound : ℕ) (N : I01.CompletionLimits c)
    (hL : I01.ActualBlockLimits p F L)
    (hN : I01.IsCompletionLimit p F c bound L N)
    (hD : S13.L7_16 (I01.chartComparison p F c bound N)) :
    let law := (I01.limitChartMeasure p c bound).map
      (fun z => ((L.cut c z).1, fun b => (L.actual c b z).2))
    ∃ (hs : ∀ b, Measurable (I01.scaleParameter c b))
      (hμ : ∀ b, IsFiniteMeasure (L.reference c b)),
      letI := hμ
      law = law.fst ⊗ₘ F08.priorKernel (L.reference c) (I01.scaleParameter c) hs := by
  obtain ⟨hs, hμ, href⟩ := hN.2.2.2.2.2
  refine ⟨hs, hμ, ?_⟩
  let := hμ
  letI : IsProbabilityMeasure N.reference := hN.1
  letI : IsFiniteMeasure N.actual := hD.2.2.1
  have hu : Measurable (fun e : I01.ChartRecord c => fun b => (e.2 b).2) :=
    Measurable.of_eval fun b => (measurable_pi_apply b |>.comp measurable_snd).snd
  have hp : Measurable (fun z : I01.ChartScales ×
      (Fin c.blocks → I01.BlockParameter × I01.BlockPayload) =>
      (z.1, fun b => (z.2 b).2)) :=
    measurable_fst.prodMk (Measurable.of_eval fun b =>
      (measurable_pi_apply b |>.comp measurable_snd).snd)
  have hz : Measurable (fun z => ((L.cut c z).1, fun b => L.actual c b z)) :=
    (hL.2.1 c).fst.prodMk (Measurable.of_eval (hL.1 c))
  have hactual := congrArg (fun μ => μ.map (fun z : I01.ChartScales ×
      (Fin c.blocks → I01.BlockParameter × I01.BlockPayload) =>
      (z.1, fun b => (z.2 b).2))) hN.2.2.2.1
  rw [Measure.map_map hp (measurable_fst.fst.prodMk measurable_snd),
    Measure.map_map hp hz] at hactual
  have h := weighted_kernel_projection N.reference N.actual Prod.fst
    (fun e => fun b => (e.2 b).2) Prod.fst measurable_fst hu measurable_fst
    (F08.priorKernel (L.reference c) (I01.scaleParameter c) hs)
    (I01.limitDensity N) (Measure.measurable_rnDeriv _ _)
    (completion_density p F c bound N hD) href
  dsimp only [Function.comp_def] at hactual
  dsimp only at h ⊢
  rw [hactual] at h
  exact h

theorem AxesFactorization_of (h16 : I01.L7_16_actual)
    (hcomplete : I01.CompletionLimitExists) : I01.AxesFactorization := by
  intro Ω _ p F L hex R _ c hc bound
  have hlarge : ∀ᶠ j in atTop, 1 < p.scale j :=
    (tendsto_atTop.1 hex.1.1.1 2).mono fun j hj => lt_of_lt_of_le (by norm_num) hj
  obtain ⟨n, hn⟩ := eventually_atTop.1 hlarge
  let q := padPrimary p n
  let G : I01.LocalReaders := fun j => F (max n j)
  have hq : I01.IsBlockExtraction q G L := blockExtraction_pad p F L n hex
  obtain ⟨N, hN⟩ := hcomplete Ω q G L hq c hc bound
  have hD := h16 Ω q G L hq c hc bound N hN (fun j => hn _ (le_max_left n j))
  have h := completion_axes q G L c bound N hq.2.2.2 hN hD
  simpa only [q, limitChartMeasure_pad] using h

end CriticalFK.P563
