import CriticalFK.P1919Frame
import CriticalFK.P465Soft
import CriticalFK.P534Charts

/-! P1919: the frame of the marked sphere is fresh, given the tree and the finite maps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1919
open S08 S48 I01 P1637 P1699 P534 H23

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {x : RawSurfaceData Ω}

/-- **The fresh frame.** -/
theorem fresh_of [StandardBorelSpace Ω] (hx : UnitBare n x) (hf : FramedR x) : FreshFrame x := by
  obtain ⟨Ω₀, Z, _, _, _, _, T, Φ, q, κ, k, hR, h, h0, hq, hμ, ha, ht, hκ, ik, hS, hN⟩ := hf
  obtain ⟨iκ, J, sJ, j₁, j₂, hgood, hJ, hk⟩ := hκ
  intro f g mf hg
  have hp := unit_prob hx
  have mP := unit_past hx
  have mr := reframed_measurable hg
  have pq : IsProbabilityMeasure (x.primary.law.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 hp
  have pN : IsProbabilityMeasure (x.primary.law.map (neutralPast x)) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 hp
  -- over one pair of disks
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hgood.mono fun r hr => hr.2.valid.1.1
  obtain ⟨pρ, hρ, a1, a2⟩ := P1816.reweighted j₂ hv
  have hg' : ∀ᵐ y ∂(J.prod P494.unif).withDensity P1816.dens, PalmGood y.1.1 :=
    a1.ae_le (Measure.quasiMeasurePreserving_fst.ae (hgood.mono fun r hr => hr.1))
  have hfib := hμ.small.ae_le (P1699.fibre_ae hk hg')
  have hq1 : ∀ᵐ y ∂x.primary.law.map q, ∫⁻ z, g z ∂(allK κ).map drawnSphere (rootsOf Φ y) =
      ∫⁻ z, reframed g z ∂(allK κ).map drawnSphere (rootsOf Φ y) := by
    filter_upwards [ae_of_ae_map hR.aemeasurable hfib] with y hy
    rw [drawn_int κ _ hg, drawn_int κ _ mr]
    exact lintegral_congr_ae (hy.mono fun v hv => (refr_twice hv hg).symm)
  -- on the events of the pair
  have hset : ∀ {G : S09.SphereMarked → ℝ≥0∞}, Measurable G → ∀ {C : Set (Core Z)}, MeasurableSet C →
      ∫⁻ ω, (q ⁻¹' C).indicator (fun ω => G (x.sphere ω)) ω ∂x.primary.law =
        ∫⁻ y, C.indicator (fun y => ∫⁻ z, G z ∂(allK κ).map drawnSphere (rootsOf Φ y)) y ∂x.primary.law.map q := fun {G} hG {C} hC => by
    have m1 : Measurable fun w : Core Z × S09.SphereMarked => (Prod.fst ⁻¹' C).indicator (fun w => G w.2) w :=
      (hG.comp measurable_snd).indicator (measurable_fst hC)
    have e1 := (lintegral_map (μ := x.primary.law) m1 (hq.prodMk hx.sphere)).symm
    refine Eq.trans ?_ (e1.trans ?_)
    · rfl
    rw [hS, Measure.lintegral_compProd m1]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp [indicator, hy]
    · simp [indicator, hy]
  -- on the events of the tree
  have hmean : ∀ {G : S09.SphereMarked → ℝ≥0∞}, Measurable G → Measurable fun t => ∫⁻ z, G z.2 ∂k t := fun hG =>
    (hG.comp measurable_snd).lintegral_kernel
  have hall : ∀ {F : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ≥0∞} {G : S09.SphereMarked → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ ω, F (neutralPast x ω) * G (x.sphere ω) ∂x.primary.law =
        ∫⁻ v, F v * ∫⁻ z, G z.2 ∂k v.1 ∂x.primary.law.map (neutralPast x) := fun {F G} hF hG => by
    have m1 : Measurable fun w : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × (Core Z × S09.SphereMarked) => F w.1 * G w.2.2 :=
      (hF.comp measurable_fst).mul (hG.comp measurable_snd.snd)
    refine ((lintegral_map (μ := x.primary.law) m1 (mP.prodMk (hq.prodMk hx.sphere))).symm).trans ?_
    rw [hN, Measure.lintegral_compProd m1]
    have m2 : Measurable fun z : Core Z × S09.SphereMarked => G z.2 := hG.comp measurable_snd
    exact lintegral_congr fun v => lintegral_const_mul (F v) m2
  let τ := (x.primary.law.map (neutralPast x)).map Prod.fst
  have pτ : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 pN
  have hτ : (fun t => ∫⁻ z, g z.2 ∂k t) =ᵐ[τ] fun t => ∫⁻ z, reframed g z.2 ∂k t := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hmean hg) (hmean mr) fun B hB _ => ?_
    have mt : Measurable fun ω => (neutralPast x ω).1 := mP.fst
    obtain ⟨C, hC, hBC⟩ := P465.determined (P := x.primary.law) hq (X := fun ω => (neutralPast x ω).1) ht
      (fun ω ω' h1 h2 e => by
        change (x.primary.limit ω).tree = (x.primary.limit ω').tree
        rw [h1, h2, e]) (mt hB)
    have key : ∀ {G : S09.SphereMarked → ℝ≥0∞}, Measurable G → ∫⁻ t in B, ∫⁻ z, G z.2 ∂k t ∂τ =
        ∫⁻ ω, (q ⁻¹' C).indicator (fun ω => G (x.sphere ω)) ω ∂x.primary.law := fun {G} hG => by
      have mI : Measurable fun v : S12.PrimaryInput × (ℕ → UnmarkedSample) => B.indicator (1 : S12.PrimaryInput → ℝ≥0∞) v.1 :=
        (measurable_one.indicator hB).comp measurable_fst
      rw [← lintegral_indicator hB, lintegral_map ((hmean hG).indicator hB) measurable_fst]
      refine Eq.trans ?_ ((hall mI hG).symm.trans (lintegral_congr_ae (hBC.mono fun ω hω => ?_)))
      · refine lintegral_congr fun v => ?_
        by_cases hv : v.1 ∈ B <;> simp [indicator, hv]
      · by_cases hv : (neutralPast x ω).1 ∈ B
        · have := hω.1 hv
          simp [indicator, hv, this]
        · have : ¬ q ω ∈ C := fun h => hv (hω.2 h)
          simp [indicator, hv, this]
    rw [key hg, key mr, hset hg hC, hset mr hC]
    refine lintegral_congr_ae (hq1.mono fun y hy => ?_)
    by_cases hC' : y ∈ C
    · simp only [indicator_of_mem hC']; exact hy
    · simp only [indicator_of_notMem hC']
  rw [hall mf hg, hall mf mr]
  exact lintegral_congr_ae ((ae_of_ae_map measurable_fst.aemeasurable hτ).mono fun v hv => congrArg (f v * ·) hv)

end CriticalFK.P1919
#print axioms CriticalFK.P1919.fresh_of
