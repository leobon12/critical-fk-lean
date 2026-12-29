import CriticalFK.P556Read
import CriticalFK.P556Mean
import CriticalFK.P1432Plan
import CriticalFK.P701Conv
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! P556: in the chart `marks` the reading at almost every point is a fixed number (products, equal kernels for inputs
which share a disk, zero-one law), and the conversion of p. 139 makes it one number for all points and directions. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P556
open I01

/-- Zero-one law at a point for the embedded input, chart `marks`; see `P556Plan.lean`. -/
def GermZeroOne : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ z ∂(volume : Measure ℂ),
    ∀ A S : Set SurfaceInput, MeasurableSet A → (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) →
      (∀ v ∈ S, ∀ w ∈ S, ∀ ρ : ℝ, 0 < ρ → P1432.SharedChild (Metric.closedBall z ρ) ⊤ v w → (v ∈ A ↔ w ∈ A)) →
      x.primary.law.map (surfaceInput x) A = 0 ∨ x.primary.law.map (surfaceInput x) Aᶜ = 0

/-- Two points have disjoint protected balls around them. -/
theorem two_balls {z w : ℂ} (h : z ≠ w) : ∃ (i j : ℕ) (δ : ℝ), 0 < δ ∧ i ≠ j ∧ disjointProtectedBalls {i, j} ∧
    Metric.closedBall z δ ⊆ protectedBall i ∧ Metric.closedBall w δ ⊆ protectedBall j := by
  have hd : 0 < dist z w := dist_pos.2 h
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show dist z w / 8 < dist z w / 4 by linarith)
  have near (u : ℂ) : ∃ i, Metric.closedBall u (dist z w / 16) ⊆ protectedBall i ∧
      protectedBall i ⊆ Metric.closedBall u (dist z w * 3 / 8) := by
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show u.re - dist z w / 64 < u.re by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show u.im - dist z w / 64 < u.im by linarith)
    have e : protectedBall (Encodable.encode ((a,b,ρ) : RationalBall)) =
        Metric.closedBall ((a : ℂ) + Complex.I * (b : ℂ)) ρ := by
      have : (0:ℝ) ≤ ρ := by linarith
      simp [protectedBall, protectedBallCode, this]
    have hc : dist u ((a : ℂ) + Complex.I * (b : ℂ)) ≤ dist z w / 32 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r1 : (u - ((a : ℂ) + Complex.I * (b : ℂ))).re = u.re - a := by simp
      have r2 : (u - ((a : ℂ) + Complex.I * (b : ℂ))).im = u.im - b := by simp
      rw [r1, r2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    refine ⟨Encodable.encode ((a,b,ρ) : RationalBall), ?_, ?_⟩ <;> rw [e]
    · exact Metric.closedBall_subset_closedBall' (by linarith)
    · exact Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)
  obtain ⟨i, i1, i2⟩ := near z
  obtain ⟨j, j1, j2⟩ := near w
  have hij : Disjoint (protectedBall i) (protectedBall j) :=
    (Metric.closedBall_disjoint_closedBall (by linarith)).mono i2 j2
  have hne : i ≠ j := by
    rintro rfl
    have : z ∈ protectedBall i := i1 (Metric.mem_closedBall_self (by linarith))
    exact (disjoint_left.1 hij this) this
  refine ⟨i, j, dist z w / 16, by linarith, hne, ?_, i1, j1⟩
  intro b hb c hc hbc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  exacts [(hbc rfl).elim, hij, hij.symm, (hbc rfl).elim]

variable {Ω : Type} [MeasurableSpace Ω]

/-- Inputs which share a disk around K have the same law of the profiles in K, off one null set. -/
theorem kernels_same (h2 : P1432.Gap2) (hb : SurfaceBlockExtractionExists) (hr : L7_20_readout_actual)
    (hk : L7_20_kernels_actual) (hc : ChartsFromInput) {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    [IsFiniteMeasure x.primary.law] {T : CostUnits} (hT : T.Positive) (hl : HasSurfaceLimits x T) {K : Set ℂ}
    (hK : IsCompact K) (U : Window) : ∃ S : Set SurfaceInput, (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) ∧
      ∀ v ∈ S, ∀ w ∈ S, P1432.SharedChild K U v w →
        P599.profileKernel x .marks T K v = P599.profileKernel x .marks T K w := by
  obtain ⟨Φ, hΦ⟩ := hr
  obtain ⟨r, Ω', _, y, L, -, -, e, hy⟩ := hb .free Ω x T (stageReaders Φ T) hx hT hl (fun j c b => hΦ.1 _ c b)
  have hy' : IsSurfaceBlocks .free y (T.restrict r) (stageReaders Φ (T.restrict r)) L := hy
  have := (P589.surface_core _ y hy'.1).1
  have ax := P701.inputProfiles_aem hx hl
  have ay := P701.inputProfiles_aem hy'.1 hy'.2.2.1
  have e' : y.primary.law.map (P701.inputProfiles y (T.restrict r)) = x.primary.law.map (P701.inputProfiles x T) := e
  have m : Measurable fun p : SurfaceInput × (ReadChart → SurfaceProfiles) => (p.1,restrictProfiles K (p.2 .marks)) :=
    measurable_fst.prodMk ((P599.restrictProfiles_measurable K).comp ((measurable_pi_apply _).comp measurable_snd))
  have e1 : y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x) := by
    have := congrArg (Measure.map Prod.fst) e'
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ay,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ax] at this
  have e2 : P599.profileKernel y .marks (T.restrict r) K = P599.profileKernel x .marks T K := by
    have := congrArg (Measure.map fun p : SurfaceInput × (ReadChart → SurfaceProfiles) =>
      (p.1,restrictProfiles K (p.2 .marks))) e'
    rw [AEMeasurable.map_map_of_aemeasurable m.aemeasurable ay,
      AEMeasurable.map_map_of_aemeasurable m.aemeasurable ax] at this
    exact P701.condDistrib_eq this
  obtain ⟨G, f, hread⟩ := P598.reading_exists hc hy' (by decide : ReadChart.marks ≠ .finite) hK (U : Set ℂ)
  obtain ⟨S, hS, hcommon⟩ := h2 Ω' y _ _ L hy' K U hK G f hread
  obtain ⟨R, -, hR⟩ := P1432.reading_kernel hk hΦ hy' hK hread
  rw [e1] at hS hR
  rw [e2] at hR
  refine ⟨_, hS.and hR, fun v hv w hw h => ?_⟩
  exact P1432.equal_of_overlap hv.2 hw.2 (hcommon v hv.1 w hw.1 h)

/-- The reading of the germ at z in the direction a, chart `marks`, is the number c. -/
def IsValue (x : RawSurfaceData Ω) (Φ : GermSample PalmSample → ℝ) (a z : ℂ) (c : ℝ) : Prop :=
  ∀ᵐ ω ∂x.primary.law, Φ (regauge (recentering a z) (chartSample .marks x ω)) = c

/-- **At almost every point the reading is a fixed number.** -/
theorem fixed_value (h0 : GermZeroOne) (h2 : P1432.Gap2) (hb : SurfaceBlockExtractionExists) (hr : L7_20_readout_actual)
    (hk : L7_20_kernels_actual) (hp : L7_20_product_actual) (hc : ChartsFromInput) {x : RawSurfaceData Ω}
    (hx : IsSurface .free x) {T : CostUnits} (hT : T.Positive) (hl : HasSurfaceLimits x T)
    {Φ : GermSample PalmSample → ℝ} (hΦ : Measurable Φ) (hB : ∃ B : ℝ, ∀ s, |Φ s| ≤ B)
    (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) {a : ℂ} (ha : a ≠ 0) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∃ c, IsValue x Φ a z c := by
  have := (P589.surface_core _ x hx).1
  have hV := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hS := chartSample_measurable x hx
  have hprof : Measurable (surfaceProfiles .marks x T) := (hl .marks).2.1
  have := rawGermSample_standardBorel
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure x.primary.law
  have : Nonempty (GermSample PalmSample) := ⟨chartSample .marks x ω₀⟩
  have hR : Measurable fun p : ℂ × GermSample PalmSample => Φ (regauge (recentering a p.1) p.2) :=
    hΦ.comp ((P555.GaugeMeasurable_of PalmSample).comp
      (measurable_snd.prodMk (measurable_const.prodMk (measurable_const.mul measurable_fst).neg)))
  let M : ℂ × SurfaceInput → ℝ := meanOf x.primary.law (chartSample .marks x) (surfaceInput x)
    fun p => Φ (regauge (recentering a p.1) p.2)
  have hM : Measurable M := meanOf_measurable _ _ _ hR
  have hdet := determined x.primary.law hS hV hR (hB.imp fun B h p => h _)
    (Z := fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles .marks x T ω))
    (Measurable.of_eval fun i => (P599.restrictProfiles_measurable _).comp hprof)
    (hp .free Ω x T hx hT hl .marks (by decide)) fun z w hzw => by
      obtain ⟨i, j, δ, hδ, hij, hs, h1, h2⟩ := two_balls hzw
      obtain ⟨g, hg, e1⟩ := local_read (rawGermLaw x) T hloc ha z hδ h1
      obtain ⟨g', hg', e2⟩ := local_read (rawGermLaw x) T hloc ha w hδ h2
      exact ⟨i, j, hij, hs, g, g', hg, hg', fun ω => e1 .marks Ω x ω, fun ω => e2 .marks Ω x ω⟩
  filter_upwards [hdet, h0 Ω x hx] with z hz h01
  have hMz : Measurable fun v => M (z,v) := hM.comp measurable_prodMk_left
  -- two inputs which share a disk around z have the same mean
  have small (m : ℕ) : ∃ S : Set SurfaceInput, (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) ∧
      ∀ v ∈ S, ∀ w ∈ S, P1432.SharedChild (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v w → M (z,v) = M (z,w) := by
    have hK := isCompact_closedBall z (1 / ((m:ℝ) + 1))
    obtain ⟨S, hS, h⟩ := kernels_same h2 hb hr hk hc hx hT hl hK ⊤
    obtain ⟨g, hg, e1⟩ := local_read (rawGermLaw x) T hloc ha z (δ := 1 / ((m:ℝ) + 1)) (by positivity) subset_rfl
    have hval := kernel_value x.primary.law hV
      ((P599.restrictProfiles_measurable (Metric.closedBall z (1 / ((m:ℝ) + 1)))).comp hprof).aemeasurable hg hMz
      (hz.mono fun ω hω => (e1 .marks Ω x ω).symm.trans hω)
    refine ⟨_, hS.and hval, fun v hv w hw hs => ?_⟩
    have ek := h v hv.1 w hw.1 hs
    have h3 : ∀ᵐ p ∂P599.profileKernel x .marks T (Metric.closedBall z (1 / ((m:ℝ) + 1))) v, g p = M (z,v) := hv.2
    have h4 : ∀ᵐ p ∂P599.profileKernel x .marks T (Metric.closedBall z (1 / ((m:ℝ) + 1))) w, g p = M (z,w) := hw.2
    rw [ek] at h3
    obtain ⟨p, p1, p2⟩ := (h3.and h4).exists
    exact p1.symm.trans p2
  choose S hS h using small
  have : IsProbabilityMeasure (x.primary.law.map (surfaceInput x)) :=
    (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have hprob : IsProbabilityMeasure ((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)) :=
    (Measure.isProbabilityMeasure_map_iff hMz.aemeasurable).2 inferInstance
  have : IsZeroOneMeasure ((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)) := ⟨fun s hs => by
    rw [Measure.map_apply hMz hs]
    have := h01 ((fun v => M (z,v)) ⁻¹' s) (⋂ m, S m) (hMz hs) ((ae_all_iff.2 hS).mono fun v hv => mem_iInter.2 hv)
      fun v hv w hw ρ hρ hsh => by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
        have hsh' : P1432.SharedChild (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v w := by
          obtain ⟨c, d, hc, hd, hs⟩ := hsh
          have mono {v : SurfaceInput} {c : S12.Address} (h : P1432.DiskAround (Metric.closedBall z ρ) ⊤ v c) :
              P1432.DiskAround (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v c := by
            obtain ⟨h1, h2, p, h3, h4, h5, h6, h7, δ, h8, h9⟩ := h
            exact ⟨h1, h2, p, h3, h4, h5, h6, h7, δ, h8, fun u hu => h9 u (Metric.closedBall_subset_closedBall hm.le hu)⟩
          exact ⟨c, d, mono hc, mono hd, hs⟩
        have := h m v (mem_iInter.1 hv m) w (mem_iInter.1 hw m) hsh'
        simp only [mem_preimage, this]
    exact this.imp id fun h => (prob_compl_eq_zero_iff (hMz hs)).1 h⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (x.primary.law.map (surfaceInput x)).map fun v => M (z,v))
  refine ⟨c, ?_⟩
  have h1 : ∀ᵐ y ∂((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)), y = c := by
    rw [hc]
    exact (ae_dirac_iff (p := fun y : ℝ => y = c) (measurableSet_singleton c)).2 rfl
  have h3 := ae_of_ae_map hV (ae_of_ae_map hMz.aemeasurable h1)
  filter_upwards [hz, h3] with ω u v
  exact u.trans v

end CriticalFK.P556
