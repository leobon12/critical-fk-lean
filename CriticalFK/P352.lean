import CriticalFK.S02StatementsFinal
import CriticalFK.S16StatementsConformal
import CriticalFK.P30Ten2
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Prod

/-! P352: `S16.U8_5c` (p. 149, proved by P30 as `P30.tensor_recovery`) and `S16.U8_5e` (p. 150).
Uniform convergence of the coordinates transfers areas, loops with all their marks, and the mesh;
weights are removed by convergence in mean; a Möbius change which depends on the surface keeps the
independent CLE4, because the law of the loops is Möbius invariant (`S02.CLE4SphereLaw`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P352

/-- U8.5c. -/
theorem U8_5c_of : S16.U8_5c := P30.tensor_recovery

section Deterministic
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {m : ST2.Sphere ≃ₜ ST2.Sphere}

/-- One modulus for the late maps and the limit together. -/
theorem modulus (h : TendstoUniformly (fun n => f n) m atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y : ST2.Sphere, dist x y < δ →
      dist (f n x) (m y) < ε ∧ dist (f n x) (f n y) < ε ∧ dist (m x) (m y) < ε := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous m.continuous) (ε / 3) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 3) (by positivity)] with n hn x y hxy
  have h1 := hn x
  have h2 := hn y
  have h3 := hm hxy
  rw [dist_comm] at h1
  refine ⟨?_, ?_, by linarith⟩
  · linarith [dist_triangle (f n x) (m x) (m y)]
  · linarith [dist_triangle4 (f n x) (m x) (m y) (f n y)]

/-- Two maps which are close on close points move close loops to close loops. -/
theorem dLoop_map_le {F G : ST2.Sphere ≃ₜ ST2.Sphere} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x y : ST2.Sphere, dist x y < δ → dist (F x) (G y) < ε) {a b : ST3.Loop}
    (hab : ST3.dLoop a b < δ) : ST3.dLoop (a.map F) (b.map G) ≤ ε := by
  obtain ⟨e, he⟩ := P12.frechet_exists_lt (f := Quot.out a) (g := Quot.out b) hab
  unfold ST3.Loop.map
  rw [ST3.dLoop_loopOf]
  refine (P12.frechet_le _ _ e).trans ((ContinuousMap.dist_le hε).mpr fun x => ?_)
  exact (h _ _ ((ContinuousMap.dist_apply_le_dist x).trans_lt he)).le

/-- Small loops stay small. -/
theorem diameter_map_le {F : ST2.Sphere ≃ₜ ST2.Sphere} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x y : ST2.Sphere, dist x y < δ → dist (F x) (F y) < ε) {a : ST3.Loop}
    (ha : a.diameter < δ) : (a.map F).diameter ≤ ε := by
  unfold ST3.Loop.map ST3.Loop.diameter
  rw [ST3.trace_loopOf]
  refine Metric.diam_le_of_forall_dist_le hε ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine (h _ _ (lt_of_le_of_lt ?_ ha)).le
  exact Metric.dist_le_diam_of_mem
    (isCompact_range (Quot.out a : ST3.ParametrizedLoop).continuous).isBounded
    (mem_range_self x) (mem_range_self y)

theorem marked_transfer (h : TendstoUniformly (fun n => f n) m atTop) :
    S16.MarkedCoordinateTransfer f m := by
  intro Γ Λ ε M _ hlim hM Label a b hab δ hδ
  obtain ⟨η, hη, hmod⟩ := modulus h hδ
  filter_upwards [hmod, hlim.eventually (gt_mem_nhds hη)] with n hn hεn
  refine ⟨fun i => ⟨?_, hab n i⟩, fun i hi => ?_, fun i hi => ?_⟩
  · exact dLoop_map_le hδ.le (fun x y hxy => (hn x y hxy).1) (((hM n).1 i).trans_lt hεn)
  · exact diameter_map_le hδ.le (fun x y hxy => (hn x y hxy).2.1) (((hM n).2.1 i hi).trans_lt hεn)
  · exact diameter_map_le hδ.le (fun x y hxy => (hn x y hxy).2.2) (((hM n).2.2 i hi).trans_lt hεn)

/-- The matching of the images, through the bijections of the occurrences. -/
def imageMatching {Γ Λ Γ' Λ' : ST3.LoopCollection} (M : ST3.PartialMatching Γ Λ)
    (e : ST3.Occurrence Γ ≃ ST3.Occurrence Γ') (e' : ST3.Occurrence Λ ≃ ST3.Occurrence Λ') :
    ST3.PartialMatching Γ' Λ' where
  source := e.symm ⁻¹' M.source
  target := e'.symm ⁻¹' M.target
  equiv := (e.symm.subtypeEquiv (fun _ => Iff.rfl)).trans
    (M.equiv.trans (e'.symm.subtypeEquiv (fun _ => Iff.rfl)).symm)

theorem collection_transfer (h : TendstoUniformly (fun n => f n) m atTop)
    {Γ : ℕ → ST3.LoopCollection} {Λ : ST3.LoopCollection} (hΓ : Tendsto Γ atTop (𝓝 Λ)) :
    Tendsto (fun n => ST3.mapCollection (f n) (Γ n)) atTop (𝓝 (ST3.mapCollection m Λ)) := by
  obtain ⟨ε, hε, hlim, hM⟩ := (ST3.matching_converges_iff_tolerances Γ Λ).mp
    ((ST3.collection_tendsto_iff Γ Λ).mp hΓ)
  choose M hM using hM
  rw [ST3.collection_tendsto_iff]
  intro δ hδ
  filter_upwards [marked_transfer h Γ Λ ε M hε hlim hM Unit (fun _ _ => ()) (fun _ => ())
    (fun _ _ => rfl) δ hδ] with n hn
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (f n) (Γ n)
  obtain ⟨e', he'⟩ := ST3.mapCollection_spec m Λ
  refine ⟨imageMatching (M n) e e', fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := (hn.1 ⟨e.symm i.val, i.property⟩).1
    rw [← he, ← he', e.apply_symm_apply] at h1
    exact h1
  · have h1 := hn.2.1 (e.symm i) hi
    rwa [← he, e.apply_symm_apply] at h1
  · have h1 := hn.2.2 (e'.symm i) hi
    rwa [← he', e'.apply_symm_apply] at h1

theorem area_transfer (h : TendstoUniformly (fun n => f n) m atTop)
    {μ : ℕ → Measure ST2.Sphere} {ν : Measure ST2.Sphere} (hμ : S09.FiniteWeakly μ ν) :
    S09.FiniteWeakly (fun n => (μ n).map (f n)) (ν.map m) := by
  obtain ⟨h1, h2, h3⟩ := hμ
  refine ⟨fun n => inferInstance, inferInstance, fun φ hφ hb => ?_⟩
  have hmass : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) := by
    simpa using h3 (fun _ => 1) continuous_const (Set.finite_range_const.isBounded)
  have hlim := h3 (fun x => φ (m x)) (hφ.comp m.continuous)
    (hb.subset (range_comp_subset_range m φ))
  have hu : TendstoUniformly (fun n x => φ (f n x)) (fun x => φ (m x)) atTop :=
    (CompactSpace.uniformContinuous_of_continuous hφ).comp_tendstoUniformly h
  have hint (n : ℕ) (g : ST2.Sphere → ℝ) (hg : Continuous g) : Integrable g (μ n) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hdiff : Tendsto (fun n => ∫ x, φ (f n x) ∂μ n - ∫ x, φ (m x) ∂μ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have hK : 0 < ν.real univ + 1 := by positivity
    have hev := (Metric.tendstoUniformly_iff.mp hu (ε / (2 * (ν.real univ + 1))) (by positivity)).and
      (hmass.eventually (gt_mem_nhds (lt_add_one (ν.real univ))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn.le
    rw [dist_zero_right, ← integral_sub (hint n (fun x => φ (f n x)) (hφ.comp (f n).continuous))
      (hint n (fun x => φ (m x)) (hφ.comp m.continuous))]
    have hle := norm_integral_le_of_norm_le_const (μ := μ n)
      (f := fun x => φ (f n x) - φ (m x)) (C := ε / (2 * (ν.real univ + 1)))
      (ae_of_all _ fun x => by
        have := (hn1 x).le
        rwa [dist_comm, dist_eq_norm] at this)
    refine hle.trans_lt ?_
    calc ε / (2 * (ν.real univ + 1)) * (μ n).real univ
        ≤ ε / (2 * (ν.real univ + 1)) * (ν.real univ + 1) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := hdiff.add hlim
  simp only [sub_add_cancel, zero_add] at this
  rw [integral_map m.continuous.measurable.aemeasurable hφ.aestronglyMeasurable]
  refine this.congr fun n => ?_
  rw [integral_map (f n).continuous.measurable.aemeasurable hφ.aestronglyMeasurable]

theorem coordinate_transfer (h : TendstoUniformly (fun n => f n) m atTop) :
    S16.CoordinateTransfer f m := by
  refine ⟨fun μ ν Γ Λ flags hμ hΓ hfl => ⟨area_transfer h hμ, collection_transfer h hΓ, ?_⟩,
    marked_transfer h⟩
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := modulus h hε
  filter_upwards [hmod, hfl δ hδ] with n hn hfn j x hx y hy
  exact (hn x y (hfn j x hx y hy)).2.1

end Deterministic

theorem weighted_transfer : S16.WeightedJointTransfer := by
  intro Ω X _ _ _ _ P _ Z Z₀ w w₀ hn hZ₀ hw₀ hi₀ hae hL
  have hfin (v : Ω → ℝ) (hv : Integrable v P) :
      IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (v ω)) :=
    isFiniteMeasure_withDensity_ofReal hv.2
  have hform (v : Ω → ℝ) (hv : Measurable v) (hp : ∀ᵐ ω ∂P, 0 ≤ v ω) (Y : Ω → X)
      (hY : Measurable Y) (φ : X → ℝ) (hφ : Continuous φ) :
      ∫ x, φ x ∂((P.withDensity fun ω => ENNReal.ofReal (v ω)).map Y) = ∫ ω, v ω * φ (Y ω) ∂P := by
    rw [integral_map hY.aemeasurable hφ.measurable.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine integral_congr_ae ?_
    filter_upwards [hp] with ω hω
    rw [ENNReal.toReal_ofReal hω, smul_eq_mul]
  refine ⟨fun n => ?_, ?_, fun φ hφ hb => ?_⟩
  · have := hfin _ (hn n).2.2.1
    infer_instance
  · have := hfin _ hi₀
    infer_instance
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hC' (x : X) : ‖φ x‖ ≤ C := hC _ (mem_range_self x)
  have hmeas (Y : Ω → X) (hY : Measurable Y) : AEStronglyMeasurable (fun ω => φ (Y ω)) P :=
    (hφ.measurable.comp hY).aestronglyMeasurable
  have hint (v : Ω → ℝ) (hv : Integrable v P) (Y : Ω → X) (hY : Measurable Y) :
      Integrable (fun ω => v ω * φ (Y ω)) P :=
    hv.mul_bdd (c := C) (hmeas Y hY) (ae_of_all _ fun ω => hC' _)
  rw [hform w₀ hw₀ (hae.mono fun ω h => h.1) Z₀ hZ₀ φ hφ]
  simp_rw [fun n => hform (w n) (hn n).2.1 (hn n).2.2.2 (Z n) (hn n).1 φ hφ]
  have h1 : Tendsto (fun n => ∫ ω, w₀ ω * φ (Z n ω) ∂P) atTop (𝓝 (∫ ω, w₀ ω * φ (Z₀ ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖w₀ ω‖ * C)
      (fun n => (hint w₀ hi₀ (Z n) (hn n).1).aestronglyMeasurable) (hi₀.norm.mul_const C)
      (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC' _) (norm_nonneg _)
    · filter_upwards [hae] with ω hω
      exact ((hφ.tendsto _).comp hω.2).const_mul _
  have h2 : Tendsto (fun n => ∫ ω, w n ω * φ (Z n ω) ∂P - ∫ ω, w₀ ω * φ (Z n ω) ∂P) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (∫ ω, |w n ω - w₀ ω| ∂P) * C) (fun n => ?_)
      (by simpa using hL.mul_const C)
    rw [← integral_sub (hint _ (hn n).2.2.1 _ (hn n).1) (hint _ hi₀ _ (hn n).1),
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((((hn n).2.2.1.sub hi₀).abs).mul_const C)
      (ae_of_all _ fun ω => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC' _) (abs_nonneg _)
  simpa using h2.add h1

theorem decoration_transfer (h : S02.CLE4SphereLaw) : S16.SurfaceDecorationTransfer := by
  intro X _ μ _ g hg hm
  exact ((MeasurePreserving.id μ).skew_product (g := fun x Γ => ST3.mapCollection (g x) Γ)
    (measurable_snd.comp hm) (ae_of_all _ fun x => h.2.2.1 (g x) (hg x))).map_eq

/-- U8.5e. The only input is the Möbius invariance of the sphere CLE4. -/
theorem U8_5e_of (h : S02.CLE4SphereLaw) : S16.U8_5e :=
  ⟨fun _ _ hf => coordinate_transfer hf, weighted_transfer, decoration_transfer h⟩

end CriticalFK.P352

