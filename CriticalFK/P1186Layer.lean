import CriticalFK.P1186Record
import CriticalFK.P203GenerationCells

/-! P1186, part 2: a whole finite generation of the tree is a local set of the
half-plane with a mean which is bounded through the set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open InteractingSLE (hittingSigma)
open scoped ENNReal Classical
namespace CriticalFK.P1186
open S10 P25

def genK (c : ℝ) (n : ℕ) : ℝ := |c| + P203.generationBound c n

theorem genK_pos (c : ℝ) (n : ℕ) : 0 < genK c n := by
  have hg := P201.gap_pos
  unfold genK P203.generationBound
  positivity

/-- Labels in the interval give the uncut mean. -/
theorem lm_of_bound {U : Window} {c K : ℝ} {A : Layer}
    (hl : ∀ n, CellIndex U A n → |A.label n - c| ≤ K) {z : ℂ} (hz : z ∈ points U \ A.trace) :
    lm U K c A z = layerMean U A z - c := by
  obtain ⟨n, hn⟩ := P202.exists_cell hz
  exact lm_eq (by rw [P202.layerMean_of_mem hn]; exact hl n (P202.index_of_mem hn))

variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem harmonic_val {c K : ℝ} {A : Layer} (hl : ∀ n, CellIndex U A n → |A.label n - c| ≤ K) :
    InnerProductSpace.HarmonicOnNhd (valH φ U K c A) (H \ setH φ A.trace) := by
  intro y hy
  have hy' : y ∈ H ∩ φ ⁻¹' (points U \ A.trace) := setH_compl hφ A.trace ▸ hy
  obtain ⟨n, hn⟩ := P202.exists_cell hy'.2
  have hopen : IsOpen (H ∩ φ ⁻¹' points (cell U A n)) :=
    hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (cell U A n).isOpen
  have hev : valH φ U K c A =ᶠ[𝓝 y] fun _ => A.label n - c := by
    filter_upwards [hopen.mem_nhds ⟨hy'.1, hn⟩] with w hw
    have hw2 : φ w ∈ points (cell U A n) := hw.2
    have : φ w ∈ points U \ A.trace := by
      rw [← P202.points_offL]; exact P202.cell_le U A n hw2
    rw [valH, lm_of_bound hl this, P202.layerMean_of_mem hw2]
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).2 (InnerProductSpace.harmonicAt_const _)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit hφ [IsProbabilityMeasure P] in
theorem ae_generation (hF : S43.U6_1a) (hU : S43.BoundedDisk U) {c : ℝ} {h : Ω → Fld U}
    (hm : Measurable h) (hp : P.map h = gffLaw U fun _ => c) (n : ℕ) :
    ∀ᵐ ω ∂P, P201.Reg U (P203.generationLayer U c n (h ω)) ∧
      ∀ i, CellIndex U (P203.generationLayer U c n (h ω)) i →
        |(P203.generationLayer U c n (h ω)).label i - c| ≤ genK c n := by
  have hr := P203.generationLayer_reveals hF hU c n
  have h1 := hr.reg.and hr.lab
  rw [← hp] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with ω hω
  refine ⟨hω.1, fun i hi => ?_⟩
  have h2 := abs_le.2 (hω.2 i ((P201.cellIndex_iff U _ i).1 hi))
  exact (abs_sub _ _).trans (by unfold genK; linarith)

theorem lset_generation (hF : S43.U6_1a) (hU : S43.BoundedDisk U) {c : ℝ} {h : Ω → Fld U}
    (hm : Measurable h) (hp : P.map h = gffLaw U fun _ => c) (n : ℕ) :
    LSet (MeasurableSpace.comap (fun ω => P203.generationLayer U c n (h ω)) inferInstance) P
      (fun ω => fieldH hφ c (h ω))
      (fun ω => setH φ (P203.generationLayer U c n (h ω)).trace)
      (fun ω => meanH hφ (genK c n) c (P203.generationLayer U c n (h ω)))
      fun ω => valH φ U (genK c n) c (P203.generationLayer U c n (h ω)) := by
  have hr := P203.generationLayer_reveals hF hU c n
  have hK := (genK_pos c n).le
  have hL : Measurable fun ω => P203.generationLayer U c n (h ω) := hr.meas.comp hm
  have hae := ae_generation hF hU hm hp n
  have hgm := (measurable_meanH hφ (c := c) hK).comp
    (comap_measurable fun ω => P203.generationLayer U c n (h ω))
  have hAm := (measurable_setH hφ).comp
    (comap_measurable fun ω => P203.generationLayer U c n (h ω))
  refine ⟨hL.comap_le, hAm, fun ω => setH_open hφ (Layer.closed _).isClosed, hgm, ?_,
    hae.mono fun ω hω => harmonic_val hφ hω.2, ae_of_all _ fun ω ψ _ => meanH_apply hφ hK _ ψ,
    hae.mono fun ω hω => setH_cells hφ hU.2 (Layer.closed _).isClosed hω.1.2.2.2⟩
  refine condLaw_of_characters hφ hL.comap_le hm hgm (fun ω => (Layer.closed _).isClosed) hAm ?_
  rintro _ ⟨C, hC, rfl⟩ ψ
  set θ := confPushTest hφ ψ with hθ
  have hi := hr.ident C hC θ
  rw [← hp, setIntegral_map (f := fun k : Fld U => cis (k θ)) (hr.meas hC)
      (Lib.N27_1Fin.cis_cont.measurable.comp (P201.meas_ev θ)).aestronglyMeasurable
      hm.aemeasurable,
    setIntegral_map (f := fun k : Fld U => charGaussian
        (∫ z, layerMean U (P203.generationLayer U c n k) z * θ z)
        (P201.gv (P201.off U (P203.generationLayer U c n k) : Set ℂ) θ)) (hr.meas hC)
      ((P201.meas_charL hU.2 θ).comp hr.meas).aestronglyMeasurable hm.aemeasurable] at hi
  refine hi.trans (setIntegral_congr_ae (hL hC) (hae.mono fun ω hω _ => ?_))
  congr 1
  set A := P203.generationLayer U c n (h ω)
  have i1 : Integrable fun z => c * θ z :=
    (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).const_mul c
  have i2 : Integrable fun z => lm U (genK c n) c A z * θ z := by
    refine (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).bdd_mul
      (c := genK c n) ((measurable_lm U _ c).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact abs_lm hK _ z
  change _ = (∫ z, c * θ z) + meanH hφ (genK c n) c A ψ
  rw [meanH_eq hφ hK, ← integral_add i1 i2]
  refine integral_congr_ae ?_
  have h6 : ∀ᵐ z : ℂ, z ∉ A.trace ∩ points U := measure_eq_zero_iff_ae_notMem.1 hω.1.2.2.1
  filter_upwards [h6] with z hz
  by_cases hzU : z ∈ points U
  · rw [lm_of_bound hω.2 ⟨hzU, fun h => hz ⟨h, hzU⟩⟩]; ring
  · have : θ z = 0 := θ.zero_on_compl hzU
    simp [this]

/-- Almost every fixed point misses the generation. -/
theorem ae_notMem_generation (hF : S43.U6_1a) (hU : S43.BoundedDisk U) {c : ℝ} {h : Ω → Fld U}
    (hm : Measurable h) (hp : P.map h = gffLaw U fun _ => c) (n : ℕ) :
    ∀ᵐ z : ℂ, ∀ᵐ ω ∂P, z ∉ setH φ (P203.generationLayer U c n (h ω)).trace := by
  have hA := lset_generation hφ hF hU hm hp n
  exact P25.ae_notMem (hA.meas.mono hA.le le_rfl) hA.rel
    ((ae_generation hF hU hm hp n).mono fun ω hω => setH_null hφ hω.1.2.2.1)

end CriticalFK.P1186
