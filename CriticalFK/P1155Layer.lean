import CriticalFK.P1155Free
import CriticalFK.P203GenerationCells

/-! P1155: events of the layer records do not see the field in an open set which
the layers miss. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N37_4Fin (lapT lapT_eq zsT lapT_apply)
open InnerProductSpace
open scoped ENNReal NNReal
namespace CriticalFK.P1155
open S10 P201 P203

variable {U : Window}

/-- The centred field on tests. -/
def cen (c : ℝ) (φ : Test U) (h : Fld U) : ℝ := h φ - c * ∫ z, φ z

theorem test_integrable (φ : Test U) : Integrable fun z => φ z :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem cen_free (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Free (gffLaw U fun _ => c) U (cen c) where
  meas φ := (LQGMetric.measurable_distOn_apply φ).sub_const _
  add φ ψ h := by
    show h (φ + ψ) - c * ∫ z, (φ z + ψ z) = _
    rw [map_add, integral_add (test_integrable φ) (test_integrable ψ)]; unfold cen; ring
  smul t φ h := by
    show h (t • φ) - c * ∫ z, t * φ z = _
    rw [map_smul, integral_const_mul, smul_eq_mul]; unfold cen; ring
  char φ := by
    have hG := Lib.N25_2.gff_gffLaw (adm hU) (m := fun _ => c) (locallyIntegrableOn_const _)
    have h1 : ∫ k, cis (k φ) ∂gffLaw U (fun _ => c) =
      charGaussian (∫ z, c * φ z) (gv (points U) φ) := Lib.N26_1Fin.gff_char (adm hU) hG φ
    have h2 : ∀ k : Fld U, cis (cen c φ k) = cis (-(c * ∫ z, φ z)) * cis (k φ) := fun k => by
      rw [← cis_add]; unfold cen; ring_nf
    simp only [h2]
    rw [integral_const_mul, h1, integral_const_mul]
    unfold cis charGaussian
    rw [← Complex.exp_add]; push_cast; ring_nf

/-- A locally constant function has zero integral against a Laplacian. -/
theorem lap_const {m : ℂ → ℝ} {W : Set ℂ} (u : Test U) (hu : tsupport u ⊆ W)
    (hm : ∀ z ∈ W, ∀ᶠ w in 𝓝 z, m w = m z) : ∫ z, m z * lapT U u z = 0 := by
  simp only [lapT_apply]
  have h1 : ∀ z, m z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian (⇑u) z) =
      -(2 * Real.pi)⁻¹ * (m z * Laplacian.laplacian (⇑u) z) := fun z => by ring
  have h2 : HarmonicOnNhd m (interior {z | ∀ᶠ w in 𝓝 z, m w = m z}) := by
    intro z hz
    have h3' : z ∈ {z | ∀ᶠ w in 𝓝 z, m w = m z} := interior_subset hz
    have h3 : m =ᶠ[𝓝 z] fun _ => m z := h3'
    refine (harmonicAt_congr_nhds h3).2 ?_
    exact (harmonicOnNhd_const (s := univ) (m z)) z trivial
  have h4 : tsupport u ⊆ interior {z | ∀ᶠ w in 𝓝 z, m w = m z} := fun z hz => by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hm z (hu hz)).eventually_nhds] with w hw
    filter_upwards [hw] with y hy
    rw [hy, hw.self_of_nhds]
  simp only [h1]
  rw [integral_const_mul, LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic isOpen_interior h2
    (u.contDiff.of_le (by simp)) u.hasCompactSupport h4, mul_zero]

/-- **Events of a record with a locally constant mean are blind.** -/
theorem blind_ident (hU : Bornology.IsBounded (points U)) {c : ℝ} {R : Type} [MeasurableSpace R]
    {r : Fld U → R} {B : ℝ} {m : R → ℂ → ℝ} {W : R → Window} (hp : Presc U B m W)
    (hI : Ident (gffLaw U fun _ => c) (fun h => h) r m W)
    (hm : ∀ x, ∀ z ∈ W x, ∀ᶠ w in 𝓝 z, m x w = m x z) (hr : Measurable r)
    {F : Window} (C : Set R) (hC : MeasurableSet C) (hF : ∀ x ∈ C, F ≤ W x) :
    Blind (gffLaw U fun _ => c) (cen c) (F : Set ℂ) (r ⁻¹' C) := by
  intro u a hu ha
  have h0 : ∫ z, lapT U u z = 0 := by
    have := lap_const (m := fun _ => 1) (W := univ) u (subset_univ _) fun z _ => Eventually.of_forall fun _ => rfl
    simpa using this
  have hcen : ∀ (φ : Test U) (h : Fld U), cis (cen c φ h) = cis (-(c * ∫ z, φ z)) * cis (h φ) := fun φ h => by
    rw [← cis_add]; unfold cen; ring_nf
  have h1 : ∫ z, (a + lapT U u) z = ∫ z, a z := by
    show ∫ z, (a z + lapT U u z) = _
    rw [integral_add (test_integrable a) (test_integrable _), h0, add_zero]
  simp only [hcen]
  rw [integral_const_mul, integral_const_mul, h1, hI C hC, hI C hC, mul_left_comm, ← integral_const_mul (charGaussian _ _)]
  congr 1
  refine setIntegral_congr_fun (hr hC) fun h hh => ?_
  have hFW := hF _ hh
  have h2 := gv_lap hU (hp.le (r h)) a u (hu.trans hFW)
  have h3 : ∫ z, u z * a z = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
    show u z * a z = 0
    by_cases hz : z ∈ tsupport u
    · rw [image_eq_zero_of_notMem_tsupport fun h => ha h (hu hz), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have h4 : ∫ z, m (r h) z * (a + lapT U u) z = ∫ z, m (r h) z * a z := by
    show ∫ z, m (r h) z * (a z + lapT U u z) = _
    have i : ∀ φ : Test U, Integrable fun z => m (r h) z * φ z := fun φ =>
      (test_integrable φ).bdd_mul (c := B) (hp.mz _).aestronglyMeasurable (ae_of_all _ fun z => hp.bd _ z)
    simp only [mul_add]
    rw [integral_add (i a) (i _), lap_const u (hu.trans hFW) (hm (r h)), add_zero]
  show charGaussian (∫ z, m (r h) z * (a + lapT U u) z) (gv (W (r h) : Set ℂ) (a + lapT U u)) = _
  rw [h4, h2, h3]
  unfold charGaussian ener
  rw [← Complex.exp_add]; push_cast; ring_nf

theorem lm_const (V : Window) (A : Layer) {z : ℂ} (hz : z ∈ off V A) :
    ∀ᶠ w in 𝓝 z, layerMean V A w = layerMean V A z := by
  filter_upwards [(cel (off V A) (ix (off V A) z)).isOpen.mem_nhds (mem_cel_ix hz)] with w hw
  obtain ⟨h1, h2, -⟩ := mem_cel.1 hw
  rw [layerMean_eq, layerMean_eq, ite_eq_left h1, ite_eq_left hz, h2]

theorem sm_const {B : ℝ} (x : Rec) {z : ℂ} (hz : z ∈ SW U univ (fun _ => True) x) :
    ∀ᶠ w in 𝓝 z, SM U univ B (fun _ => True) x w = SM U univ B (fun _ => True) x z := by
  obtain ⟨h1, h2⟩ := hz
  have hA : ∀ n, Act univ (fun _ => True) x.1 n := fun n => ⟨trivial, mem_univ _⟩
  have h3 : z ∈ off (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z)) :=
    ⟨mem_cel_ix h1, h2 (hA _)⟩
  filter_upwards [(cel (off U x.1) (ix (off U x.1) z)).isOpen.mem_nhds (mem_cel_ix h1),
    lm_const _ _ h3] with w hw hw'
  obtain ⟨h4, h5, -⟩ := mem_cel.1 hw
  unfold SM
  rw [ite_eq_left h4, ite_eq_left h1, ite_eq_left (hA _), ite_eq_left (hA _), h5, hw']

theorem mean_const {B : ℝ} (A : Layer) {z : ℂ} (hz : z ∈ off U A) :
    ∀ᶠ w in 𝓝 z, clip B (layerMean U A w) = clip B (layerMean U A z) := by
  filter_upwards [lm_const U A hz] with w hw using by rw [hw]

/-- The root layer. -/
theorem blind_root (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (c : ℝ) {F : Window}
    (C : Set Layer) (hC : MeasurableSet C) (h : ∀ A ∈ C, F ≤ off U A) :
    Blind (gffLaw U fun _ => c) (cen c) (F : Set ℂ) (generationLayer U c 0 ⁻¹' C) := by
  have hr := generationLayer_reveals hF hU c 0
  exact blind_ident hU.2 (presc_layer hU.2 (generationBound_nonneg c 0))
    (hr.idt (generationBound_nonneg c 0) fun s hs => abs_le.2 hs)
    (fun A z hz => mean_const A hz) hr.meas C hC h

/-- One generation and the layers in all its cells. -/
def full (U : Window) (c : ℝ) (n : ℕ) : Fld U → Rec :=
  recA U univ (HH (2 * heightGap) (2 * heightGap)) (generationLayer U c n)

theorem full_filler (hF : S43.U6_1a) : Filler U (HH (2 * heightGap) (2 * heightGap)) (2 * heightGap)
    (2 * heightGap) := by
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  exact P201.filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith)

theorem meas_full (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) :
    Measurable (full U c n) :=
  meas_recA MeasurableSet.univ (full_filler hF) (generationLayer_reveals hF hU c n).meas

theorem blind_full (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) {F : Window}
    (C : Set Rec) (hC : MeasurableSet C) (h : ∀ x ∈ C, F ≤ SW U univ (fun _ => True) x) :
    Blind (gffLaw U fun _ => c) (cen c) (F : Set ℂ) (full U c n ⁻¹' C) := by
  have := P201.gff_prob hU.2 c
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hr := generationLayer_reveals hF hU c n
  have hB := generationBound_nonneg c (n + 1)
  have hI := ident_lim hU.2 MeasurableSet.univ hB measurable_id (meas_full hF hU c n)
    (ident_stage hU.2 hB (fun s hs => (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith))
      measurableSet_Icc MeasurableSet.univ (full_filler hF) hr fun s hs _ => by
        rw [generationBound_succ]
        obtain ⟨hl, hr⟩ := hs
        constructor <;> rw [abs_le] <;> constructor <;> linarith)
  exact blind_ident hU.2 (presc_stage hU.2 MeasurableSet.univ hB) hI (fun x z hz => sm_const x hz)
    (meas_full hF hU c n) C hC h

end CriticalFK.P1155
