import CriticalFK.P801Defs
import CriticalFK.P201Cut
import IGBlueprint.Lib.N34_2_FiberTools
import IGBlueprint.Lib.N21_3Avg
import InteractingSLE.Spec.Supplement.FlowDilateCov

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped Classical ContDiff
namespace CriticalFK.P801
open S10

theorem StableWindow.bounded {D : Window} (h : StableWindow D) :
    Bornology.IsBounded (points D) := by
  obtain ⟨V, hV, hD, -⟩ := h 0 1 one_pos
  exact hV.subset (subset_closure.trans hD)

/-- A test of the plane inside a large window. -/
def innerTest (U : Window) (φ : Test (⊤ : Window)) (h : tsupport φ ⊆ points U) : Test U :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem exists_big (S : Set ℂ) (hS : Bornology.IsBounded S) (φ : Test (⊤ : Window)) :
    ∃ U : Window, Bornology.IsBounded (points U) ∧ S ⊆ points U ∧ tsupport φ ⊆ points U := by
  obtain ⟨R, hR⟩ := (hS.union φ.hasCompactSupport.isCompact.isBounded).subset_ball 0
  exact ⟨⟨ball 0 R, isOpen_ball⟩, isBounded_ball, subset_union_left.trans hR,
    subset_union_right.trans hR⟩

theorem greenCov_mono {W V : Window} (hWV : points W ⊆ points V)
    (hV : Bornology.IsBounded (points V)) (φ : Test (⊤ : Window)) :
    greenCov (points W) φ φ ≤ greenCov (points V) φ φ := by
  obtain ⟨U, hU, hVU, hφ⟩ := exists_big _ hV φ
  exact P201.gv_mono hU (W := W) (W' := V) hWV hVU (innerTest U φ hφ)

/-- The contradiction of the note needs two test windows with one closure and
different Green variances. There are none among the stable windows. -/
theorem StableWindow.greenCov_eq {D E : Window} (hD : StableWindow D) (hE : StableWindow E)
    (h : closure (points D) = closure (points E)) (φ : Test (⊤ : Window)) :
    greenCov (points D) φ φ = greenCov (points E) φ φ := by
  have key : ∀ {A B : Window}, StableWindow B → closure (points A) = closure (points B) →
      greenCov (points A) φ φ ≤ greenCov (points B) φ φ := by
    intro A B hB hAB
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨V, hV, hc, hg⟩ := hB φ ε hε
    exact (greenCov_mono (subset_closure.trans (hAB.trans_subset hc)) hV φ).trans hg
  exact le_antisymm (key hE h) (key hD h.symm)

/-- A dense smaller window, as the slit disk in the disk, with a strictly
smaller variance is not stable. -/
theorem not_stable_of_dense {D B : Window}
    (hc : points B ⊆ closure (points D)) {φ : Test (⊤ : Window)}
    (hlt : greenCov (points D) φ φ < greenCov (points B) φ φ) : ¬ StableWindow D := by
  intro h
  obtain ⟨V, hV, hDV, hg⟩ := h φ _ (half_pos (sub_pos.2 hlt))
  have := greenCov_mono (hc.trans hDV) hV φ
  linarith

/-! ### Round disks -/

/-- The test `t² φ(z₀ + t (z - z₀))`. -/
def dil (z₀ : ℂ) (t : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ := t ^ 2 * φ (z₀ + t • (z - z₀))

theorem greenCov_ball_dil (z₀ : ℂ) {t : ℝ} (ht : 0 < t) (r : ℝ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    greenCov (ball z₀ r) (dil z₀ t φ) (dil z₀ t φ) = greenCov (ball z₀ (t * r)) φ φ := by
  have hpre : ∀ s : ℝ, (fun z => z - z₀) ⁻¹' ball (0 : ℂ) s = ball z₀ s := fun s => by
    ext z; simp [dist_eq_norm]
  have h1 := Lib.N21_3.zeroGFFTestCov_translate (ball 0 (t * r)) z₀
    (a := fun z => φ (z + z₀)) (by fun_prop)
  have h2 := Lib.N21_3.zeroGFFTestCov_translate (ball 0 r) z₀
    (a := fun z => t ^ 2 * φ (InteractingSLE.FlowDilate.aff t 0 z + z₀))
    (by unfold InteractingSLE.FlowDilate.aff; fun_prop)
  have h3 := InteractingSLE.FlowDilate.zeroGFFTestCov_comp_aff (m := 0) ht (ball 0 r)
    (fun z => φ (z + z₀)) (fun z => φ (z + z₀))
  have him : InteractingSLE.FlowDilate.aff t 0 '' ball (0 : ℂ) r = ball 0 (t * r) := by
    have : InteractingSLE.FlowDilate.aff t 0 = fun z : ℂ => t • z := by
      funext z; simp [InteractingSLE.FlowDilate.aff]
    rw [this, image_smul, _root_.smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le]
  rw [hpre] at h1 h2
  rw [him] at h3
  simp only [sub_add_cancel] at h1
  have hd : dil z₀ t φ = fun z =>
      t ^ 2 * φ (InteractingSLE.FlowDilate.aff t 0 (z - z₀) + z₀) := by
    funext z; simp [dil, InteractingSLE.FlowDilate.aff, add_comm]
  show QuantumZipper.zeroGFFTestCov _ _ _ = QuantumZipper.zeroGFFTestCov _ _ _
  rw [hd, h2, h3, h1]

theorem greenCov_zero (S : Set ℂ) : greenCov S (0 : ℂ → ℝ) 0 = 0 := by
  have : QuantumZipper.testMeasNeg 0 = QuantumZipper.testMeasPos 0 := by
    simp [QuantumZipper.testMeasNeg, QuantumZipper.testMeasPos]
  rw [greenCov, QuantumZipper.zeroGFFTestCov, this]; ring

theorem dil_uniform (z₀ : ℂ) {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) {M : ℝ}
    (hM : ∀ n z, M < ‖z - z₀‖ → dil z₀ (t n) φ z = 0 ∧ φ z = 0) :
    TendstoUniformly (fun n z => dil z₀ (t n) φ z - φ z) 0 atTop := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hu := hc.uniformContinuous_of_continuous hφ
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (by positivity)
  have e1 : ∀ᶠ n in atTop, |t n ^ 2 - 1| * C < ε / 2 := by
    have : Tendsto (fun n => |t n ^ 2 - 1| * C) atTop (𝓝 0) := by
      simpa using (((ht.pow 2).sub_const 1).abs).mul_const C
    exact this.eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ n in atTop, |t n - 1| * |M| < δ := by
    have : Tendsto (fun n => |t n - 1| * |M|) atTop (𝓝 0) := by
      simpa using ((ht.sub_const 1).abs).mul_const |M|
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [e1, e2] with n h2 h3 z
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  by_cases hz : M < ‖z - z₀‖
  · rw [(hM n z hz).1, (hM n z hz).2]; simpa using hε
  have h4 : dist (z₀ + t n • (z - z₀)) z < δ := by
    have : z₀ + t n • (z - z₀) - z = (t n - 1) • (z - z₀) := by
      rw [sub_smul, one_smul]; ring
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((not_lt.1 hz).trans (le_abs_self M)) (abs_nonneg _)).trans_lt h3
  have h5 := hd h4
  rw [Real.dist_eq] at h5
  have h6 : |(t n ^ 2 - 1) * φ (z₀ + t n • (z - z₀))| ≤ |t n ^ 2 - 1| * C := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  calc _ = |(t n ^ 2 - 1) * φ (z₀ + t n • (z - z₀)) + (φ (z₀ + t n • (z - z₀)) - φ z)| := by
        unfold dil; congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

/-- Round disks are stable. -/
theorem stable_ball {D : Window} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hD : points D = ball z₀ r) :
    StableWindow D := by
  intro φ ε hε
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ tsupport φ ⊆ closedBall z₀ M := by
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall z₀
    exact ⟨max M 1, by positivity, hM.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  let U : Window := ⟨ball z₀ (M + r + 1), isOpen_ball⟩
  have hU : Bornology.IsBounded (points U) := isBounded_ball
  have hKU : closedBall z₀ M ⊆ points U := closedBall_subset_ball (by linarith)
  let t : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have ht1 : ∀ n, 1 < t n := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [t]; linarith
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hφ0 : ∀ z, M < ‖z - z₀‖ → φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hM h; rw [mem_closedBall, dist_eq_norm] at this; linarith
  have hd0 : ∀ n z, M < ‖z - z₀‖ → dil z₀ (t n) φ z = 0 := fun n z hz => by
    unfold dil
    rw [hφ0 _ (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ht1 n).le)]
      nlinarith [ht1 n, norm_nonneg (z - z₀)]), mul_zero]
  have hds : ∀ n, ContDiff ℝ ∞ (dil z₀ (t n) φ) := fun n => by
    have := φ.contDiff
    unfold dil
    exact contDiff_const.mul (this.comp (by fun_prop))
  have hsub : ∀ f : ℂ → ℝ, (∀ z, M < ‖z - z₀‖ → f z = 0) → tsupport f ⊆ closedBall z₀ M :=
    fun f hf => closure_minimal (fun z hz => by
      rw [mem_closedBall, dist_eq_norm]; by_contra h; exact hz (hf z (not_le.1 h))) isClosed_closedBall
  have hdiff : ∀ n z, M < ‖z - z₀‖ → dil z₀ (t n) φ z - φ z = 0 := fun n z hz => by
    rw [hd0 n z hz, hφ0 z hz, sub_zero]
  let δ : ℕ → Test U := fun n => ⟨fun z => dil z₀ (t n) φ z - φ z, (hds n).sub φ.contDiff,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ M)
      ((subset_tsupport _).trans (hsub _ (hdiff n))), (hsub _ (hdiff n)).trans hKU⟩
  let φU : Test U := innerTest U φ (hM.trans hKU)
  have hDU : D ≤ U := fun z hz => by
    have : z ∈ points D := hz
    rw [hD] at this
    exact ball_subset_ball (by linarith) this
  have hlim : Tendsto (fun n => greenCov U (fun z => dil z₀ (t n) φ z - φ z)
      (fun z => dil z₀ (t n) φ z - φ z)) atTop (𝓝 0) := by
    have := Lib.N34_2.tendsto_greenCov_self (D := U) hU (isCompact_closedBall z₀ M) hKU
      (fun n z => dil z₀ (t n) φ z - φ z) 0 (fun n => (δ n).contDiff) contDiff_const
      (fun n => hsub _ (hdiff n)) (by simp)
      (dil_uniform z₀ φ.continuous φ.hasCompactSupport ht
        fun n z hz => ⟨hd0 n z hz, hφ0 z hz⟩)
    rwa [greenCov_zero] at this
  have hlim' : Tendsto (fun n => P201.gv (D : Set ℂ) (δ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => P201.gv_nonneg hU hDU _) (fun n => P201.gv_mono hU hDU le_rfl _) hlim
  have hfin := P201.gv_tendsto hU hDU φU hlim'
  obtain ⟨n, hn⟩ := (hfin.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  refine ⟨⟨ball z₀ (t n * r), isOpen_ball⟩, isBounded_ball, ?_, ?_⟩
  · rw [hD]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by nlinarith [ht1 n]))
  · have he : ⇑(δ n + φU) = dil z₀ (t n) φ := by
      funext z
      show dil z₀ (t n) φ z - φ z + φ z = _
      ring
    have h2 : P201.gv (D : Set ℂ) (δ n + φU) = greenCov (ball z₀ (t n * r)) φ φ := by
      show greenCov (points D) ⇑(δ n + φU) ⇑(δ n + φU) = _
      rw [he, hD]
      exact greenCov_ball_dil z₀ (zero_lt_one.trans (ht1 n)) r φ.continuous
    rw [h2] at hn
    exact hn.le

/-- The clause proposed in the note (round disks only) follows. -/
theorem InteriorMarkov.round {Ω : Type} {flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    (hm : InteriorMarkov flags P U V O h k G) (D : Window)
    (hD : ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ points D = ball z r) (hc : closure (points D) ⊆ points O) :
    ∃ g : Ω → Fld D,
      FullRecordOn (flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k)
        P D G (fun x => restrictField D (h x)) g (fun _ => D) ∧
      ∀ᵐ x ∂P, x ∈ G → HarmonicMean D (g x) := by
  obtain ⟨z, r, hr, hD⟩ := hD
  exact hm D (stable_ball hr hD) hc

end CriticalFK.P801
