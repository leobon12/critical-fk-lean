import CriticalFK.P1204Grid
import CriticalFK.P1127
import CriticalFK.P1140Plan

/-! P1204: characters for tests which cross the carpet (`P1140.Gap6`). For each mesh the set of removed
grid pieces takes finitely many values; on each value the test is fixed and keeps off the trace. Then
the mesh tends to zero, by dominated convergence on both sides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P1204
open S10 P1086 P1140 P1127

variable {U : Window} (φ : Test U)

theorem meas_bad (n : ℕ) (S : Finset (ℕ × ℕ)) :
    MeasurableSet {A : Layer | bad φ n A.trace = S} := by
  have e : {A : Layer | bad φ n A.trace = S} = ⋂ i : ℕ × ℕ, {A : Layer |
      (i ∈ idx φ n ∧ (Metric.closedBall (ctr φ n i) (mesh n / 2) ∩ A.trace).Nonempty) ↔ i ∈ S} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, bad, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  exact ((MeasurableSet.const _).inter (P202.measurable_layer_hit_closedBall _ _)).iff
    (MeasurableSet.const _)

/-- A finite Borel choice of measurable functions is measurable. -/
theorem meas_choice (n : ℕ) {F : Finset (ℕ × ℕ) → Fld U × Layer → ℂ} (hF : ∀ S, Measurable (F S)) :
    Measurable fun y : Fld U × Layer => F (bad φ n y.2.trace) y := by
  intro s hs
  have e : (fun y : Fld U × Layer => F (bad φ n y.2.trace) y) ⁻¹' s =
      ⋃ S : Finset (ℕ × ℕ), (Prod.snd ⁻¹' {A : Layer | bad φ n A.trace = S}) ∩ F S ⁻¹' s := by
    ext y; simp
  rw [e]
  exact MeasurableSet.iUnion fun S => (measurable_snd (meas_bad φ n S)).inter (hF S hs)

theorem sum_choice {P : Measure (Fld U × Layer)} [IsFiniteMeasure P] (n : ℕ) {B : Set Layer}
    (hB : MeasurableSet B) {F : Finset (ℕ × ℕ) → Fld U × Layer → ℂ} (hF : ∀ S, Measurable (F S))
    (h1 : ∀ S y, ‖F S y‖ ≤ 1) :
    ∫ y in Prod.snd ⁻¹' B, F (bad φ n y.2.trace) y ∂P = ∑ S ∈ (idx φ n).powerset,
      ∫ y in Prod.snd ⁻¹' (B ∩ {A : Layer | bad φ n A.trace = S}), F S y ∂P := by
  have hm : ∀ S, MeasurableSet (Prod.snd ⁻¹' (B ∩ {A : Layer | bad φ n A.trace = S}) :
      Set (Fld U × Layer)) := fun S => measurable_snd (hB.inter (meas_bad φ n S))
  have e : (Prod.snd ⁻¹' B : Set (Fld U × Layer)) = ⋃ S ∈ (idx φ n).powerset,
      Prod.snd ⁻¹' (B ∩ {A : Layer | bad φ n A.trace = S}) := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), h, rfl⟩,
      fun ⟨_, _, h, _⟩ => h⟩
  rw [e, integral_biUnion_finset _ (fun S _ => hm S)
    (fun S _ T _ hST => disjoint_left.2 fun y h h' => hST (h.2.symm.trans h'.2))
    fun S _ => (Integrable.of_bound (meas_choice φ n hF).aestronglyMeasurable 1
      (ae_of_all _ fun y => h1 _ y)).integrableOn]
  refine Finset.sum_congr rfl fun S _ => setIntegral_congr_fun (hm S) fun y hy => ?_
  show F (bad φ n y.2.trace) y = F S y
  rw [show bad φ n y.2.trace = S from hy.2]

theorem points_off (A : Layer) : (P201.off U A : Set ℂ) = points U \ A.trace := rfl

theorem norm_char (hU : LQGMetric.ZBAdmissible U) (ψ : Test U) (A : Layer) : ‖layerChar U ψ A‖ ≤ 1 :=
  P202.norm_charGaussian_le _ (P201.Adm.gv_nonneg hU (P201.off_le U A) ψ)

theorem meas_cis (ψ : Test U) : Measurable fun y : Fld U × Layer => cis (y.1 ψ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp ((P201.meas_ev ψ).comp measurable_fst)

theorem norm_cis (x : ℝ) : ‖cis x‖ ≤ 1 := (Lib.N27_1Fin.norm_cis_one x).le

/-- The identity at a fixed mesh. -/
theorem at_mesh (hU : LQGMetric.ZBAdmissible U) {P : Measure (Fld U × Layer)} [IsFiniteMeasure P]
    (h : OffCharacters U P) (n : ℕ) {B : Set Layer} (hB : MeasurableSet B) :
    ∫ y in Prod.snd ⁻¹' B, cis (y.1 (good φ n (bad φ n y.2.trace))) ∂P =
      ∫ y in Prod.snd ⁻¹' B, layerChar U (good φ n (bad φ n y.2.trace)) y.2 ∂P := by
  rw [sum_choice φ n hB (F := fun S y => cis (y.1 (good φ n S))) (fun S => meas_cis _)
      fun S y => norm_cis _,
    sum_choice φ n hB (F := fun S y => layerChar U (good φ n S) y.2)
      (fun S => (measurable_layerChar U _).comp measurable_snd) fun S y => norm_char hU _ _]
  refine Finset.sum_congr rfl fun S _ => h _ (hB.inter (meas_bad φ n S)) _ fun A hA => ?_
  rw [← show bad φ n A.trace = S from hA.2]
  exact good_off φ n A.trace

theorem abs_layerMean_le {A : Layer} {c : ℝ} (h : ∀ n, CellIndex U A n →
    A.label n = c - 2 * heightGap ∨ A.label n = c + 2 * heightGap) (z : ℂ) :
    |layerMean U A z| ≤ |c| + 2 * heightGap := by
  have hg := heightGap_pos
  rw [P201.layerMean_eq]
  split_ifs with hz
  · have h1 := neg_abs_le c
    have h2 := le_abs_self c
    rcases h _ ((P201.cellIndex_iff U A _).2 (P201.ix_spec hz).1) with e | e <;> rw [e] <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [abs_zero]; positivity

theorem meas_mean (U : Window) (A : Layer) : Measurable fun z => layerMean U A z := by
  have hp : Measurable fun z : ℂ => (((U, A), z) : (Window × Layer) × ℂ) := measurable_prodMk_left
  have h := P201.meas_layerMean.comp hp
  exact h

theorem lim_green (hU : LQGMetric.ZBAdmissible U) {A : Layer} (h0 : volume (A.trace ∩ points U) = 0) :
    Tendsto (fun n => greenCov (points U \ A.trace) (good φ n (bad φ n A.trace))
      (good φ n (bad φ n A.trace))) atTop (𝓝 (greenCov (points U \ A.trace) φ φ)) := by
  have h := lim_var φ hU A.closed.isClosed h0 (P201.off_le U A)
  exact h

theorem lim_charG {a v : ℕ → ℝ} {a' v' : ℝ} (ha : Tendsto a atTop (𝓝 a')) (hv : Tendsto v atTop (𝓝 v')) :
    Tendsto (fun n => charGaussian (a n) (v n)) atTop (𝓝 (charGaussian a' v')) := by
  have h := (P201.charG_cont.tendsto (a', v')).comp (ha.prodMk_nhds hv)
  exact h

theorem lim_layerChar {A : Layer} {ψ : ℕ → Test U}
    (h1 : Tendsto (fun n => ∫ z, layerMean U A z * ψ n z) atTop (𝓝 (∫ z, layerMean U A z * φ z)))
    (h2 : Tendsto (fun n => greenCov (points U \ A.trace) (ψ n) (ψ n)) atTop
      (𝓝 (greenCov (points U \ A.trace) φ φ))) :
    Tendsto (fun n => layerChar U (ψ n) A) atTop (𝓝 (layerChar U φ A)) :=
  lim_charG h1 h2

theorem lim_char (hU : LQGMetric.ZBAdmissible U) {A : Layer} (h0 : volume (A.trace ∩ points U) = 0)
    {c : ℝ} (h : ∀ n, CellIndex U A n →
      A.label n = c - 2 * heightGap ∨ A.label n = c + 2 * heightGap) :
    Tendsto (fun n => layerChar U (good φ n (bad φ n A.trace)) A) atTop (𝓝 (layerChar U φ A)) := by
  have h1 := lim_mean φ A.closed.isClosed h0 (meas_mean U A) (abs_layerMean_le h)
  have h2 := lim_green φ hU h0
  exact lim_layerChar φ h1 h2

/-- **Tests which cross the carpet.** -/
theorem Gap6_of : CriticalFK.P1140.Gap6 := by
  intro U c P hU hg hr hoff B hB φ
  have := hg.1
  have h1 : Tendsto (fun n => ∫ y in Prod.snd ⁻¹' B, cis (y.1 (good φ n (bad φ n y.2.trace))) ∂P)
      atTop (𝓝 (∫ y in Prod.snd ⁻¹' B, cis (y.1 φ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (meas_choice φ n (F := fun S y => cis (y.1 (good φ n S)))
        fun S => meas_cis _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun y => norm_cis _) (ae_restrict_of_ae ?_)
    filter_upwards [hr] with y hy
    exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (lim_field φ hy.1 hy.2)
  have h2 : Tendsto (fun n => ∫ y in Prod.snd ⁻¹' B,
      layerChar U (good φ n (bad φ n y.2.trace)) y.2 ∂P)
      atTop (𝓝 (∫ y in Prod.snd ⁻¹' B, layerChar U φ y.2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (meas_choice φ n (F := fun S y => layerChar U (good φ n S) y.2)
        fun S => (measurable_layerChar U _).comp measurable_snd).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => norm_char hU _ _) (ae_restrict_of_ae ?_)
    filter_upwards [hg.2.2] with y hy
    exact lim_char φ hU hy.2.1 hy.2.2.2
  exact tendsto_nhds_unique h1 (h2.congr fun n => (at_mesh φ hU hoff n hB).symm)

end CriticalFK.P1204
