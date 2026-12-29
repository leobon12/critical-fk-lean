import CriticalFK.P1627Zoom
import CriticalFK.P701Plan
import CriticalFK.P206Coding
import CriticalFK.P705Walls
import CriticalFK.I01DefsOrdinaryBorel
import Mathlib.Probability.Kernel.CondDistrib

/-! P1627: `ZoomPlane`. Off small balls the second field is the zoomed first field; inside it is drawn again from the
conditional law given the outside. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open ST2 MoT P701 I01

/-- Redrawing: if `Z` keeps the null sets of `r`, one can change `Z k` on what `r` does not see, so that the law is `≪ P`. -/
theorem redraw {X Y J : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace J] [StandardBorelSpace J] {P : Measure X} [IsProbabilityMeasure P] {A : Measure J} [IsProbabilityMeasure A] {r : X → Y} (hr : Measurable r)
    {Z : X → X} (hZ : Measurable Z) (hac : P.map (fun k => r (Z k)) ≪ P.map r) {T : J → J} (hT : Measurable T) (hTA : A.map T = A) :
    ∃ Q : Measure ((X × J) × (X × J)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P.prod A ∧ Q.map Prod.snd ≪ P.prod A ∧
      ∀ᵐ p ∂Q, p.2.2 = T p.1.2 ∧ r p.2.1 = r (Z p.1.1) := by
  let κ : Kernel Y X := condDistrib id r P
  have hrZ : Measurable fun k => r (Z k) := hr.comp hZ
  let κ' : Kernel (X × J) X := κ.comap (fun F => r (Z F.1)) (hrZ.comp measurable_fst)
  have hκ : (P.map r) ⊗ₘ κ = P.map fun k => (r k, k) := compProd_map_condDistrib hr.aemeasurable measurable_id.aemeasurable
  let G : (X × J) × X → (X × J) × (X × J) := fun q => (q.1, (q.2, T q.1.2))
  have hG : Measurable G := measurable_fst.prodMk (measurable_snd.prodMk (hT.comp measurable_fst.snd))
  have pr : IsProbabilityMeasure (((P.prod A) ⊗ₘ κ').map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  -- almost every fibre
  have fib : ∀ {p : Y × X → Prop}, MeasurableSet {q | p q} → (∀ᵐ k ∂P, p (r k, k)) → ∀ᵐ k ∂P, ∀ᵐ x ∂κ (r (Z k)), p (r (Z k), x) := by
    intro p hp h
    have h1 : ∀ᵐ q ∂(P.map r) ⊗ₘ κ, p q := by
      rw [hκ]; exact (ae_map_iff (hr.prodMk measurable_id).aemeasurable hp).2 h
    exact ae_of_ae_map hrZ.aemeasurable (hac.ae_le (Measure.ae_ae_of_ae_compProd h1))
  refine ⟨_, pr, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hG]
    exact Measure.fst_compProd _ _
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_map measurable_snd hG, Measure.map_apply (measurable_snd.comp hG) hN, measure_eq_zero_iff_ae_notMem]
    refine (Measure.ae_compProd_iff ((measurable_snd.comp hG) hN).compl).2 ?_
    have h1 : ∀ᵐ F ∂P.prod A, F ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
    have h2 : ∀ᵐ j ∂A, ∀ᵐ k ∂P, (k, j) ∉ N :=
      (Measure.ae_ae_comm (p := fun k j => (k, j) ∉ N) hN.compl).1 (Measure.ae_ae_of_ae_prod h1)
    have h3 : ∀ᵐ j ∂A, ∀ᵐ k ∂P, (k, T j) ∉ N := by
      rw [← hTA] at h2; exact ae_of_ae_map hT.aemeasurable h2
    have h4 : ∀ᵐ j ∂A, ∀ᵐ k ∂P, ∀ᵐ x ∂κ (r (Z k)), (x, T j) ∉ N := by
      filter_upwards [h3] with j hj
      exact fib (p := fun q => (q.2, T j) ∉ N) ((measurable_snd.prodMk measurable_const) hN.compl) hj
    have m : MeasurableSet {F : X × J | ∀ᵐ x ∂κ' F, (x, T F.2) ∉ N} := by
      have ht : MeasurableSet {q : (X × J) × X | (q.2, T q.1.2) ∈ N} :=
        (measurable_snd.prodMk (hT.comp measurable_fst.snd)) hN
      have h := (Kernel.measurable_kernel_prodMk_left (κ := κ') ht) (measurableSet_singleton 0)
      convert h using 1
      ext F
      change (∀ᵐ x ∂κ' F, (x, T F.2) ∉ N) ↔ κ' F _ = 0
      rw [measure_eq_zero_iff_ae_notMem]
      rfl
    exact (Measure.ae_prod_iff_ae_ae m).2 ((Measure.ae_ae_comm (p := fun k j => ∀ᵐ x ∂κ (r (Z k)), (x, T j) ∉ N) m).2 h4)
  · have mE : MeasurableSet {p : (X × J) × (X × J) | r p.2.1 = r (Z p.1.1)} :=
      measurableSet_eq_fun (hr.comp measurable_snd.fst) (hrZ.comp measurable_fst.fst)
    have h1 : ∀ᵐ p ∂((P.prod A) ⊗ₘ κ').map G, r p.2.1 = r (Z p.1.1) := by
      refine (ae_map_iff hG.aemeasurable mE).2 ((Measure.ae_compProd_iff (hG mE)).2 ?_)
      have h2 := fib (p := fun q => r q.2 = q.1) (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst) (ae_of_all _ fun k => rfl)
      exact (Measure.quasiMeasurePreserving_fst (μ := P) (ν := A)).ae h2
    have h2 : ∀ᵐ p ∂((P.prod A) ⊗ₘ κ').map G, p.2.2 = T p.1.2 :=
      (ae_map_iff hG.aemeasurable (measurableSet_eq_fun measurable_snd.snd (hT.comp measurable_fst.snd))).2 (ae_of_all _ fun q => rfl)
    exact h2.and h1

theorem free_prob : IsProbabilityMeasure freeRealLaw := by
  rw [P1604.real_eq, P1604.real]
  exact (Measure.isProbabilityMeasure_map_iff P1604.measurable_realMap.aemeasurable).2 inferInstance

theorem pts_free {z a c : ℂ} {R : ℝ} (ha : a ≠ 0) (h : FreeDisk z a c R) : ∀ s ∈ pts z a, R < dist s c := by
  have im : ∀ v : ℂ, v ∉ (fun w : ℂ => z + a * w) '' Metric.closedBall c R → R < dist ((v - z) / a) c := fun v hv => by
    by_contra hn
    exact hv ⟨(v - z) / a, not_lt.1 hn, by change z + a * ((v - z) / a) = v; rw [mul_div_cancel₀ _ ha]; ring⟩
  intro s hs
  simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact not_le.1 h.1.2.1
  · exact not_le.1 h.1.2.2
  · simpa using im 0 h.2.2.1
  · exact im 1 h.2.2.2

/-- **The coupling of the zoomed sphere with a sphere.** -/
theorem Gap8_of : CriticalFK.P701.Gap8 := by
  intro z a t c R ha ht hfree
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ s ∈ pts z a, R + δ ≤ dist s c := by
    have hne : (pts z a).Nonempty := ⟨0, by simp [pts]⟩
    obtain ⟨s₀, h0, h1⟩ := (pts z a).exists_min_image (fun s => dist s c) hne
    exact ⟨dist s₀ c - R, sub_pos.2 (pts_free ha hfree s₀ h0), fun s hs => by linarith [h1 s hs]⟩
  let ρ : ℕ → ℝ := fun n => δ / (n + 1)
  have hρ : ∀ n, 0 < ρ n := fun n => by positivity
  have hρδ : ∀ n, ρ n ≤ δ := fun n => div_le_self hδ.le (by have := n.cast_nonneg (α := ℝ); linarith)
  let Ω : ℕ → Window := fun n => ⟨(⋃ s ∈ pts z a, Metric.closedBall s (ρ n))ᶜ,
    ((pts z a).finite_toSet.isClosed_biUnion fun s _ => Metric.isClosed_closedBall).isOpen_compl⟩
  have hΩ : ∀ n, ∀ w ∈ points (Ω n), ∀ s ∈ pts z a, ρ n ≤ dist w s := fun n w hw s hs => by
    by_contra h
    exact hw (mem_iUnion₂.2 ⟨s, hs, (not_le.1 h).le⟩)
  have := free_prob
  have : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have hA := P705.affine_field z ha
  let Z : PlaneField → PlaneField := fun k => shift (S03F1.comp ⊤ (fun w => z + a * w) k) (2 * Real.log ‖a‖ + -Real.log t)
  have hconf : Conf (fun w : ℂ => z + a * w) ⊤ ⊤ :=
    ⟨by fun_prop, fun _ _ _ _ h => mul_left_cancel₀ ha (add_left_cancel h), fun _ _ => trivial⟩
  have hZ : Measurable Z := Lib.N25_2.measurable_shiftMap.comp ((S03F1.measurable_comp hconf).prodMk measurable_const)
  have key : ∀ n, ∃ Q : Measure (Fields × Fields), IsProbabilityMeasure Q ∧ Q.map Prod.fst = freeRealLaw.prod S10.auxiliaryLaw ∧
      Q.map Prod.snd ≪ freeRealLaw.prod S10.auxiliaryLaw ∧
      ∀ᵐ p ∂Q, p.2.2 = S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ p.1.2) ∧
        restrictField (Ω n) p.2.1 = restrictField (Ω n) (Z p.1.1) := fun n => by
    have : StandardBorelSpace (Fld (Ω n)) := LQGMetric.standardBorelSpace_distOn (Ω n)
    have mR : Measurable (restrictField (U := ⊤) (Ω n)) := Lib.N2_3R.measurable_restrictField le_top
    refine redraw mR hZ ?_ hA.1 hA.2
    refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
    rw [Measure.map_apply mR hF, measure_eq_zero_iff_ae_notMem] at h0
    refine (Measure.map_apply (mR.comp hZ) hF).trans (measure_eq_zero_iff_ae_notMem.2 ?_)
    have h1 := (fld_ae (p := fun k => restrictField (Ω n) k ∉ F) (mR hF.compl)).1 h0
    exact (fld_ae (p := fun k => restrictField (Ω n) (Z k) ∉ F) ((mR.comp hZ) hF.compl)).2
      (keeps_zoom z ha (2 * Real.log ‖a‖ + -Real.log t) (hρ n) (hΩ n) F hF h1)
  choose P h1 h2 h3 h4 using key
  refine ⟨pts z a, ρ, hρ, ?_, fun n s hs => ?_, P, fun n => ⟨h1 n, h2 n, h3 n, ?_⟩⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at h
    exact h.congr fun n => mul_one_div _ _
  · refine disjoint_left.2 fun w hw hw' => ?_
    have a1 : dist w s ≤ ρ n := hw
    have a2 : dist w c < R := hw'
    have a3 := dist_triangle_left s c w
    linarith [hδs s hs, hρδ n]
  · filter_upwards [h4 n] with p hp
    refine ⟨hp.1, fun W hW => ?_⟩
    have hWΩ : W ≤ Ω n := fun w hw hw' => by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw'
      exact disjoint_left.1 (hW s hs) hws hw
    have := congrArg (restrictField W) hp.2
    rw [S03S2.rest_rest hWΩ le_top, S03S2.rest_rest hWΩ le_top] at this
    exact this

end CriticalFK.P1627
#print axioms CriticalFK.P1627.Gap8_of
