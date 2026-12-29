import IGBlueprint.Lib.N21_2Projective

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace CriticalFK.P1102

/-- A chain of standard Borel samples can agree on prescribed observations
without agreeing on the samples themselves. -/
theorem exists_observed_chain
    {X Y : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (j : ∀ n, X n → Y n) (r : ∀ n, X (n + 1) → Y n)
    (hj : ∀ n, Measurable (j n)) (hr : ∀ n, Measurable (r n))
    (hc : ∀ n, (μ (n + 1)).map (r n) = (μ n).map (j n)) :
    ∃ Q : Measure (∀ n, X n), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun x => x n) = μ n) ∧
      ∀ᵐ x ∂Q, ∀ n, r n (x (n + 1)) = j n (x n) := by
  let last (n : ℕ) (x : ∀ i : Finset.Iic n, X i) : X n :=
    x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hlast (n : ℕ) : Measurable (last n) := measurable_pi_apply _
  let k (n : ℕ) := condDistrib id (r n) (μ (n + 1))
  let κ (n : ℕ) := (k n).comap (j n ∘ last n) ((hj n).comp (hlast n))
  let Q := Kernel.trajMeasure (μ 0) κ
  haveI : ∀ n, IsMarkovKernel (κ n) := fun n => by dsimp [κ, k]; infer_instance
  haveI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hpair (n : ℕ) (hμ : Q.map (fun x => x n) = μ n) :
      Q.map (fun x => (j n (x n), x (n + 1))) =
        (μ (n + 1)).map (fun x => (r n x, x)) := by
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := μ 0) (κ := κ) (a := n)
    change Q.map (frestrictLe n) ⊗ₘ κ n =
      Q.map (fun x => (frestrictLe n x, x (n + 1))) at h
    have hproj : Measurable
        (fun x : (∀ i : Finset.Iic n, X i) × X (n + 1) =>
          (j n (last n x.1), x.2)) :=
      ((hj n).comp ((hlast n).comp measurable_fst)).prodMk measurable_snd
    have he := congrArg (fun ν => ν.map
      (fun x : (∀ i : Finset.Iic n, X i) × X (n + 1) =>
        (j n (last n x.1), x.2))) h
    rw [Measure.map_map hproj (by fun_prop)] at he
    change ((Q.map (frestrictLe n)) ⊗ₘ κ n).map _ =
      Q.map (fun x => (j n (x n), x (n + 1))) at he
    have hd : (μ (n + 1)).map (fun x => (r n x, x)) =
        (μ (n + 1)).map (r n) ⊗ₘ k n :=
      (compProd_map_condDistrib (hr n).aemeasurable measurable_id.aemeasurable).symm
    rw [← he, hd, hc n, ← hμ, Measure.map_map (hj n) (measurable_pi_apply n)]
    ext S hS
    rw [Measure.map_apply hproj hS, Measure.compProd_apply (hproj hS),
      Measure.compProd_apply hS]
    have hm : Measurable (fun a : Y n =>
        (k n a) ((fun b : X (n + 1) => (a, b)) ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left (κ := k n) hS
    change (∫⁻ a, k n (j n (last n a))
      (Prod.mk (j n (last n a)) ⁻¹' S) ∂Q.map (frestrictLe n)) = _
    rw [lintegral_map hm ((hj n).comp (measurable_pi_apply n))]
    exact lintegral_map (hm.comp ((hj n).comp (hlast n))) (measurable_frestrictLe n)
  have hzero : Q.map (fun x => x 0) = μ 0 := by
    have hQ : Q.map (frestrictLe 0) =
        (μ 0).map (MeasurableEquiv.piUnique _).symm := by
      change (Kernel.trajMeasure (μ 0) κ).map (frestrictLe 0) = _
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have he := congrArg (fun ν => ν.map (last 0)) hQ
    rw [Measure.map_map (hlast 0) (by fun_prop), Measure.map_map (hlast 0)
      (MeasurableEquiv.piUnique _).symm.measurable] at he
    exact he.trans Measure.map_id
  have hmarg (n : ℕ) : Q.map (fun x => x n) = μ n := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have h := congrArg (fun ν =>
        ν.map (Prod.snd : Y n × X (n + 1) → X (n + 1))) (hpair n ih)
      rw [Measure.map_map measurable_snd (by fun_prop),
        Measure.map_map measurable_snd (by fun_prop)] at h
      exact h.trans Measure.map_id
  refine ⟨Q, inferInstance, hmarg, ae_all_iff.2 fun n => ?_⟩
  have hgraph : MeasurableSet {x : Y n × X (n + 1) | r n x.2 = x.1} :=
    measurableSet_eq_fun ((hr n).comp measurable_snd) measurable_fst
  have he : ∀ᵐ x ∂(μ (n + 1)).map (fun x => (r n x, x)), r n x.2 = x.1 :=
    (ae_map_iff ((hr n).prodMk measurable_id).aemeasurable hgraph).2
      (ae_of_all _ fun _ => rfl)
  rw [← hpair n (hmarg n)] at he
  exact ae_of_ae_map
    (((hj n).comp (measurable_pi_apply n)).prodMk
      (measurable_pi_apply (n + 1))).aemeasurable he

#print axioms exists_observed_chain

end CriticalFK.P1102
