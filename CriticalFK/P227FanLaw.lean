import CriticalFK.P227Marginal
import CriticalFK.P227PoolOrdinary
import CriticalFK.S10StatementsFans
import CriticalFK.S04Statements4
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_8PropLaw

/-! The fan of a sampled caller has the facts of Lemma 6.5. The field of the caller,
centred, and its ends have a law which is absolutely continuous to a product. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- The centred fan. -/
def fan0 (e : CallerEndpoints) (h : Fld dWin) (i : ℕ) : Curve :=
  S10.branch dWin 0 (pt e.1) (pt (e.2 i)) h

/-- What Section 6 needs of one sampled fan. -/
def FanProp (e : CallerEndpoints) (h : Fld dWin) : Prop :=
  GoodList e ∧ RawFan e.1 e.2 (fan0 e h) ∧
  (∀ i j, S10.MeetsOnlyOnCommonPrefix (fan0 e h i) (fan0 e h j)) ∧
  ∀ i j, i ≠ j → S10.TargetSeparation dWin (fan0 e h i) (fan0 e h j)

theorem FanProp.disk {e : CallerEndpoints} {h : Fld dWin} (H : FanProp e h) :
    DiskFan e.1 e.2 (fan0 e h) where
  facts :=
    { simple := fun i => (H.2.1 i).1
      finish_circle := fun i => ⟨e.2 i, (H.1.2.2 i).1, (H.2.1 i).2.2.1⟩
      meets := H.2.2.1
      separated := H.2.2.2
      off := fun i j hij => by
        rw [(H.2.1 i).2.2.1]; exact (H.2.1 j).2.2.2.2 i hij }
  source := H.1.1
  target := fun i => (H.1.2.2 i).1
  ne := fun i => (H.1.2.2 i).2.symm
  start := fun i => (H.2.1 i).2.1
  finish := fun i => (H.2.1 i).2.2.1
  inside := fun i => (H.2.1 i).2.2.2.1

/-- Lemma 6.5 for one random list, with the clauses on the crosscuts. -/
theorem fan_all (h65 : S10.L6_5_crosscuts) (μ : Measure CallerEndpoints)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ e ∂μ, GoodList e ∧
      ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O) :
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), FanProp w.1 w.2 ∧
      S10.FanCrosscuts dWin (fan0 w.1 w.2) ∧ S10.DenseBoundaryCrosscuts dWin (fan0 w.1 w.2) := by
  let L : CallerEndpoints → (ℕ → Sph × (ℕ → Sph)) := fun e _ => (pt e.1, fun i => pt (e.2 i))
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  have hL : Measurable L := measurable_pi_iff.2 fun _ =>
    (hpt.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i =>
      hpt.comp ((measurable_pi_apply i).comp measurable_snd))
  -- the ordinary lists: pass to a list which is ordinary everywhere
  have h0 : ∃ e₀ : CallerEndpoints, GoodList e₀ ∧
      ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e₀.2 n ∈ O := hμ.exists
  obtain ⟨B, hBs, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hμ)
  obtain ⟨e₀, he₀⟩ := h0
  let g : CallerEndpoints → CallerEndpoints := fun e => if e ∈ B then e₀ else e
  have hg : Measurable g := Measurable.ite hBm measurable_const measurable_id
  have hgood : ∀ e, S10.OrdinaryTargets dWin (pt (g e).1) (fun i => pt ((g e).2 i)) := by
    intro e
    by_cases he : e ∈ B
    · simp only [g, he, ite_true]; exact ordinary_of_good he₀.1 he₀.2
    · have : ¬ ¬ _ := fun hn => he (hBs hn)
      simp only [g, he, ite_false]
      exact ordinary_of_good (not_not.1 this).1 (not_not.1 this).2
  have hge : ∀ᵐ e ∂μ, g e = e := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with e he
    simp only [g, he, ite_false]
  let ν : Measure (ℕ → Sph × (ℕ → Sph)) := μ.map (L ∘ g)
  have hLg : Measurable (L ∘ g) := hL.comp hg
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply hLg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprod : ν.prod (gffLaw dWin fun _ => (0 : ℝ) * S10.heightGap) =
      (μ.prod (gffLaw dWin fun _ => 0)).map (Prod.map (L ∘ g) id) := by
    simp only [zero_mul]
    rw [← Measure.map_prod_map _ _ hLg measurable_id, Measure.map_id]
  have hord : ∀ᵐ e ∂ν, ∀ k, S10.OrdinaryTargets dWin (e k).1 (e k).2 := by
    -- all values are ordinary; use the measurable description of the range
    have hs : ∀ᵐ e ∂ν, ∀ k, (e k).1 ∈ frontier (onSphere dWin) ∧ Function.Injective (e k).2 ∧
        (∀ n, (e k).2 n ∈ frontier (onSphere dWin) ∧ (e k).2 n ≠ (e k).1) ∧
        ∀ U ∈ TopologicalSpace.countableBasis Sph, (U ∩ frontier (onSphere dWin)).Nonempty →
          ∃ n, (e k).2 n ∈ U := by
      have m1 : ∀ k, Measurable fun e : ℕ → Sph × (ℕ → Sph) => (e k).1 := fun k =>
        (measurable_pi_apply k).fst
      have m2 : ∀ k n, Measurable fun e : ℕ → Sph × (ℕ → Sph) => (e k).2 n := fun k n =>
        (measurable_pi_apply n).comp (measurable_pi_apply k).snd
      have mF : MeasurableSet (frontier (onSphere dWin)) := isClosed_frontier.measurableSet
      refine (ae_map_iff hLg.aemeasurable ?_).2 (ae_of_all _ fun e k => ?_)
      · simp only [Function.Injective, ofPred_forall, ofPred_and]
        refine MeasurableSet.iInter fun k => (m1 k mF).inter (MeasurableSet.inter ?_
          (MeasurableSet.inter ?_ ?_))
        · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
          by_cases hij : i = j
          · simp [hij]
          · have hc := (measurableSet_eq_fun (m2 k i) (m2 k j)).compl
            convert hc using 1
            ext e; simp [hij]
        · exact MeasurableSet.iInter fun n => (m2 k n mF).inter
            (measurableSet_eq_fun (m2 k n) (m1 k)).compl
        · refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis Sph)
            fun U hU => MeasurableSet.iInter fun _ => ?_
          simp only [ofPred_exists]
          exact MeasurableSet.iUnion fun n => m2 k n
            ((TopologicalSpace.isBasis_countableBasis Sph).isOpen hU).measurableSet
      · obtain ⟨a1, a2, a3, a4⟩ := hgood e
        refine ⟨a1, a2, a3, fun U hU ⟨z, hzU, hz⟩ => ?_⟩
        rw [← a4] at hz
        obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.1 hz U
          ((TopologicalSpace.isBasis_countableBasis Sph).isOpen hU) hzU
        exact ⟨n, hw⟩
    filter_upwards [hs] with e he k
    obtain ⟨a1, a2, a3, a4⟩ := he k
    refine ⟨a1, a2, a3, Subset.antisymm (closure_minimal (range_subset_iff.2 fun n => (a3 n).1)
      isClosed_frontier) fun z hz => mem_closure_iff.2 fun U hU hzU => ?_⟩
    obtain ⟨W, hW, hzW, hWU⟩ :=
      (TopologicalSpace.isBasis_countableBasis Sph).exists_subset_of_mem_open hzU hU
    obtain ⟨n, hn⟩ := a4 W hW ⟨z, hzW, hz⟩
    exact ⟨_, hWU hn, n, rfl⟩
  have h1 := h65 dWin S10.round_isJordanWindow 0 ν hν hord
  rw [hprod] at h1
  have h2 := ae_of_ae_map (hLg.prodMap measurable_id).aemeasurable h1
  have h3 := raw_fan μ (hμ.mono fun e he => he.1)
  have h4 : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), GoodList w.1 ∧ g w.1 = w.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((hμ.mono fun e he => he.1).and hge)
  filter_upwards [h2, h3, h4] with w k2 k3 k4
  have k := k2 0
  simp only [Prod.map, Function.comp_apply, k4.2, L, id_eq] at k
  exact ⟨⟨k4.1, k3, k.2.1, k.2.2.1⟩, k.1, k.2.2.2.2⟩

/-- Lemma 6.5 for one random list. -/
theorem fan_random (h65 : S10.L6_5_crosscuts) (μ : Measure CallerEndpoints)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ e ∂μ, GoodList e ∧
      ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O) :
    ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), FanProp w.1 w.2 :=
  (fan_all h65 μ hμ).mono fun _ h => h.1

end CriticalFK.P227
#print axioms CriticalFK.P227.fan_random
