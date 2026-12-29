import CriticalFK.P227ChartLayerAe
import CriticalFK.P227Compare
import CriticalFK.P227Offset
import CriticalFK.P227Geometric
import CriticalFK.P211Shift
import CriticalFK.P211Crosscuts
import CriticalFK.P209Glue

/-! P227: the open crosscuts of a sampled fan are the half-layer of the field on the disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- The fan is the layer. -/
def FanLayer (e : CallerEndpoints) (h : Fld dWin) : Prop :=
  openFan (fan0 e h) = pt '' ((S10.halfLayer dWin 0 h).trace ∩ points dWin)

theorem fresh_layer (h65 : S10.L6_5_crosscuts) (h65i : S10.L6_5_identification) : FreshFact FanLayer := by
  intro μ _ hμ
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
  have h1 := h65i dWin S10.round_isJordanWindow 0 ν hν hord
  rw [hprod] at h1
  have h2 := ae_of_ae_map (hLg.prodMap measurable_id).aemeasurable h1
  have h4 : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), GoodList w.1 ∧ g w.1 = w.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((hμ.mono fun e he => he.1).and hge)
  filter_upwards [h2, h4, fan_all h65 μ hμ] with w k2 k4 k5
  have k := k2.1 0
  simp only [Prod.map, Function.comp_apply, k4.2, L, id_eq] at k
  have F := P211.family_of_fan k5.2.1
  have hT : P211.total (onSphere dWin) (S10.fanExcursions dWin (fan0 w.1 w.2)) = pt '' (S10.halfLayer dWin 0 w.2).trace := k
  show {z | ∃ g ∈ S10.fanExcursions dWin (fan0 w.1 w.2), z ∈ g.openTrace} = _
  ext z
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨x, hx, rfl⟩ := (F.cross a ha).2.1 hz
    obtain ⟨y, hy, e⟩ := hT.subset (subset_closure (Or.inr (mem_iUnion₂.2 ⟨a, ha, P211.openTrace_subset a hz⟩)))
    have : y = x := P202.pt_inj e
    subst this
    exact ⟨y, ⟨hy, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
    exact F.mem_openTrace ⟨x, hxD, rfl⟩ (hT.superset ⟨x, hx, rfl⟩)

/-! ### The mean -/

/-- **The half-layer of the shifted field at the shifted mean is the same set.** -/
theorem halfLayer_shift (h1 : S10.U6_1a) {W : Window} (hW : S10.IsDirichletDomain W) (d s : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * S10.heightGap),
      (S10.halfLayer W (d + s) (shift T (s * S10.heightGap))).trace = (S10.halfLayer W d T).trace := by
  have h0 := P202.heightGap_pos'
  have ha := P202.admissible_of_dirichlet hW
  have hF := (h1.2.1 W hW (d * S10.heightGap) S10.heightGap S10.heightGap h0 h0 (by linarith)).1
  have hu := (h1.2.1 W hW (d * S10.heightGap + s * S10.heightGap) S10.heightGap S10.heightGap h0 h0 (by linarith)).2 _
    (P211.up_map ha (s * S10.heightGap) hF).2
  have hG : Measurable fun T : Fld W => P211.upL (s * S10.heightGap)
      (S10.twoValued W (d * S10.heightGap) S10.heightGap S10.heightGap (shift T (-(s * S10.heightGap)))) :=
    (P211.measurable_upL _).comp (hF.1.comp (P211.meas_shift _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu
  rw [← P211.gff_up ha] at h
  filter_upwards [ae_of_ae_map (P211.meas_shift _).aemeasurable h] with T hT
  have h3 := hT.1
  simp only [id, P211.shift_back] at h3
  have e : d * S10.heightGap + s * S10.heightGap = (d + s) * S10.heightGap := by ring
  rw [e] at h3
  exact h3.symm

variable {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}

theorem center_ae (h1 : S10.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hf : S10.U6_1f_measurability)
    (hP : ComparisonLaw d K U p q P) : ∀ᵐ b ∂P, ∀ s n, Present d b s n →
      (S10.halfLayer dWin (slotCaller d b s n).node.mean (unitScalar d b s n)).trace =
        (S10.halfLayer dWin 0 (field0 d b s n)).trace := by
  have hg := P202.heightGap_pos'
  have := hP.1
  have hs := P214.famMeas_of h1
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  let A₁ : ℝ × Fld dWin → S10.Layer := fun x => S10.halfLayer dWin (x.1 / S10.heightGap) x.2
  let A₂ : ℝ × Fld dWin → S10.Layer := fun x => S10.halfLayer dWin 0 (shift x.2 (-x.1))
  have m1 : Measurable A₁ := by
    have := P214.meas_layer hs (Ω := ℝ × Fld dWin) (V := fun _ => dWin) (d := fun x => x.1 / S10.heightGap) (h := fun x => x.2)
      measurable_const (measurable_fst.div_const _) measurable_snd (fun _ => le_rfl)
    simpa only [P214.restrictField_self'] using this
  have m2 : Measurable A₂ := by
    have := P214.meas_layer hs (Ω := ℝ × Fld dWin) (V := fun _ => dWin) (d := fun _ => 0) (h := fun x => shift x.2 (-x.1))
      measurable_const measurable_const (N25_2.measurable_shiftMap.comp (measurable_snd.prodMk measurable_fst.neg))
      (fun _ => le_rfl)
    simpa only [P214.restrictField_self'] using this
  let A : ℝ → Fld dWin → Set ComparisonBase := fun c k => {_b | (A₁ (c, k)).trace = (A₂ (c, k)).trace}
  have hA : MeasurableSet {p : (ℝ × Fld dWin) × ComparisonBase | p.2 ∈ A p.1.1 p.1.2} :=
    (P209.meas_trace_eq m1 m2).preimage measurable_fst
  have key := caller_ae (hP.2.2.2.2 s n) (present_restrict h1 hb hh hf hP s n) (R := fun _ => True) (ae_of_all _ fun _ _ => trivial) hA
    fun c x => by
      have h3 := halfLayer_shift h1 disk_dirichlet (c / S10.heightGap) (-(c / S10.heightGap))
      rw [div_mul_cancel₀ _ hg.ne', neg_mul, div_mul_cancel₀ _ hg.ne', add_neg_cancel] at h3
      filter_upwards [h3] with k hk b _ _ _ _ _
      exact hk.symm
  filter_upwards [key] with b hb hp
  have h4 : (S10.halfLayer dWin ((callerMetadata d b s n).2 / S10.heightGap) (unitScalar d b s n)).trace = _ := hb hp
  rwa [show (callerMetadata d b s n).2 / S10.heightGap = (slotCaller d b s n).node.mean from mul_div_cancel_right₀ _ hg.ne'] at h4

end CriticalFK.P227
#print axioms CriticalFK.P227.fresh_layer
#print axioms CriticalFK.P227.center_ae
