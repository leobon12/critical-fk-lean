import CriticalFK.P38CollectionAction
import CriticalFK.P38Mobius
import CriticalFK.P39Counting
import CriticalFK.P208Campbell
import CriticalFK.P209SideMeas
import CriticalFK.P209Loops
import CriticalFK.S02StatementsFinal
import CriticalFK.S10StatementsReconstruction

/-! No wall passes through infinity: the sphere law of the loops is invariant under Möbius maps,
so infinity is as good as a typical point of the plane, and the loops have zero area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P220
open S10

theorem smallCarpet_null {A : Set ℂ} (h : SmallCarpet ⊤ A) : volume A = 0 := by
  have hA : A = ⋃ k : ℕ, A ∩ closedBall 0 (k : ℝ) := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [hA]
  refine measure_iUnion_null fun k => ?_
  obtain ⟨C, d, hC, hd, N, hN⟩ := h (closedBall 0 (k : ℝ)) (isCompact_closedBall _ _)
    (fun _ _ => trivial)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.rpow 2 (-(n : ℝ) * d))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← mul_zero C]
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.const_mul C ?_)
    have h1 : ∀ n : ℕ, Real.rpow 2 (-(n : ℝ) * d) = ((2 : ℝ) ^ (-d)) ^ n := fun n => by
      show (2 : ℝ) ^ (-(n : ℝ) * d) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    simp only [h1]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans (measure_mono fun z hz => ?_) (hN n hn)
  have h2 : dist z z < (2 : ℝ) ^ (-(n : ℤ)) := by rw [dist_self]; positivity
  exact ⟨z, hz, h2⟩

/-- The collections with a loop through `z`. -/
def through (z : Sph) : Set ST3.LoopCollection :=
  {Γ | ∃ i : ST3.Occurrence Γ, z ∈ (ST3.occurrenceLoop i).trace}

theorem measurable_through (z : Sph) : MeasurableSet (through z) := by
  have hc : MeasurableSet {a : ST3.Loop | z ∈ a.trace} :=
    P39.trace_membership_measurable.preimage (measurable_id.prodMk (measurable_const (a := z)))
  have h1 := P39.loopSum_measurable ({a : ST3.Loop | z ∈ a.trace}.indicator 1)
    (measurable_one.indicator hc)
  have e : through z = {Γ | ST3.loopSum Γ ({a : ST3.Loop | z ∈ a.trace}.indicator 1) = 0}ᶜ := by
    ext Γ
    simp only [through, mem_ofPred_eq, mem_compl_iff, ST3.loopSum, ENNReal.tsum_eq_zero, not_forall]
    refine exists_congr fun i => ?_
    by_cases h : z ∈ (ST3.occurrenceLoop i).trace <;> simp [h]
  rw [e]
  exact (h1 (measurableSet_singleton 0)).compl

theorem toPole_mobius (z : ℂ) : ST2.IsMobius (Lib.SphereTopology.toPole z) := by
  refine ⟨0, 1, 1, -z, by simp, fun p => ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine Eq.trans Lib.SphereTopology.invert_pole ?_
    show pt 0 = if (1 : ℂ) = 0 then pole else pt (0 / 1)
    simp
  | coe w =>
    show Lib.SphereTopology.toPole z (pt w) =
      if 1 * w + -z = 0 then pole else pt ((0 * w + 1) / (1 * w + -z))
    rw [Lib.SphereTopology.toPole_apply_pt]
    by_cases h : w = z
    · subst h; simp [Lib.SphereTopology.invert_pt_zero]
    · have h1 : w - z ≠ 0 := sub_ne_zero.2 h
      rw [Lib.SphereTopology.invert_pt_of_ne h1, ite_eq_right (by simpa [← sub_eq_add_neg] using h1)]
      congr 1
      rw [zero_mul, zero_add, one_mul, one_div, sub_eq_add_neg]

theorem through_map (f : Sph ≃ₜ Sph) (z : Sph) :
    ST3.mapCollection f ⁻¹' through (f z) = through z := by
  ext Γ
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [he, P38.loop_map_trace] at hj
    obtain ⟨y, hy, hyz⟩ := hj
    exact ⟨i, f.injective hyz ▸ hy⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by rw [he, P38.loop_map_trace]; exact ⟨z, hi, rfl⟩⟩

theorem law_through (h : S02.CLE4SphereLaw) (z : ℂ) :
    (ST3.cle4Law : Measure ST3.LoopCollection) (through pole) =
      (ST3.cle4Law : Measure ST3.LoopCollection) (through (pt z)) := by
  have h1 := h.2.2.1 _ (toPole_mobius z)
  have hm : AEMeasurable (ST3.mapCollection (Lib.SphereTopology.toPole z))
      (ST3.cle4Law : Measure ST3.LoopCollection) :=
    (ST3.mapCollection_continuous _).measurable.aemeasurable
  conv_lhs => rw [← h1]
  rw [Measure.map_apply_of_aemeasurable hm (measurable_through _),
    ← Lib.SphereTopology.toPole_self z, through_map]

theorem ae_no_pole (h : S02.CLE4SphereLaw) (hb : U6_1b) (hc : U6_1c_loops) (p : Bool) :
    ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace := by
  obtain ⟨hP, -, hval, hum, ⟨ν, hν, hQν⟩, -⟩ := (hb p).1
  obtain rfl := h.2.1 ν hν
  set Q := preliminaryLaw p
  -- the walls through a point, on the sample space
  let S : Set (WallSample × ℂ) := {y | ∃ W, Occurs y.1.2 W ∧ pt y.2 ∈ W.loop.trace}
  have hS : MeasurableSet S := by
    have hT : MeasurableSet {y : ST3.Loop × ℂ | pt y.2 ∈ y.1.trace} :=
      P39.trace_membership_measurable.preimage (measurable_fst.prodMk
        (OnePoint.continuous_coe.measurable.comp measurable_snd))
    have e : S = ⋃ n : ℕ, {y : WallSample × ℂ | (y.1.2 n).isSome} ∩
        (fun y : WallSample × ℂ => ((selectedWall y.1.2 n).loop, y.2)) ⁻¹'
          {y : ST3.Loop × ℂ | pt y.2 ∈ y.1.trace} := by
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨W, ⟨n, hn⟩, hz⟩
        exact ⟨n, by simp [hn], by simpa [selectedWall, hn] using hz⟩
      · rintro ⟨n, hn, hz⟩
        obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
        exact ⟨W, ⟨n, hW⟩, by simpa [selectedWall, hW] using hz⟩
    rw [e]
    refine MeasurableSet.iUnion fun n => (measurable_fst (P208.measurable_wallSelected n)).inter ?_
    refine Measurable.prodMk ?_ measurable_snd hT
    exact P209.measurable_loop.comp ((P208.measurable_selectedWall n).comp
      (measurable_snd.comp measurable_fst))
  have hnull : (Q.prod volume) S = 0 := by
    rw [Measure.measure_prod_null hS]
    have h1 := (P208.ae_wallCampbell_iff Q _).1 (hc p)
    filter_upwards [h1] with x hx
    have e : Prod.mk x ⁻¹' S = ⋃ n : ℕ, {z : ℂ | ∃ W, x.2 n = some W ∧ pt z ∈ W.loop.trace} := by
      ext z
      simp only [S, Occurs, mem_preimage, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨W, ⟨n, hn⟩, hz⟩ => ⟨n, W, hn, hz⟩, fun ⟨n, W, hn, hz⟩ => ⟨W, ⟨n, hn⟩, hz⟩⟩
    show volume (Prod.mk x ⁻¹' S) = 0
    rw [e]
    refine measure_iUnion_null fun n => ?_
    cases hn : x.2 n with
    | none => simp
    | some W =>
      refine measure_mono_null ?_ (smallCarpet_null (hx W ⟨n, hn⟩).2)
      rintro z ⟨W', hW', hz⟩
      cases hW'; exact hz
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Q ((fun x => (x, z)) ⁻¹' S) = 0 := by
    have h1 : (volume.prod Q) (Prod.swap ⁻¹' S) = 0 := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS] at hnull
      exact hnull
    have h2 := Measure.measure_ae_null_of_prod_null h1
    exact h2.exists
  have h3 : (ST3.cle4Law : Measure ST3.LoopCollection) (through (pt z)) = 0 := by
    rw [← hQν, Measure.map_apply hum (measurable_through _)]
    refine measure_mono_null_ae ?_ hz
    filter_upwards [hval] with x hx hxz
    obtain ⟨i, hi⟩ := hxz
    have h4 := hx.2 i.val.1
    have h5 : ({n | ∃ W, x.2 n = some W ∧ W.loop = i.val.1.val} : Set ℕ).encard ≠ 0 := by
      rw [← h4]
      exact_mod_cast (Nat.ne_zero_of_lt i.property)
    obtain ⟨n, W, hn, hW⟩ := Set.encard_ne_zero.1 h5
    exact ⟨W, ⟨n, hn⟩, by rw [hW]; exact hi⟩
  rw [← law_through h z, ← hQν, Measure.map_apply hum (measurable_through _)] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3, hval] with x hx hv W hW hpW
  apply hx
  obtain ⟨n, hn⟩ := hW
  have hdiam : 0 < W.loop.diameter := by
    obtain ⟨a, ha, b, hb, hab⟩ := P209.simple_trace_nontrivial (hv.1.1 W ⟨n, hn⟩).1.1
    exact (dist_pos.2 hab).trans_le
      (dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb)
  have h4 := hv.2 ⟨W.loop, hdiam⟩
  have h5 : (unmarked x.2).multiplicity ⟨W.loop, hdiam⟩ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, Set.encard_eq_zero] at h4
    exact (h4 ▸ (⟨W, hn, rfl⟩ : n ∈ {n | ∃ V, x.2 n = some V ∧ V.loop = W.loop}) :
      n ∈ (∅ : Set ℕ))
  exact ⟨⟨(⟨W.loop, hdiam⟩, 0), Nat.pos_of_ne_zero h5⟩, hpW⟩

end CriticalFK.P220
