import CriticalFK.P2243Text
import CriticalFK.P1302Tape
import CriticalFK.P660Resample

/-! K24: if a is uniform on 0, …, r and w is a tape, then w with the coordinate `showKey` shifted by (a, r) is again a tape. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.K24
open I01
open P2243 (shift showKey)

/-- One coordinate. -/
theorem mean_one (r : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : ∑ a ∈ Finset.range (r + 1), seedLaw {u | shift a r u ∈ A} = ((r + 1 : ℕ) : ℝ≥0∞) * seedLaw A := by
  have hr : (0:ℝ) < (r:ℝ) + 1 := by positivity
  let I : ℕ → Set ℝ := fun a => Ico ((a:ℝ) / (r + 1)) (((a:ℝ) + 1) / (r + 1))
  have h1 : ∀ a ∈ Finset.range (r + 1), seedLaw {u | shift a r u ∈ A} = ((r + 1 : ℕ) : ℝ≥0∞) * volume (A ∩ I a) := by
    intro a ha
    have hle : a ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hf : ∀ u : ℝ, shift a r u = (r + 1 : ℝ)⁻¹ * (a + u) := fun u => by rw [shift, min_eq_left hle, div_eq_inv_mul]
    have hm : Measurable fun u : ℝ => shift a r u := by simp only [hf]; fun_prop
    have e : {u | shift a r u ∈ A} ∩ Ico (0:ℝ) 1 = (fun u : ℝ => (a:ℝ) + u) ⁻¹' ((fun v : ℝ => (r + 1 : ℝ)⁻¹ * v) ⁻¹' (A ∩ I a)) := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ico, I, hf]
      refine and_congr_right fun _ => ?_
      rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h0 : MeasurableSet {u | shift a r u ∈ A} := hm hA
    rw [seedLaw, Measure.restrict_apply h0, e, measure_preimage_add, Real.volume_preimage_mul_left (by positivity)]
    congr 1
    rw [inv_inv, abs_of_pos hr, show (r:ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have hd : Pairwise (Function.onFun Disjoint fun a => A ∩ I a) := by
    intro a b hab
    refine Disjoint.mono inter_subset_right inter_subset_right (Set.disjoint_left.2 fun u h h' => hab ?_)
    simp only [I, mem_Ico, div_le_iff₀ hr, lt_div_iff₀ hr] at h h'
    have k1 : (a:ℝ) < b + 1 := by linarith
    have k2 : (b:ℝ) < a + 1 := by linarith
    have k1' : a < b + 1 := by exact_mod_cast k1
    have k2' : b < a + 1 := by exact_mod_cast k2
    omega
  rw [seedLaw, Measure.restrict_apply hA, ← measure_biUnion_finset (fun a _ b _ h => hd h) fun a _ => hA.inter measurableSet_Ico]
  congr 1
  ext u
  simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop, I, mem_Ico]
  constructor
  · rintro ⟨a, ha, h, h1, h2⟩
    have k : (a:ℝ) + 1 ≤ r + 1 := by exact_mod_cast ha
    exact ⟨h, (by positivity : (0:ℝ) ≤ (a:ℝ) / (r + 1)).trans h1, h2.trans_le ((div_le_one hr).2 k)⟩
  · rintro ⟨h, h1, h2⟩
    have k0 : 0 ≤ u * (r + 1) := by positivity
    have k1 := Nat.floor_le k0
    have k2 := Nat.lt_floor_add_one (u * (r + 1))
    refine ⟨⌊u * (r + 1)⌋₊, ?_, h, (div_le_iff₀ hr).2 k1, (lt_div_iff₀ hr).2 k2⟩
    refine (Nat.floor_lt k0).2 ?_
    push_cast
    nlinarith

/-- A new value at one place of a law which a kernel keeps. -/
theorem keep_lift {ι X : Type} [DecidableEq ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {σ : Measure ℝ} [IsProbabilityMeasure σ] (i : ι) {f : X × ℝ → X} (hf : Measurable f)
    (h : (μ.prod σ).map f = μ) : ((Measure.infinitePi fun _ : ι => μ).prod σ).map (fun p => Function.update p.1 i (f (p.1 i, p.2))) = Measure.infinitePi fun _ : ι => μ := by
  have hu : Measurable fun p : (ι → X) × X => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have hr := P660.resample_one μ i
  have hg : Measurable fun p : (ι → X) × ℝ => Function.update p.1 i (f (p.1 i, p.2)) :=
    hu.comp (measurable_fst.prodMk (hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))
  conv_lhs => rw [← hr]
  have e1 : (((Measure.infinitePi fun _ : ι => μ).prod μ).map (fun p => Function.update p.1 i p.2)).prod σ =
      (((Measure.infinitePi fun _ : ι => μ).prod μ).prod σ).map (Prod.map (fun p => Function.update p.1 i p.2) id) := by
    conv_lhs => rw [← Measure.map_id (μ := σ)]
    exact Measure.map_prod_map _ _ hu measurable_id
  rw [e1, Measure.map_map hg (hu.prodMap measurable_id)]
  have e2 : ((fun p : (ι → X) × ℝ => Function.update p.1 i (f (p.1 i, p.2))) ∘ Prod.map (fun p : (ι → X) × X => Function.update p.1 i p.2) id) =
      ((fun p : (ι → X) × X => Function.update p.1 i p.2) ∘ Prod.map id f) ∘ (MeasurableEquiv.prodAssoc : ((ι → X) × X) × ℝ ≃ᵐ (ι → X) × X × ℝ) := by
    funext p
    simp [MeasurableEquiv.prodAssoc]
  rw [e2, ← Measure.map_map (hu.comp (measurable_id.prodMap hf)) (MeasurableEquiv.measurable _), (measurePreserving_prodAssoc _ _ _).map_eq,
    ← Measure.map_map hu (measurable_id.prodMap hf), ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, h]
  exact hr

/-- The tape w with the coordinate `showKey` shifted. -/
def shown (a r : ℕ) (w : Seeds) : Seeds := fun k => if k = showKey then shift a r (w k) else w k

theorem shift_meas (a r : ℕ) : Measurable (shift a r) := by unfold shift; fun_prop

theorem shown_measurable (a r : ℕ) : Measurable (shown a r) := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold shown
  split_ifs
  · exact (shift_meas a r).comp (measurable_pi_apply k)
  · exact measurable_pi_apply k

/-- **The mean over the heads 0, …, r of the laws of the shifted tape is the law of the tape.** -/
theorem mean_seeds (r : ℕ) {S : Set Seeds} (hS : MeasurableSet S) :
    ∑ a ∈ Finset.range (r + 1), seedsLaw {w | shown a r w ∈ S} = ((r + 1 : ℕ) : ℝ≥0∞) * seedsLaw S := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  let put : Seeds × ℝ → Seeds := fun p => Function.update p.1 showKey p.2
  have mp : Measurable put := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = showKey
    · subst hj; simpa [put] using measurable_snd
    · simp only [put, Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have k0 : (seedLaw.prod seedLaw).map Prod.snd = seedLaw := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have k1 : (seedsLaw.prod seedLaw).map put = seedsLaw := keep_lift showKey measurable_snd k0
  have e : ∀ a w u, shown a r (put (w, u)) = put (w, shift a r u) := by
    intro a w u
    funext k
    unfold shown
    by_cases h : k = showKey
    · subst h; simp [put]
    · simp [put, h]
  have h1 : ∀ a, seedsLaw {w | shown a r w ∈ S} = ∫⁻ w, seedLaw {u | shift a r u ∈ {u | put (w, u) ∈ S}} ∂seedsLaw := by
    intro a
    have h0 : MeasurableSet {w | shown a r w ∈ S} := shown_measurable a r hS
    conv_lhs => rw [← k1]
    rw [Measure.map_apply mp h0, Measure.prod_apply (mp h0)]
    refine lintegral_congr fun w => congrArg seedLaw ?_
    ext u
    simp only [mem_preimage, mem_ofPred_eq, e]
  have m4 : ∀ a, Measurable fun w => seedLaw {u | shift a r u ∈ {u | put (w, u) ∈ S}} := fun a =>
    measurable_measure_prodMk_left (mp.comp (measurable_id.prodMap (shift_meas a r)) hS)
  have h2 : seedsLaw S = ∫⁻ w, seedLaw {u | put (w, u) ∈ S} ∂seedsLaw := by
    conv_lhs => rw [← k1]
    rw [Measure.map_apply mp hS, Measure.prod_apply (mp hS)]; rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← lintegral_finsetSum _ fun a _ => m4 a, h2,
    ← lintegral_const_mul _ (show Measurable fun w => seedLaw {u | put (w, u) ∈ S} from measurable_measure_prodMk_left (mp hS))]
  exact lintegral_congr fun w => mean_one r ((mp.comp (measurable_const.prodMk measurable_id)) hS)

end CriticalFK.K24
