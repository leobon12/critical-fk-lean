import CriticalFK.P2243Shift
import CriticalFK.P660Resample

/-! P2243, Way B: `Mean`. If a is uniform on 0, …, r and U uniform on [0,1), then (a + U)/(r + 1) is uniform on [0,1); the same for one coordinate of the tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01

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

/-- The tapes w with the value u at `showKey` of the rank L of the block b. -/
def put {n : ℕ} (b : Fin n) (L : ℕ) (p : (Fin n → BlockSeeds) × ℝ) : Fin n → BlockSeeds :=
  Function.update p.1 b (Function.update (p.1 b) L (Function.update (p.1 b L) showKey p.2))

theorem mean_of : Mean := by
  intro n b L r S hS
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have upd : ∀ {ι X : Type} [DecidableEq ι] [MeasurableSpace X] (i : ι) {g : (ι → X) × ℝ → X}, Measurable g → Measurable fun p : (ι → X) × ℝ => Function.update p.1 i (g p) := by
    intro ι X _ _ i g hg
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hg
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have m1 : Measurable fun p : Seeds × ℝ => Function.update p.1 showKey p.2 := upd showKey measurable_snd
  have n1 : Measurable fun p : BlockSeeds × ℝ => (p.1 L, p.2) := ((measurable_pi_apply L).comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun p : BlockSeeds × ℝ => Function.update p.1 L (Function.update (p.1 L) showKey p.2) :=
    upd (X := Seeds) L (g := fun p : BlockSeeds × ℝ => Function.update (p.1 L) showKey p.2) (m1.comp n1)
  have n2 : Measurable fun p : (Fin n → BlockSeeds) × ℝ => (p.1 b, p.2) := ((measurable_pi_apply b).comp measurable_fst).prodMk measurable_snd
  have m3 : Measurable (put b L) :=
    upd (X := BlockSeeds) b (g := fun p : (Fin n → BlockSeeds) × ℝ => Function.update (p.1 b) L (Function.update (p.1 b L) showKey p.2)) (m2.comp n2)
  have k0 : (seedLaw.prod seedLaw).map Prod.snd = seedLaw := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have k1 : (seedsLaw.prod seedLaw).map (fun p : Seeds × ℝ => Function.update p.1 showKey p.2) = seedsLaw := keep_lift showKey measurable_snd k0
  have k2 : (blockSeedsLaw.prod seedLaw).map (fun p : BlockSeeds × ℝ => Function.update p.1 L (Function.update (p.1 L) showKey p.2)) = blockSeedsLaw := keep_lift L m1 k1
  have k3 : ((Measure.pi fun _ : Fin n => blockSeedsLaw).prod seedLaw).map (put b L) = Measure.pi fun _ : Fin n => blockSeedsLaw := by
    rw [← Measure.infinitePi_eq_pi]; exact keep_lift b m2 k2
  set ν := Measure.pi fun _ : Fin n => blockSeedsLaw
  have hsh : ∀ a, Measurable fun u : ℝ => shift a r u := fun a => by unfold shift; fun_prop
  have hmv : ∀ a, Measurable (moved b L a r : (Fin n → BlockSeeds) → _) := by
    intro a
    refine measurable_pi_iff.2 fun b' => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    have h0 : Measurable fun w : Fin n → BlockSeeds => w b' i k := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (measurable_pi_apply b'))
    unfold moved
    split_ifs
    · exact (hsh a).comp h0
    · exact h0
  have e : ∀ a w u, moved b L a r (put b L (w, u)) = put b L (w, shift a r u) := by
    intro a w u
    funext b' i k
    unfold moved put
    by_cases h1 : b' = b
    · subst h1
      by_cases h2 : i = L
      · subst h2
        by_cases h3 : k = showKey
        · subst h3; simp
        · simp [h3]
      · simp [h2]
    · simp [h1]
  have h1 : ∀ a, ν {w | moved b L a r w ∈ S} = ∫⁻ w, seedLaw {u | shift a r u ∈ {u | put b L (w, u) ∈ S}} ∂ν := by
    intro a
    have h0 : MeasurableSet {w | moved b L a r w ∈ S} := hmv a hS
    conv_lhs => rw [← k3]
    rw [Measure.map_apply m3 h0, Measure.prod_apply (m3 h0)]
    refine lintegral_congr fun w => congrArg seedLaw ?_
    ext u
    simp only [mem_preimage, mem_ofPred_eq, e]
  have m4 : ∀ a, Measurable fun w => seedLaw {u | shift a r u ∈ {u | put b L (w, u) ∈ S}} := fun a =>
    measurable_measure_prodMk_left (m3.comp (measurable_id.prodMap (hsh a)) hS)
  have h2 : ν S = ∫⁻ w, seedLaw {u | put b L (w, u) ∈ S} ∂ν := by
    conv_lhs => rw [← k3]
    rw [Measure.map_apply m3 hS, Measure.prod_apply (m3 hS)]; rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← lintegral_finsetSum _ fun a _ => m4 a, h2,
    ← lintegral_const_mul _ (show Measurable fun w => seedLaw {u | put b L (w, u) ∈ S} from measurable_measure_prodMk_left (m3 hS))]
  exact lintegral_congr fun w => mean_one r ((m3.comp (measurable_const.prodMk measurable_id)) hS)

end CriticalFK.P2243
