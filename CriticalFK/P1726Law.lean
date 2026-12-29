import CriticalFK.P1726Entry
import CriticalFK.P1726Thin
import CriticalFK.P1663Sound
import CriticalFK.P651
import CriticalFK.P348Seeds

/-! P1726: resampling of the source and the list, and integration over the disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P842 P957 P1662 P480

theorem reroot_crit (k s : ℕ) : (crit k).map (fun D => P800.rerootF D s) = crit k := by
  unfold crit
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  conv_rhs => rw [← P651.RootsFree_of.1 k s, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem reindex_seeds {θ : SeedKey → SeedKey} (hθ : Function.Injective θ) :
    MeasurePreserving (fun (u : Seeds) q => u (θ q)) seedsLaw seedsLaw := by
  have := P657.seed_probability
  exact ⟨measurable_pi_iff.2 fun q => measurable_pi_apply _, P348.infinitePi_reindex seedLaw hθ⟩

/-- The value of an entry with a fixed list. -/
def entryAt (k : ℕ) (B : Set (S12.Address → Option S12.SidePath)) (σ : ℕ → ℕ) : ℝ≥0∞ :=
  fanLaw k {x | P1663.paths (P564.entryTree 2 x.1 x.2 (P1663.slotMode k σ)) ∈ B}

variable {k : ℕ} {B : Set (S12.Address → Option S12.SidePath)} (hB : MeasurableSet {t : S12.PrimaryInput | P1663.paths t ∈ B})
include hB

theorem joint_measurable : MeasurableSet {z : (ℕ → ℕ) × FanInput |
    P1663.paths (P564.entryTree 2 z.2.1 z.2.2 (P1663.slotMode k z.1)) ∈ B} :=
  ((P564.entryTree_measurable 2).comp (measurable_snd.prodMk ((P1663.mode_measurable k).comp measurable_fst))) hB

theorem entryAt_measurable : Measurable (entryAt k B) := by
  have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have : SFinite (fanLaw k) := by unfold fanLaw; infer_instance
  exact measurable_measure_prodMk_left (joint_measurable hB)

theorem entryPaths_eq {E : Set ℕ} : P1663.entryPaths k E B = ∫⁻ σ, entryAt k B σ ∂P1663.slotsLaw (uniformOn E) := by
  have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have : SFinite (fanLaw k) := by unfold fanLaw; infer_instance
  exact Measure.prod_apply (joint_measurable hB)

omit hB in
theorem entryAt_disk (σ : ℕ → ℕ) : ∫⁻ D, seedsLaw {u | P1663.paths (P564.entryTree 2 D u (P1663.slotMode k σ)) ∈ B} ∂crit k ≤
    entryAt k B σ := fan_ge k {x | P1663.paths (P564.entryTree 2 x.1 x.2 (P1663.slotMode k σ)) ∈ B}

/-- One fixed source and list. -/
theorem fixed_list (hk : 0 < k) {T : FanInput → S12.PrimaryInput} {ρ s : ℕ} (hs : s < k) {Z : Set ℕ} (hZ : ∃ n ∈ Z, n < k)
    {z : ℝ × (ℕ → ℝ)} (hz : DenseList z.2) {K : Filling → List ℕ} (hK : ∀ D J, joinedDisk D.2 = some J → K D = J.interior.key)
    (hT : ∀ (D : Filling) (J : JoinedDisk D.1 D.2), D.1 = k → joinedDisk D.2 = some J → ∀ u, ∃ v : Seeds,
      (∀ q, q ≠ (0, [], physicalLoopKey (ST1.representative J.sample.1) J.anchor) → v q = glue J.interior.key z u q) ∧
      P1663.paths (T (D, glue J.interior.key z u)) = run (seeded J v) (start J ρ s Z)) :
    ∫⁻ D, seedsLaw {u | P1663.paths (T (D, glue (K D) z u)) ∈ B} ∂crit k ≤ entryAt k B (seenList k ρ s Z z.2) := by
  let F : Filling → ℝ≥0∞ := fun D =>
    seedsLaw {u | P1663.paths (P564.entryTree 2 D u (P1663.slotMode k (seenList k ρ s Z z.2))) ∈ B}
  have hF : Measurable F := measurable_of_countable _
  refine le_trans ?_ (entryAt_disk _)
  change _ ≤ ∫⁻ D, F D ∂crit k
  conv_rhs => rw [← reroot_crit k s, lintegral_map hF (measurable_of_countable _)]
  refine lintegral_mono_ae ?_
  filter_upwards [exact_disk hk] with D hD
  obtain ⟨rfl, J, hJ, -⟩ := hD
  obtain ⟨θ, hθ, hrun⟩ := run_entry hJ hs
  have hp := reindex_seeds hθ
  have hm : MeasurableSet {u | P1663.paths (P564.entryTree 2 (P800.rerootF D s) u
      (P1663.slotMode D.1 (seenList D.1 ρ s Z z.2))) ∈ B} :=
    ((P564.entryTree_measurable 2).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)) hB
  change _ ≤ seedsLaw _
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  refine measure_mono_ae ?_
  filter_upwards [dense_ae, hp.quasiMeasurePreserving.ae dense_ae] with u hu hu' hh
  obtain ⟨v, hv, hpath⟩ := hT D J rfl hJ u
  have hh : P1663.paths (T (D, glue (K D) z u)) ∈ B := hh
  rw [hK D J hJ, hpath, hrun ρ Z z.2 u v hZ hz hu hu' (fun j => ?_) (fun i hi => ?_) (fun q hq hqK => ?_)] at hh
  · exact hh
  · rw [hv _ (by simp)]; exact glue_target _ j
  · rw [hv _ (by simpa using hi)]; simp [glue]
  · rw [hv _ (by rintro rfl; simp at hq), glue_other _ hqK, put_other _ _ hqK]

/-- **Resampling of the source and the list.** -/
theorem resample_entry (hk : 0 < k) {T : FanInput → S12.PrimaryInput} (hTm : Measurable T) {E : Set ℕ} (hE : E.Nonempty)
    (hT : ∀ a : ℝ, ∃ (ρ s : ℕ) (Z : Set ℕ), s < k ∧ {t | t < k ∧ (t + s) % k ∈ Z} = E ∧
      ∀ (r : ℕ → ℝ) (D : Filling) (J : JoinedDisk D.1 D.2), D.1 = k → joinedDisk D.2 = some J → ∀ u, ∃ v : Seeds,
      (∀ q, q ≠ (0, [], physicalLoopKey (ST1.representative J.sample.1) J.anchor) → v q = glue J.interior.key (a, r) u q) ∧
      P1663.paths (T (D, glue J.interior.key (a, r) u)) = run (seeded J v) (start J ρ s Z)) :
    fanLaw k {x | P1663.paths (T x) ∈ B} ≤ P1663.entryPaths k E B := by
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  let K : Filling → List ℕ := fun D => match joinedDisk D.2 with | none => [] | some J => J.interior.key
  have hK : ∀ D J, joinedDisk D.2 = some J → K D = J.interior.key := fun D J h => by simp only [K, h]
  have hS (D : Filling) : MeasurableSet {u | P1663.paths (T (D, u)) ∈ B} := (hTm.comp (measurable_const.prodMk measurable_id)) hB
  let f : Filling → ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun D z => seedsLaw {u | P1663.paths (T (D, glue (K D) z u)) ∈ B}
  have hf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun D =>
    measurable_measure_prodMk_left (glue_measurable (K D) (hS D))
  have : SFinite (crit k) := by unfold crit; infer_instance
  have hF : Measurable fun z => ∫⁻ D, f D z ∂crit k := hf.lintegral_prod_left'
  calc fanLaw k {x | P1663.paths (T x) ∈ B} ≤ ∫⁻ D, seedsLaw {u | P1663.paths (T (D, u)) ∈ B} ∂crit k := fan_le k _
    _ = ∫⁻ D, ∫⁻ z, f D z ∂(seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)) ∂crit k :=
        lintegral_congr fun D => glue_law (K D) (hS D)
    _ = ∫⁻ z, ∫⁻ D, f D z ∂crit k ∂(seedLaw.prod (Measure.infinitePi fun _ : ℕ => seedLaw)) :=
        lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ a, ∫⁻ r, ∫⁻ D, f D (a, r) ∂crit k ∂(Measure.infinitePi fun _ : ℕ => seedLaw) ∂seedLaw :=
        lintegral_prod _ hF.aemeasurable
    _ ≤ ∫⁻ _a, P1663.entryPaths k E B ∂seedLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod dense_list_ae] with a ha
        obtain ⟨ρ, s, Z, hs, rfl, h⟩ := hT a
        obtain ⟨hm, hl⟩ := seen_law (ρ := ρ) hs hE
        rw [entryPaths_eq hB, ← hl, lintegral_map (entryAt_measurable hB) hm]
        refine lintegral_mono_ae ?_
        filter_upwards [ha] with r hr
        obtain ⟨t, -, ht⟩ := hE
        exact fixed_list hB hk hs ⟨_, ht, Nat.mod_lt _ hk⟩ hr hK (h r)
    _ = P1663.entryPaths k E B := by rw [lintegral_const, measure_univ, mul_one]

end CriticalFK.P1726
