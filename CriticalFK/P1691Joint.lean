import CriticalFK.P956
import CriticalFK.P957
import CriticalFK.P955
import CriticalFK.P657Final

/-! P1691: the tapes of the detached disks are fresh, given the disk itself, the record and the fillings; and the seeds match. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1691
open I01 S48 P657 P842 P656 P956

/-- `P956.joint_law` with the disk itself. -/
theorem joint_disk (w : Window) (hl : SharedListLaw) {k : ℕ} (hk : 0 < k) (hR : P842.RawFactorization k w)
    (hr : Measurable (rootRecord w)) (hf : Measurable (fillings w)) :
    ((fanLaw k).prod tapesLaw).map (fun v => ((v.1.1, recFill w v.1), childTapes w v.1 (rawTapes w v))) =
      ((fanLaw k).map (fun x => (x.1, recFill w x))).prod tapesLaw := by
  obtain ⟨he, hm, hlaw⟩ := hR
  have hrf := recFill_measurable w hr hf
  have hdf : Measurable fun x : FanInput => (x.1, recFill w x) := measurable_fst.prodMk hrf
  have hct := childTapes_measurable w he
  let R := S08.Filling × (Record × (ℕ → S08.Filling))
  have hG : Measurable fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (((q.1.1.1, recE w q.1.1 q.1.2) : R), tapesE w q.1.1 q.1.2 q.2) :=
    (((measurable_of_countable (fun h : History => h.1)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((recE_measurable w hr).comp measurable_fst)).prodMk (tapesE_measurable w)
  have hj : Measurable (fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) :=
    (he.comp measurable_fst).prodMk hm
  have hi : Measurable (fun v : FanInput × Tapes => (exposure w v.1,v.2)) :=
    (he.comp measurable_fst).prodMk measurable_snd
  have h0 : ((fanLaw k).prod tapesLaw).map (fun v => (exposure w v.1,rawTapes w v)) =
      ((fanLaw k).prod tapesLaw).map (fun v => (exposure w v.1,v.2)) := by
    rw [hlaw]
    have := Measure.map_prod_map (fanLaw k) tapesLaw he measurable_id
    rw [Measure.map_id] at this
    exact this
  have h1 := congrArg (Measure.map fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (((q.1.1.1, recE w q.1.1 q.1.2) : R), tapesE w q.1.1 q.1.2 q.2)) h0
  rw [Measure.map_map hG hj, Measure.map_map hG hi] at h1
  have e1 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (((q.1.1.1, recE w q.1.1 q.1.2) : R), tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) =
      fun v => ((v.1.1, recFill w v.1), childTapes w v.1 (rawTapes w v)) := by
    funext v; exact Prod.ext (Prod.ext rfl (recE_eq w v.1)) (tapesE_eq w v.1 _)
  have e2 : ((fun q : (History × (ℝ × (ℕ → ℝ))) × Tapes =>
      (((q.1.1.1, recE w q.1.1 q.1.2) : R), tapesE w q.1.1 q.1.2 q.2)) ∘ fun v : FanInput × Tapes => (exposure w v.1,v.2)) =
      fun v => ((v.1.1, recFill w v.1), childTapes w v.1 v.2) := by
    funext v; exact Prod.ext (Prod.ext rfl (recE_eq w v.1)) (tapesE_eq w v.1 _)
  rw [e1, e2] at h1
  rw [h1]
  have hv : Measurable fun v : FanInput × Tapes => ((v.1.1, recFill w v.1), childTapes w v.1 v.2) :=
    (hdf.comp measurable_fst).prodMk hct
  have : IsProbabilityMeasure ((fanLaw k).map fun x => (x.1, recFill w x)) :=
    (Measure.isProbabilityMeasure_map_iff hdf.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun B C hB hC => ?_).symm
  rw [Measure.map_apply hv (hB.prod hC), Measure.map_apply hdf hB]
  have hS : MeasurableSet {q : S08.Filling × (Seeds × Tapes) | (q.1, recFill w (q.1,q.2.1)) ∈ B ∧
      childTapes w (q.1,q.2.1) q.2.2 ∈ C} := by
    have := (((measurable_fst (α := S08.Filling) (β := Seeds × Tapes)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
        (hv (hB.prod hC))
    exact this
  have hper := P480.crit_per k
  have hassoc := Measure.prodAssoc_prod (μ := P480.crit k) (ν := seedsLaw) (τ := tapesLaw)
  have h3 : ((fanLaw k).prod tapesLaw)
      ((fun v : FanInput × Tapes => ((v.1.1, recFill w v.1), childTapes w v.1 v.2)) ⁻¹' B ×ˢ C) =
      ((P480.crit k).prod (seedsLaw.prod tapesLaw)) {q : S08.Filling × (Seeds × Tapes) |
        (q.1, recFill w (q.1,q.2.1)) ∈ B ∧ childTapes w (q.1,q.2.1) q.2.2 ∈ C} := by
    rw [← hassoc, MeasurableEquiv.map_apply]
    rfl
  have h4 : (fanLaw k) ((fun x => (x.1, recFill w x)) ⁻¹' B) =
      ∫⁻ D, seedsLaw {u | (D, recFill w (D,u)) ∈ B} ∂P480.crit k := by
    change ((P480.crit k).prod seedsLaw) _ = _
    rw [Measure.prod_apply (hdf hB)]
    rfl
  have h5 : Measurable fun D : S08.Filling => seedsLaw {u | (D, recFill w (D,u)) ∈ B} :=
    measurable_measure_prodMk_left (hdf hB)
  rw [h3, h4, Measure.prod_apply hS, ← lintegral_mul_const _ h5]
  refine lintegral_congr_ae (hper.mono fun D hD => ?_)
  exact disk_law w hl he hr hf D (by omega) (B := Prod.mk D ⁻¹' B) (measurable_prodMk_left hB) hC

theorem raw_of {k : ℕ} (hk : 2 ≤ k) {w : Window} (hw : ValidWindow k w) : P842.RawFactorization k w :=
  P955.Gap1_of P804.Gap7_of k hk w hw

/-- Almost surely the seeds match. -/
theorem match_ae {win : Windows} (hwin : WindowGeometry win) {k : ℕ} (hk : 2 ≤ k) {w : Window} (hv : ValidWindow k w) :
    ∀ᵐ v ∂(fanLaw k).prod tapesLaw, BranchSeedMatch win w (output w v) := by
  have h1 := P798.Gap1_of
  have h4 := P958.Gap4_of
  have hc := P804.Gap7_of
  have hraw := raw_of hk hv
  obtain ⟨hn, -⟩ := h1.2 k hk w hv
  obtain ⟨-, -, hdense⟩ := P956.Gap2_of h4 P841.Gap4_of hc win hwin k hk w hv (h1.1 w) hn (P800.Gap3_of k hk w hv) hraw
  have hg : ∀ᵐ x ∂fanLaw k, GoodSeeds x.2 := Measure.quasiMeasurePreserving_snd.ae h4
  have hp : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, v.1.1.1 = k := Measure.quasiMeasurePreserving_fst.ae (fanLaw_per k)
  have hgp : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, GoodSeeds v.1.2 := Measure.quasiMeasurePreserving_fst.ae hg
  have hgr : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, ∀ i, GoodSeeds (rawTapes w v i) := by
    have ht := tapes_good h4
    rw [← raw_law hraw] at ht
    exact ae_of_ae_map hraw.2.1.aemeasurable ht
  filter_upwards [hp,hgp,hgr,hdense] with v hvp hvg hvr hvd
  exact P957.Gap3_of hc win hwin v.1 w v.2 (hvp ▸ hk) (hvp ▸ hv) hvg hvr hvd

end CriticalFK.P1691
