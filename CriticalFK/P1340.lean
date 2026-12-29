import CriticalFK.P1340Root
import CriticalFK.P1340Entry
import CriticalFK.P1311Estimate
import CriticalFK.P1115
import CriticalFK.P506Selectors
import CriticalFK.P1289Plan
import CriticalFK.K20Tapes

/-! P1340: at finite size query zero agrees with every fresh entry, at all times. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1340
open I01 P559 P1289

variable {x : PalmSample} {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ} {m : MosaicMarks}

theorem payload_zero (r : LocalReading c b) (i : ℕ) :
    payloadTree (actualBlockPair c b x P m r).2 i 0 =
      diskFreshTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
        (actualBlockSeeds c b x P m i) P (pairAreaUnit P) := by
  have h0 : ∀ v : ℕ × ℕ, v = (i, 0) → (match v.2 with
      | 0 => diskFreshTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
        (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P)
      | j+1 => diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
        (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P) (diskEntryQuery j)) =
      diskFreshTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
        (actualBlockSeeds c b x P m i) P (pairAreaUnit P) := by
    rintro v rfl; rfl
  exact h0 _ (Nat.unpair_pair i 0)

/-- One marked map: query zero and a fresh entry have equal root increments. -/
theorem fresh_agree (hx : x.2.2.2 = false) (hr : c.Realized x P m) (r : LocalReading c b) (i : ℕ)
    (hf : ((finiteChartCut c x P m).2.1 (some b) i).1 = true) (t : ℝ≥0) :
    PrefixAgree (payloadTree (actualBlockPair c b x P m r).2 i 0)
      ((finiteChartCut c x P m).2.2 (some b) i) t := by
  intro s _
  rw [payload_zero]
  change (signedMode _ (((blockEntry c b x P m i).map (callerMode x.2.1)).getD freshMode)).1 = true at hf
  change _ = rootPath (((blockEntry c b x P m i).map
    (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) s -
      rootPath (((blockEntry c b x P m i).map
        (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) 0
  have move : ∀ F G : S08.Filling, F = G → ∀ u, diskFreshTree F.2 u P (pairAreaUnit P) =
      diskFreshTree G.2 u P (pairAreaUnit P) := by
    rintro F G rfl u; rfl
  cases he : blockEntry c b x P m i with
  | none =>
    have h : diskFreshTree S03.pointDisk (actualBlockSeeds c b x P m i) P (pairAreaUnit P) =
        S12.emptyPrimary := by
      unfold diskFreshTree
      rw [P506.joinedDisk_zero]
    rw [move _ _ (entry_none hr he), h]
    rfl
  | some d =>
    have hd : d.fresh = true := by
      rw [he] at hf
      cases h : d.fresh with
      | true => rfl
      | false => simp [signedMode, callerMode, h] at hf
    obtain ⟨h1, h2, h3, h4⟩ := entry_fresh hx hr he hd
    rw [move _ _ h4]
    refine (fresh_root x.2.1 h2.2 h2.1.1 d.positive P (pairAreaUnit P) _ ?_ s).trans ?_
    · intro J hJ
      exact K20.seeds_disk h3 hJ
    · rw [← h1]
      rfl

/-- The joint reader is measurable; the image law of a map which is not measurable is junk. -/
theorem joint_measurable (hf : I01.FiniteFanRealization) (hr : I01.BlockReadoutBorel)
    (hc : I01.ChartCutBorel) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    {j : ℕ} (hP : 0 < p.scale j) (hj : Measurable (p.finite j)) (hF : F.Borel)
    (c : FiniteChartCode) : Measurable (finiteJointAt p F c j) := by
  have hstage : Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) :=
    (hj.comp measurable_fst).prodMk measurable_snd
  have hprimary : Measurable (fun z : Ω × MosaicMarks =>
      finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) :=
    (finitePrimary_measurable hf hP).comp (hj.comp measurable_fst)
  have hblock (b : Fin c.blocks) : Measurable (fun z : Ω × MosaicMarks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) := by
    convert (hr.2 c b (p.scale j) (F j c b) (hF j c b)).comp hstage using 1
    funext z
    rfl
  have hcut : Measurable (fun z : Ω × MosaicMarks =>
      finiteChartCut c (p.finite j z.1) (p.scale j) z.2) := by
    convert (hc c (p.scale j)).comp hstage using 1
    funext z
    rfl
  unfold finiteJointAt
  exact hprimary.prodMk ((Measurable.of_eval hblock).prodMk hcut)

/-- **P1289.Gap2.** -/
theorem Gap2_of : CriticalFK.P1289.Gap2 := by
  intro hf hr hc Ω _ p F hp hF c _ b bound n j
  have hset : MeasurableSet {x : BlockJoint c |
      freshCompatible c b n x → jointPrefix c b n x = true} := by
    have h := (measurableSet_freshCompatible c b n).compl.union
      ((TestReaders_of c b n).2 (measurableSet_singleton true))
    convert h using 1
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff,
      imp_iff_not_or]
  unfold normalized
  split_ifs with h0
  · refine (ae_dirac_iff hset).2 fun hq => ?_
    simp only [jointPrefix, decide_eq_true_eq]
    intro s _
    rfl
  apply Measure.ae_smul_measure
  change ∀ᵐ x ∂(finiteChartMeasure p c bound j).map (finiteJointAt p F c j), _
  obtain ⟨hP, hj, hl⟩ := hp.1.2.1 j
  refine (ae_map_iff (joint_measurable hf hr hc p F hP hj hF c).aemeasurable hset).2 ?_
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    have h := P1311.start_bit (p.scale j)
    rw [← hl] at h
    exact ae_of_ae_map hj.aemeasurable h
  have hbit' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (p.finite j z.1).2.2.2 = false :=
    Measure.quasiMeasurePreserving_fst.ae hbit
  have hev : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    ae_restrict_mem (P1115.event_measurable p c bound j hj)
  filter_upwards [ae_restrict_of_ae hbit', hev] with z h1 h2 hq
  obtain ⟨hq0, hq1⟩ := hq
  simp only [jointPrefix, decide_eq_true_eq]
  rw [hq0]
  exact fresh_agree h1 h2.2 (F j c b) _ hq1 _

#print axioms Gap2_of
end CriticalFK.P1340
