import CriticalFK.P1227Core

/-! P1227: the noise world of a fan: the record of the root is independent of the worlds of the children. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 S07 P908 P909 P652

/-! Almost every path is fine: said with a Borel set. -/

def FineSet : Set CornerPath :=
  {v | ∀ (a : Bool) (n : ℕ), 0 ≤ sidePath v (if a then .left else .right) (TopologicalSpace.denseSeq ℝ≥0 n)} ∩ P660.RankSet ∩ {v | v.1 < ⊤}

theorem measurableSet_fineSet : MeasurableSet FineSet := by
  have h1 : MeasurableSet {v : CornerPath | ∀ (a : Bool) (n : ℕ), 0 ≤ sidePath v (if a then .left else .right) (TopologicalSpace.denseSeq ℝ≥0 n)} := by
    simp only [ofPred_forall]
    exact .iInter fun a => .iInter fun n => measurableSet_le measurable_const (P142.measurable_side _ _)
  exact (h1.inter P660.measurableSet_rankSet).inter (measurableSet_lt measurable_fst measurable_const)

theorem fine_of {v : CornerPath} (h : v ∈ FineSet) : Fine v := by
  have h0 : ∀ a t, 0 ≤ sidePath v a t := by
    intro a t
    by_contra! hlt
    have h1 : ContinuousWithinAt (sidePath v a) (Ioi t) t := (P142.cadlag_side v a).isRightContinuous t
    have h2 : ∀ᶠ r in 𝓝[>] t, sidePath v a r < 0 := h1.tendsto.eventually_lt_const hlt
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
    have h3 := hsub hn
    cases a
    · exact absurd (h.1.1 true n) (not_le.2 h3)
    · exact absurd (h.1.1 false n) (not_le.2 h3)
  refine ⟨⟨h0, fun n j hj a => ?_⟩, h.1.2, h.2⟩
  have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
  have : (𝓝[<] j.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hJ.1⟩
  refine ge_of_tendsto ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim j.1) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact h0 a r⟩ ⟨s, hs, rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem fine_ae (hT : IsDiskTree T) : ∀ᵐ ω ∂T.law, T.path ω ∈ FineSet := by
  have h1 := P660.rankSet_ae
  rw [← (P488.path_law hT).map_eq] at h1
  filter_upwards [P660.goodStep_ae hT, ae_of_ae_map hT.2.2.1.aemeasurable h1] with ω h2 h3
  exact ⟨⟨fun a n => h2.2.1.1 _ _, h3⟩, h2.1.2.2.1.1.2.1⟩

/-! The root of a world. -/

variable (T) (f : (LoopDisk × ℝ) → unitInterval → Ω) (w : Option (ℝ × ℝ))

/-- The sample at the root. -/
def rootSample (b : Base) : Ω := f (b.1.1, b.1.2.2 (lead (startRim w).lo (startRim w).hi b.1.2.2)) b.2

theorem node_root (q : World × (ℕ → ℕ → ℝ)) : (fan T f w).node q.1 [] = rootSample f w (sort q).1 := by
  obtain ⟨h0, h1, h2⟩ := start_simple w
  have e : ownC (toCoord (startRim w)) (aim (toCoord (startRim w)) q.1.1.2) =
      q.1.1.2 [] (lead (startRim w).lo (startRim w).hi (fun k => q.1.1.2 [] (k + 1)) + 1) := by
    have h3 : ∀ p, ownC (toCoord (startRim w)) p = p := fun p => by
      change (p - (startRim w).origin) * (startRim w).rate = p; rw [h1, h2]; ring
    rw [h3]
    unfold aim lead
    rw [sInf_eq]
    change q.1.1.2 (startRim w).birth _ = _
    rw [h0]
    have h4 : P652.Elig (toCoord (startRim w)) q.1.1.2 = fun n => q.1.1.2 [] (n + 1) ∈ Ioo (startRim w).lo (startRim w).hi := by
      funext n; change (q.1.1.2 (startRim w).birth _ ∈ _) = _; rw [h0]; rfl
    rw [h4]
  change f (q.1.1.1, ownC (toCoord (startRim w)) (aim (toCoord (startRim w)) q.1.1.2)) (q.1.2 []) = _
  rw [e]; rfl

/-- Record of the root and worlds of the children, from the noise of the world and spare lists. -/
def read (q : World × (ℕ → ℕ → ℝ)) : LimitRich × (ℕ → World) :=
  tell T w ((parts T ((fan T f w).node q.1 []), (sort q).1.1.2), (sort q).2)

theorem lead_hat {lo hi u : ℝ} (hu : u ∈ Ioo lo hi) (x : ℕ → ℝ) :
    lead lo hi (hat lo hi u x) = lead lo hi x := by
  have e : hat lo hi u x (lead lo hi x) = u := Function.update_self _ _ _
  have hn : {n | hat lo hi u x n ∈ Ioo lo hi}.Nonempty := ⟨lead lo hi x, by rw [mem_ofPred_eq, e]; exact hu⟩
  refine le_antisymm (Nat.sInf_le (by rw [mem_ofPred_eq, e]; exact hu)) (le_csInf hn fun k hk => not_lt.1 fun hlt => ?_)
  have h3 : x k ∈ Ioo lo hi := by
    have : hat lo hi u x k = x k := Function.update_of_ne hlt.ne _ _
    rw [← this]; exact hk
  exact Nat.notMem_of_lt_sInf hlt h3

variable {T f}

/-- **The root and its children.** -/
theorem read_law (hT : IsDiskTree T) (hF : TargetFree T) (hw : ∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1)
    (hf : Measurable (Function.uncurry f)) (ha : ∀ q s, ask T (f q s) = q) {κ : Kernel (LoopDisk × ℝ) Ω} (hR : IsRedraw T κ)
    (hκ : ∀ q, κ q = volume.map (f q)) :
    ∃ ν : Measure LimitRich, IsProbabilityMeasure ν ∧ MeasurePreserving (read T f w) (worldLaw.prod (many ℕ listLaw)) (ν.prod (many ℕ worldLaw)) := by
  have := hT.1
  have := P660.unit_prob hT
  obtain ⟨h0, h1, h2⟩ := window_start hw
  set lo := (startRim w).lo with hlo
  set hi := (startRim w).hi with hhi
  have := aim_prob h0 h1 h2
  have := rootLaw_prob hT hf h0 h1 h2
  have hP := parts_law hT hF hf hR hκ h0 h1 h2
  have pμ : IsProbabilityMeasure ((rootLaw f lo hi).map T.path) := (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 inferInstance
  have pR : IsProbabilityMeasure restLaw := by unfold restLaw; infer_instance
  have hμ : ∀ᵐ v ∂(rootLaw f lo hi).map T.path, Fine v ∧ Board (kid w v) lo hi (sidePath v .left 0) := by
    have m1 : MeasurableSet (FineSet : Set CornerPath) := measurableSet_fineSet
    have h3 : ∀ᵐ v ∂(rootLaw f lo hi).map T.path, v ∈ FineSet :=
      (ae_map_iff hT.2.2.1.aemeasurable m1).2 ((root_ac hT hF hf hR hκ h0 h1 h2).ae_le (fine_ae hT))
    exact h3.mono fun v hv => ⟨fine_of hv, kid_board (fine_of hv) hw⟩
  obtain ⟨ν, hν, hmain⟩ := tell_law w hT hμ
  refine ⟨ν, hν, ?_⟩
  have hfm : Measurable fun q : (LoopDisk × ℝ) × unitInterval => f q.1 q.2 := hf
  have mlead : Measurable fun b : Base => b.1.2.2 (lead lo hi b.1.2.2) :=
    P564.measurable_varying (f := fun (b : Base) n => b.1.2.2 n) (fun n => by fun_prop) ((measurable_lead lo hi).comp (by fun_prop))
  have mroot : Measurable (rootSample f w) := hfm.comp (((show Measurable fun b : Base => b.1.1 by fun_prop).prodMk mlead).prodMk (by fun_prop))
  have pA : IsProbabilityMeasure (apartLaw lo hi) := by unfold apartLaw; infer_instance
  have k0 : MeasurePreserving (fun q : Apart => (parts T (f q.1.1 q.1.2), q.2)) (apartLaw lo hi)
      ((((rootLaw f lo hi).map T.path).prod (many ℕ T.law)).prod (I01.seedLaw.prod listLaw)) :=
    (hP.comp (hfm.measurePreserving ((unitLaw.prod (aimLaw lo hi)).prod volume))).prod (MeasurePreserving.id (I01.seedLaw.prod listLaw))
  have k1 : MeasurePreserving (fun q : Apart × Rest => ((parts T (f q.1.1.1 q.1.1.2), q.1.2), q.2)) ((apartLaw lo hi).prod restLaw)
      ((((rootLaw f lo hi).map T.path).prod (many ℕ T.law)).prod (I01.seedLaw.prod listLaw) |>.prod restLaw) :=
    k0.prod (MeasurePreserving.id restLaw)
  have k2 := hmain.comp k1
  have mbig : Measurable fun q : Base × Rest => tell T w ((parts T (rootSample f w q.1), q.1.1.2), q.2) :=
    (measurable_tell w hT).comp ((((measurable_parts hT).comp (mroot.comp measurable_fst)).prodMk (by fun_prop)).prodMk measurable_snd)
  have hJ : MeasurePreserving (fun q : Apart × Rest => (join lo hi q.1, q.2)) ((apartLaw lo hi).prod restLaw) (baseLaw.prod restLaw) :=
    (join_law h0 h1 h2).prod (MeasurePreserving.id _)
  have k3 : MeasurePreserving (fun q : Base × Rest => tell T w ((parts T (rootSample f w q.1), q.1.1.2), q.2)) (baseLaw.prod restLaw) (ν.prod (many ℕ worldLaw)) := by
    refine of_comp hJ mbig (preserving_congr k2 (mbig.comp hJ.measurable) ?_)
    have g1 : ∀ᵐ u ∂aimLaw lo hi, u ∈ Ioo lo hi := by
      unfold aimLaw
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
    have g2 : ∀ᵐ q ∂(apartLaw lo hi).prod restLaw, q.1.1.1.2 ∈ Ioo lo hi :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae g1)))
    filter_upwards [g2] with q h3
    have e1 : rootSample f w (join lo hi q.1) = f q.1.1.1 q.1.1.2 := by
      change f (q.1.1.1.1, hat lo hi q.1.1.1.2 q.1.2.2 (lead lo hi (hat lo hi q.1.1.1.2 q.1.2.2))) q.1.1.2 = _
      rw [lead_hat h3]
      unfold hat; rw [Function.update_self]
    have e2 : sidePath (T.path (f q.1.1.1 q.1.1.2)) .left 0 = q.1.1.1.2 := congrArg Prod.snd (ha _ _)
    change tell T w ((parts T (f q.1.1.1 q.1.1.2), (q.1.2.1, hat lo hi (sidePath (T.path (f q.1.1.1 q.1.1.2)) .left 0) q.1.2.2)), q.2) =
      tell T w ((parts T (rootSample f w (join lo hi q.1)), (q.1.2.1, hat lo hi q.1.1.1.2 q.1.2.2)), q.2)
    rw [e1, e2]
  convert k3.comp sort_law using 1
  funext q
  change tell T w _ = tell T w _
  rw [node_root]

end CriticalFK.P1227
#print axioms CriticalFK.P1227.read_law
