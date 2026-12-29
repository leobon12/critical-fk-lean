import CriticalFK.P1629Reserve
import CriticalFK.P873Final
import CriticalFK.P1160Conv
import CriticalFK.P550Support

/-! P1629: Lemma 7.6 for the maps with exactly n edges. The proofs for random size (P872, P873, P1153) read the law
only through "the Palm weight is positive", which holds for `exactPalmLaw` too. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01 P873

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {n : ℕ → ℕ}

theorem unit_scale (hp : IsUnitPrimaryExtraction n p) : Tendsto p.scale atTop atTop := by
  have hB : Tendsto (fun n : ℕ => unitScale n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  rw [hp.2.1]; exact hB.comp hp.1

theorem unit_scale_pos (hp : IsUnitPrimaryExtraction n p) (j : ℕ) : 0 < p.scale j := by
  rw [hp.2.1]; exact unitScale_pos _

/-- Almost every sample has a central cut and a blue boundary. -/
theorem unit_cut (hp : IsUnitPrimaryExtraction n p) : ∀ᵐ ω ∂p.law, ∀ j,
    (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω) := by
  refine ae_all_iff.2 fun j => ?_
  have h := P1160.exact_weight (n j) (p.scale j)
  rw [← (hp.2.2.1 j).2] at h
  filter_upwards [ae_of_ae_map (hp.2.2.1 j).1.aemeasurable h] with ω hω
  obtain ⟨h1, h2, -⟩ := P659.weight_support hω
  exact ⟨P505.embeddedCut_exists (P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of) _ h1, h2⟩

/-- `Room` for random size. -/
theorem room_marked (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Room p ω := by
  obtain ⟨-, -, hD, -, -, -, hcell, hlab, -, hfill, hreq, -⟩ := hp.1
  filter_upwards [hcell, hlab, hfill, hreq, hD.2.2.1, hD.2.2.2.2.1] with ω h1 h2 h3 h4 h5 h6
  refine ⟨h6.1, h5.1, fun a i ha hv => ?_, h1.1, fun a => (h2 a).2.2.2, h3⟩
  obtain ⟨f, ε, ε', r, r', t, η, -, k1, -, -, k2⟩ := h4 a i ha hv
  exact ⟨f, ε', r', k1, k2.mono fun j ⟨_, s, e, c, _, q1, _, _, q2, q3⟩ => ⟨s, e, c, q1, q2, q3⟩⟩

/-- `Room` for exactly n edges. -/
theorem room_unit (hp : IsUnitPrimaryExtraction n p) : ∀ᵐ ω ∂p.law, Room p ω := by
  obtain ⟨-, -, -, hD, -, -, -, hcell, hlab, -, hfill, hreq, -⟩ := hp
  filter_upwards [hcell, hlab, hfill, hreq, hD.2.2.1, hD.2.2.2.2.1] with ω h1 h2 h3 h4 h5 h6
  refine ⟨h6.1, h5.1, fun a i ha hv => ?_, h1.1, fun a => (h2 a).2.2.2, h3⟩
  obtain ⟨f, ε, ε', r, r', t, η, -, k1, -, -, k2⟩ := h4 a i ha hv
  exact ⟨f, ε', r', k1, k2.mono fun j ⟨_, s, e, c, _, q1, _, _, q2, q3⟩ => ⟨s, e, c, q1, q2, q3⟩⟩

/-- `P873.supply_ae` for exactly n edges. -/
theorem unit_supply (hp : IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, Sample p ω ∧ (∀ δ : ℝ, 0 < δ → FineRing p ω δ) ∧
      ∀ δ : ℝ, 0 < δ → ∀ a, Present p ω a → ∀ (I : Finset ℕ) n, Follows p ω n a → FineChart p ω δ n a I := by
  have hP := unit_scale hp
  have hP0 := unit_scale_pos hp
  have hcut := unit_cut hp
  obtain ⟨-, -, -, hD, -, hmesh, -, hcell, hlab, hexp, hfill, hreq, -⟩ := hp
  have hmesh' : ∀ᵐ ω ∂p.law, S12.UniformCellMeshExact ((primaryExperiment p).cell ω)
    ((primaryExperiment p).remaining ω) := hmesh
  filter_upwards [hcut, hmesh', hcell, hlab, hexp, hfill, ae_all_iff.mpr hm, hD.2.2.1, hD.2.2.2.2.1,
    hreq, early_ae hreq] with ω h1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hlife : ∀ a v, (p.limit ω).tree a = .inr v → 0 < v.2.2.2.2.1 := by
    intro a v hv
    obtain ⟨-, t, -, ht, -⟩ := h8.2.1 a 1 one_pos v hv
    exact pos_of_gt ht
  have hnode := fun a => (h7 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := h11
  have hblue := P872.blue_limit hP (fun j => (h1 j).1) hr (hnode [])
  have hS : Sample p ω := by
    refine ⟨hP, hP0, h1, hlife, ⟨root, hr⟩, h12.1, h6.2, h6.1, fun ε hε => ?_, hnode, h9, fun h => ?_⟩
    · obtain ⟨A, hA⟩ := h5 ε hε
      exact ⟨A, fun a haA ha => hA a ⟨haA, ha⟩⟩
    · filter_upwards [h10 h] with m hm ha i hi
      exact ⟨(hm ha i hi).1, (hm ha i hi).2.1⟩
  refine ⟨hS, fun δ hδ => ?_, fun δ hδ a ha I n hn => ?_⟩
  · obtain ⟨C, c1, c1', c2, c3⟩ := P872.ring_chart hP (fun j => (h1 j).1) hL hblue h8.2.2.1 hδ
    exact ⟨C, c1, c1', c2, fun u hu => (c3 u hu).mono fun j hj => hj.2, fun u hu => (c3 u hu).mono fun j hj => hj.1⟩
  · obtain ⟨v, hv⟩ := ha
    exact fineChart_of hP (fun j => keyedSteps _)
      (fun j P u n b K pos T h => P872.Gap4_of _ P u n b K pos T (h1 j).2 h)
      (chartFine_of hP h6.2 h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1) ⟨v, hv⟩
      (P874.node_limit hv (hnode a)).2 I
      (fun t s ht htv hs => nodeCuts_of hS h14 (fun a v hv t s ht htv hs =>
        P1153.stabilize hP hnode h8.2.2.2.1 hL hblue (P1153.requested hnode h13) hv
          (h8.2.1 a 1 one_pos v hv).1 ht htv hs) hv I ht (htv v hv) hs)
      hδ hn

/-- **Lemma 7.6, retention, for exactly n edges.** -/
theorem unit_retention (hp : IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) : ∀ᵐ ω ∂p.law, P550.RetentionSupport p b ω := by
  obtain ⟨δ, hδ, hmar⟩ := P537.exists_margin hb
  filter_upwards [unit_supply hp hm] with ω ⟨h1, h2, h3⟩
  obtain ⟨h, A, hA, hpos, hs⟩ := fine_reserve h1 h2 h3 hδ isOpen_univ univ_nonempty
  refine ⟨h, A, hA, hpos, fun m hmA => ?_⟩
  obtain ⟨ha, hs, -⟩ := hs m hmA
  obtain ⟨hc, hcf⟩ := (hs.mono (subset_univ _)).complete hb hmar
  refine ⟨ha, hc, P537.limitProtectionCovered_of_complete p b ω h m ha hc, ?_⟩
  filter_upwards [ha, hcf] with j hj hjc
  exact ⟨hjc, P537.finiteProtectionCovered_of_complete p b j ω h m hj hjc⟩

#print axioms unit_retention
end CriticalFK.P1629
