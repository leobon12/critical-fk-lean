import CriticalFK.P873Node

/-! P873: `P537.Gap2` from the convergence of one node, its only hypothesis. One schedule is fine on the WHOLE sphere and has a
reserve in any given open set, so the other two pieces of P537 and both parts of 7.6 follow as well. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

theorem fineRing_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ δ : ℝ, 0 < δ → FineRing p ω δ := by
  filter_upwards [P872.Gap2_of Ω p hp] with ω h δ hδ
  obtain ⟨C, h1, h1', h2, h3⟩ := h δ hδ
  exact ⟨C, h1, h1', h2, fun u hu => (h3 u hu).mono fun j hj => hj.2,
    fun u hu => (h3 u hu).mono fun j hj => hj.1⟩

/-- The contract at one sample, ring and caller charts. -/
theorem supply_ae (g1 : P872.Gap1) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, Sample p ω ∧ (∀ δ : ℝ, 0 < δ → FineRing p ω δ) ∧
      ∀ δ : ℝ, 0 < δ → ∀ a, Present p ω a → ∀ (I : Finset ℕ) n, Follows p ω n a →
        FineChart p ω δ n a I := by
  have hlab := P872.labels_of_marked hp
  have hexp := P872.mesh_of_marked hp
  obtain ⟨hP, hfin, hD, -, hmesh, -, hcell, -, -, hfill, -⟩ := hp.1
  have hmesh' : ∀ᵐ ω ∂p.law, S12.UniformCellMeshExact ((primaryExperiment p).cell ω)
    ((primaryExperiment p).remaining ω) := hmesh
  have hD1 := hD.2.2.1
  have hD2 := hD.2.2.2.2.1
  filter_upwards [P872.finite_ae hp.1 P872.palm_ae, g1 Ω p hp, fineRing_ae hp, hmesh', hcell,
    hlab, hexp, hfill, ae_all_iff.mpr hp.2, hD1, hD2, early_ae (requests_of_marked hp)]
    with ω h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hP0 : ∀ j, 0 < p.scale j := fun j => (hfin j).1
  have hlife : ∀ a v, (p.limit ω).tree a = .inr v → 0 < v.2.2.2.2.1 := by
    intro a v hv
    obtain ⟨-, t, -, ht, -⟩ := h8.2.1 a 1 one_pos v hv
    exact pos_of_gt ht
  have hS : Sample p ω := by
    refine ⟨hP, hP0, h1, hlife, h11.1, h12.1, h6.2, h6.1, fun ε hε => ?_, fun a => (h7 a).2.2.2, h9,
      fun h => ?_⟩
    · obtain ⟨A, hA⟩ := h5 ε hε
      exact ⟨A, fun a haA ha => hA a ⟨haA, ha⟩⟩
    · filter_upwards [h10 h] with m hm ha i hi
      exact ⟨(hm ha i hi).1, (hm ha i hi).2.1⟩
  refine ⟨hS, h4, fun δ hδ a ha I n hn => ?_⟩
  obtain ⟨v, hv⟩ := ha
  exact fineChart_of hP (fun j => keyedSteps _)
    (fun j P u n b K pos T h => P872.Gap4_of _ P u n b K pos T (h1 j).2 h)
    (chartFine_of hP h6.2 h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1) ⟨v, hv⟩
    (node_limit hv (h7 a).2.2.2).2 I
    (fun t s ht htv hs => nodeCuts_of hS h13 (fun a v hv t s => h3 a v hv t s) hv I ht (htv v hv) hs)
    hδ hn

/-- **The target.** -/
theorem Gap2_of_node (g1 : P872.Gap1) : P537.Gap2 := by
  intro Ω _ p hp
  filter_upwards [supply_ae g1 hp] with ω ⟨h1, h2, h3⟩
  exact patching_of h1 h2 h3

/-- The local charts, on the whole sphere. -/
theorem P537_Gap1_of_node (g1 : P872.Gap1) : P537.Gap1 := by
  intro Ω _ p hp
  filter_upwards [supply_ae g1 hp] with ω ⟨h1, h2, h3⟩ δ hδ x
  exact ⟨univ, isOpen_univ, mem_univ x, (fine_reserve h1 h2 h3 hδ isOpen_univ univ_nonempty).mono
    fun _ _ h => h.1⟩

/-- The reserve. -/
theorem P537_Gap3_of_node (g1 : P872.Gap1) : P537.Gap3 := by
  intro Ω _ p hp
  filter_upwards [supply_ae g1 hp] with ω ⟨h1, h2, h3⟩ U hU hne
  exact (fine_reserve h1 h2 h3 one_pos hU hne).mono fun _ _ h => h.2

/-- Both targets of P537. -/
theorem L7_6_of_node (g1 : P872.Gap1) :
    I01.L7_6_retention_actual ∧ I01.L7_6_reservoir_actual :=
  ⟨P537.L7_6_retention_actual_plan (P537_Gap1_of_node g1) (Gap2_of_node g1),
    P537.L7_6_reservoir_actual_plan (P537_Gap1_of_node g1) (Gap2_of_node g1)
      (P537_Gap3_of_node g1)⟩

end CriticalFK.P873
