import CriticalFK.P551Topology
import CriticalFK.I01DefsChartCuts

/-! P967: every coordinate of a node of a continuation tree except its path lies in one
fixed compact set, as soon as all seeds lie in the unit interval. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- The path of a node; an absent node has the constant path of a point disk. -/
def restPath : S12.SidePath := GMCTilings.stepPath 0 fun _ => 0
def nodePath : Unit ⊕ S12.PrimaryNode → S12.SidePath :=
  Sum.elim (fun _ => restPath) fun v => v.2.2.2.2.2.2.1

def labelSet : Set (Unit ⊕ ℝ) := range Sum.inl ∪ Sum.inr '' Icc 0 1
def orderSet : Set (Unit ⊕ ℕ) := range Sum.inl ∪ Sum.inr '' {0,1}

theorem labelSet_compact : IsCompact labelSet :=
  (isCompact_range continuous_inl).union (isCompact_Icc.image continuous_inr)
theorem orderSet_compact : IsCompact orderSet :=
  (isCompact_range continuous_inl).union ((toFinite _).isCompact.image continuous_inr)

/-- Nodes at the address `a` with all bounded coordinates and a path in `S`. -/
def nodeBox (a : S12.Address) (S : Set S12.SidePath) : Set S12.PrimaryNode :=
  {Encodable.encode a} ×ˢ (univ : Set Bool) ×ˢ (univ : Set Bool) ×ˢ Icc (0:ℝ) 1 ×ˢ
    (univ : Set ℝ≥0∞) ×ˢ (univ : Set ℝ≥0∞) ×ˢ S ×ˢ
      (univ.pi fun _ : ℕ => labelSet) ×ˢ (univ.pi fun _ : ℕ => orderSet)

def nodeSet (a : S12.Address) (S : Set S12.SidePath) : Set (Unit ⊕ S12.PrimaryNode) :=
  range Sum.inl ∪ Sum.inr '' nodeBox a S

theorem nodeSet_compact (a : S12.Address) {S : Set S12.SidePath} (hS : IsCompact S) :
    IsCompact (nodeSet a S) := by
  refine (isCompact_range continuous_inl).union (IsCompact.image ?_ continuous_inr)
  exact isCompact_singleton.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod
    (isCompact_univ.prod (isCompact_univ.prod (hS.prod
      ((isCompact_univ_pi fun _ => labelSet_compact).prod
        (isCompact_univ_pi fun _ => orderSet_compact))))))))

def Good (u : Seeds) : Prop := ∀ k, u k ∈ Icc (0:ℝ) 1

theorem boundary_length {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    D.boundary.length ≤ D.filling.1 := by
  unfold EmbeddedDisk.boundary
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem callerNode_mem {k : ℕ} (x : FiniteSample k) (hx : Good x.2)
    (c : FanCaller (ST1.representative x.1.1)) (a : S12.Address) (P unit : ℝ)
    {S : Set S12.SidePath} (hS : callerPath x c P ∈ S) :
    callerNode x c (Encodable.encode a) P unit ∈ nodeBox a S := by
  refine ⟨rfl, mem_univ _, mem_univ _, ?_, mem_univ _, mem_univ _, hS, ?_, ?_⟩
  · dsimp only [callerNode]
    split
    · exact hx _
    · exact ⟨le_rfl, zero_le_one⟩
  · intro j _
    dsimp only [callerNode]
    cases c.targetAt x j with
    | none => exact Or.inl ⟨(), rfl⟩
    | some s =>
      refine Or.inr ⟨_, ⟨by positivity, ?_⟩, rfl⟩
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (List.idxOf_le_length).trans (boundary_length c.disk)
  · intro j _
    dsimp only [callerNode]
    cases c.targetAt x j.unpair.1 with
    | none => exact Or.inl ⟨(), rfl⟩
    | some s =>
      cases c.targetAt x j.unpair.2 with
      | none => exact Or.inl ⟨(), rfl⟩
      | some t =>
        refine Or.inr ⟨_, ?_, rfl⟩
        split <;> simp

/-- The shape of all trees of the interpreter: absent nodes and nodes of callers. -/
theorem tree_mem {k : ℕ} (x : FiniteSample k) (hx : Good x.2)
    (f : S12.Address → Option (FanCaller (ST1.representative x.1.1))) (P unit : ℝ)
    (a : S12.Address) {S : Set S12.SidePath} (T : S12.PrimaryInput)
    (hT : T a = match f a with
      | none => .inl ()
      | some c => .inr (callerNode x c (Encodable.encode a) P unit))
    (hS : nodePath (T a) ∈ S) : T a ∈ nodeSet a S := by
  rw [hT] at hS ⊢
  cases h : f a with
  | none => exact Or.inl ⟨(), rfl⟩
  | some c =>
    rw [h] at hS
    exact Or.inr ⟨_, callerNode_mem x hx c a P unit hS, rfl⟩

theorem freshTree_mem {p : ℕ} (D : S03.Disk p) (u : Seeds) (hu : Good u) (P unit : ℝ)
    (a : S12.Address) {S : Set S12.SidePath} (hS : nodePath (diskFreshTree D u P unit a) ∈ S) :
    diskFreshTree D u P unit a ∈ nodeSet a S := by
  cases h : joinedDisk D with
  | none =>
    refine Or.inl ⟨(), ?_⟩
    simp only [diskFreshTree, h, S12.emptyPrimary]
  | some J =>
    refine tree_mem (J.sample,u) hu
      (descendCaller (J.sample,u) (freshCaller (J.sample,u) J.interior true)) P unit a _ ?_ hS
    simp only [diskFreshTree, h]
    cases descendCaller (J.sample,u) (freshCaller (J.sample,u) J.interior true) a <;> rfl

theorem queryTree_mem {p : ℕ} (D : S03.Disk p) (u : Seeds) (hu : Good u) (P unit : ℝ)
    (q : DiskEntry) (a : S12.Address) {S : Set S12.SidePath}
    (hS : nodePath (diskQueryTree D u P unit q a) ∈ S) :
    diskQueryTree D u P unit q a ∈ nodeSet a S := by
  cases h : joinedDisk D with
  | none =>
    refine Or.inl ⟨(), ?_⟩
    simp only [diskQueryTree, h, S12.emptyPrimary]
  | some J =>
    refine tree_mem (J.sample,u) hu
      (descendCaller (J.sample,u) (diskQueryCaller J u q)) P unit a _ ?_ hS
    simp only [diskQueryTree, h]
    cases descendCaller (J.sample,u) (diskQueryCaller J u q) a <;> rfl

theorem callerTree_mem {k : ℕ} (x : FiniteSample k) (hx : Good x.2)
    (c : FanCaller (ST1.representative x.1.1)) (P unit : ℝ) (a : S12.Address)
    {S : Set S12.SidePath} (hS : nodePath (callerTree x c P unit a) ∈ S) :
    callerTree x c P unit a ∈ nodeSet a S := by
  refine tree_mem x hx (descendCaller x c) P unit a _ ?_ hS
  unfold callerTree
  cases descendCaller x c a <;> rfl

theorem finitePrimary_mem (x : PalmSample) (hx : Good x.2.1.2) (P unit : ℝ) (a : S12.Address)
    {S : Set S12.SidePath} (hS : nodePath (finitePrimary x P unit a) ∈ S) :
    finitePrimary x P unit a ∈ nodeSet a S := by
  refine tree_mem x.2.1 hx (finiteCaller x) P unit a _ ?_ hS
  unfold finitePrimary
  cases finiteCaller x a <;> rfl

/-- The trees with number `k` of one disk: `0` the fresh one, `j+1` the query `j`. -/
def diskTree (D : S08.Filling) (u : Seeds) (P unit : ℝ) (k : ℕ) : S12.PrimaryInput :=
  match k with
  | 0 => diskFreshTree D.2 u P unit
  | j+1 => diskQueryTree D.2 u P unit (diskEntryQuery j)

theorem diskTree_mem (D : S08.Filling) (u : Seeds) (hu : Good u) (P unit : ℝ) (k : ℕ)
    (a : S12.Address) {S : Set S12.SidePath} (hS : nodePath (diskTree D u P unit k a) ∈ S) :
    diskTree D u P unit k a ∈ nodeSet a S := by
  cases k with
  | zero => exact freshTree_mem D.2 u hu P unit a hS
  | succ j => exact queryTree_mem D.2 u hu P unit _ a hS

theorem payload_tree {c : FiniteChartCode} {b : Fin c.blocks} (a : BlockAtom c b)
    (u : BlockSeeds) (P : ℝ) (r : LocalReading c b) (q : ℕ) :
    (blockPayload a u P r).2 q =
      diskTree (blockDiskAt a q.unpair.1).1 (u q.unpair.1) P (pairAreaUnit P) q.unpair.2 := by
  unfold blockPayload diskTree
  dsimp only
  cases q.unpair.2 <;> rfl

theorem nodePath_continuous : Continuous nodePath := by
  unfold nodePath
  refine continuous_const.sumElim ?_
  fun_prop

theorem seedsLaw_good : ∀ᵐ u ∂seedsLaw, Good u := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  refine ae_all_iff.2 fun k => ?_
  have h : ∀ᵐ t ∂seedLaw, t ∈ Icc (0:ℝ) 1 := by
    unfold seedLaw
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht using ⟨ht.1, ht.2.le⟩
  exact (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) k).quasiMeasurePreserving.ae h

end CriticalFK.P967
