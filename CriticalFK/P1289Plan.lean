import CriticalFK.P1289PlanDefs

/-! Three independent obligations. The finite and test readers, fresh-support transfer and
final coupling assembly are proved. The former Gap4 (conflicting sources) is dropped:
`P559.Gap1` tests compatible queries only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1289
open I01 P559

/-- Normalize the finite
weak limit, using convergence of total masses and its nonzero limit. Adjoin
the Boolean, extract a tight subsequence, and represent it by Skorokhod.
Use P186.tight_of_tendsto and P163.couple_observations, with the ACTUAL
product/J1 topology (P551Topology is a guide, not a Polish-space proof).
No source, route, or prefix-support assertion belongs to this obligation. -/
def Gap1 : Prop :=
  ∀ c : FiniteChartCode, ∀ (μ : ℕ → Measure (BlockJoint c)) (ν : Measure (BlockJoint c))
    (B : BlockJoint c → Bool), S03.WeakLimit μ ν → Measurable B → ν ≠ 0 →
    ∀ ι : ℕ → ℕ, StrictMono ι → ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ η : Measure (BlockJoint c × Bool),
        MarkedLimit (emptyJoint c) B μ ν (ι ∘ κ) η ∧
        MarkedRepresentation (emptyJoint c) B μ (ι ∘ κ) η

/-- Localize an
actual fresh block entry to joinedDisk and transport localizedDiskSeeds.
The source, target pool and root length increments agree with query zero;
the outside sign bits do not enter callerPath. Use I01DefsDiskQueries,
I01DefsFan and I01DefsChartCuts, and FiniteReaders_of for the graph laws.
This is a finite support assertion: no weak limit or S08 theorem is needed. -/
def Gap2 : Prop :=
  I01.FiniteFanRealization → I01.BlockReadoutBorel → I01.ChartCutBorel →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders),
    IsMarkedPrimaryExtraction p → F.Borel → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound n j,
      ∀ᵐ x ∂normalized (emptyJoint c) (finiteChartJoint p F c bound j),
        freshCompatible c b n x → jointPrefix c b n x = true

/-- On an active
slot-zero entry, translate the actual and hypothetical targets to one S08
finite target family. Apply S08.P5_11 and L7_2_joint_of_extraction, then
strict swallowing/stack margins (P149Strict) before the common horizon.
Disintegrate the other record coordinates rather than imposing independent
fillings. Prove support for every marked weak limit, including degenerate
query intervals; positive duration excludes an absent/empty query. -/
def Gap3 : Prop :=
  S08.P5_11 → I01.L7_15_birth_keys_actual → I01.FiniteFanRealization →
  I01.BlockReadoutBorel → I01.ChartCutBorel →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound n (ι : ℕ → ℕ), StrictMono ι →
    limitChartJoint p L c bound ≠ 0 → ∀ η : Measure (BlockJoint c × Bool),
      MarkedLimit (emptyJoint c) (jointPrefix c b n)
        (finiteChartJoint p F c bound) (limitChartJoint p L c bound) ι η →
      ∀ᵐ v ∂η, jointStrict c b n v.1 → activeCompatible c b n v.1 → v.2 = true

theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) : P559.Gap1 := by
  intro hr hb hf Ω _ p F L hp c hsep
  refine ⟨FiniteReaders_of hread hcut hf Ω p F L hp c hsep, ?_⟩
  intro b bound n
  obtain ⟨hS, hB⟩ := TestReaders_of c b n
  refine ⟨(measurableSet_jointCompatible c b n).inter hS, hB, ?_⟩
  intro hν ι hι
  obtain ⟨κ, hκ, η, hη, hrep⟩ := h1 c (finiteChartJoint p F c bound)
    (limitChartJoint p L c bound) (jointPrefix c b n)
    (hp.2.2.2.2.2 c bound).2.2.2.1 hB hν ι hι
  refine ⟨κ, hκ, ?_⟩
  have hfresh := marked_fresh_support c b n (finiteChartJoint p F c bound)
    (ι ∘ κ) η hrep (h2 hf hread hcut Ω p F hp.1 hp.2.1.1 c hsep b bound n)
  have hact := h3 hr hb hf hread hcut Ω p F L hp c hsep b bound n (ι ∘ κ) (hι.comp hκ) hν η hη
  refine coupling_of_marked (emptyJoint c) (jointPrefix c b n)
    (finiteChartJoint p F c bound) (limitChartJoint p L c bound) (ι ∘ κ) η hη hrep
    (fun x => jointCompatible c b n x ∧ jointStrict c b n x) (freshCompatible c b n)
    (activeCompatible c b n) hfresh ?_
    (Eventually.of_forall fun x (h : jointCompatible c b n x ∧ jointStrict c b n x) =>
      jointCompatible_cases h.1)
  filter_upwards [hact] with v hv hs ha using hv hs.2 ha

#print axioms Gap1_plan
end CriticalFK.P1289
