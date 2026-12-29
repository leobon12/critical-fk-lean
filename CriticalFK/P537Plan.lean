import CriticalFK.P537Compact

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P537
open I01

/-- One-point fine charts, including positive support and eventual raw validity.
Use I01.L7_2_mesh, I01.U7_3a_actual, S12.U7_5a and S09.P5_16 for the
primary-cell reduction, then S10.P6_7/L6_8 (P212Charts, P214Mesh) for short
sweeps and ring slices. Use HasMosaicLimits for the actual finite readers.
P532.eventuallyAdmissible_measurable helps extract a measurable support set.
Only one open neighbourhood is controlled here. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ᵐ ω ∂p.law, LocalCharts p ω

/-- Finite compatibility of independently supported local charts on one tape.
Normalize the finitely many request schedules to a common finite exploration,
refining only where necessary; preserve the optional reserve outside their
open regions. Use I01DefsMosaics (ordered requests and NoTerminalReuse),
S12.U7_5a and the product seeds/counting law to retain positive finite support.
No local mesh or reservoir is constructed here; both are inputs to Patching. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ᵐ ω ∂p.law, Patching p ω

/-- An isolated reservoir chart, without any protected sets or fine mesh.
Use S09.P5_18 and S10.P6_7/L6_8 to find a positive-perimeter, positive-area
terminal in a smaller open set. Extend its discovery to a complete coarse
request schedule; HasMosaicLimits and the flag mesh give eventual full-star
containment. Extract finite measurable positive mark support. Use a countable
open basis so the exceptional set is uniform in U. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ᵐ ω ∂p.law,
      ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
        Supported p ω (fun h m => Reserve p ω h m U)

theorem L7_6_retention_actual_plan (h1 : Gap1) (h2 : Gap2) :
    I01.L7_6_retention_actual := by
  intro Ω _ p hp B b hb
  obtain ⟨δ, hδ, hm⟩ := exists_margin hb
  filter_upwards [h1 Ω p hp, h2 Ω p hp] with ω hl hpatch
  obtain ⟨h, A, hA, hpos, hs⟩ :=
    compact_mesh_support hl hpatch (protected_compact hb) hδ
  refine ⟨h, A, hA, hpos, ?_⟩
  intro m hmA
  obtain ⟨ha, hs⟩ := hs m hmA
  obtain ⟨hc, hcf⟩ := hs.complete hb hm
  refine ⟨ha, hc, limitProtectionCovered_of_complete p b ω h m ha hc, ?_⟩
  filter_upwards [ha, hcf] with j hj hjc
  exact ⟨hjc, finiteProtectionCovered_of_complete p b j ω h m hj hjc⟩

theorem L7_6_reservoir_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    I01.L7_6_reservoir_actual := by
  intro Ω _ p hp B b hb
  obtain ⟨δ, hδ, hm⟩ := exists_margin hb
  filter_upwards [h1 Ω p hp, h2 Ω p hp, h3 Ω p hp] with ω hl hpatch hr
  intro U hU hne hUr
  have hUK : Disjoint U (protectedUnion b) := by
    exact Set.disjoint_left.mpr fun _ hx hy => hUr hx hy
  obtain ⟨h, A, hA, hpos, hs⟩ := compact_reserve_support hl hpatch hr
    (protected_compact hb) hU hne hUK hδ
  refine ⟨h, A, hA, hpos, ?_⟩
  intro m hmA
  obtain ⟨ha, hs, hres⟩ := hs m hmA
  obtain ⟨hc, hcf⟩ := hs.complete hb hm
  obtain ⟨hR, hRf⟩ := hres.reservoir b hUK
  refine ⟨ha, hc, hR, limitProtectionCovered_of_complete p b ω h m ha hc, ?_⟩
  filter_upwards [ha, hcf, hRf] with j hj hjc hjR
  exact ⟨hjc, hjR, finiteProtectionCovered_of_complete p b j ω h m hj hjc⟩

theorem L7_6_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : I01.L7_6 :=
  ⟨L7_6_retention_actual_plan h1 h2, L7_6_reservoir_actual_plan h1 h2 h3⟩

end CriticalFK.P537
