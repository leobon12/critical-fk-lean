import CriticalFK.P537Local

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P537
open I01

/-- The one-point, arbitrarily fine chart construction. -/
def LocalCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ x : ST1.Sphere, ∃ V : Set ST1.Sphere,
    IsOpen V ∧ x ∈ V ∧ Supported p ω (fun h m => SmallNear p ω h m V δ)

/-- Finite compatibility on the one actual tape. The input charts may have
different schedules and different positive mark sets. -/
def Patching {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (ι : Type) [Fintype ι] (V : ι → Set ST1.Sphere)
    (W : Option (Set ST1.Sphere)),
    (∀ i, IsOpen (V i)) →
    (∀ U, W = some U → ∀ i, Disjoint (V i) U) →
    Supported p ω (fun h m => OptionalReserve p ω h m W) →
    (∀ i, Supported p ω (fun h m => SmallNear p ω h m (V i) δ)) →
    Supported p ω (fun h m =>
      SmallNear p ω h m (⋃ i, V i) δ ∧ OptionalReserve p ω h m W)

theorem compact_support {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} (hl : LocalCharts p ω) (hp : Patching p ω)
    {K O : Set ST1.Sphere} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {δ : ℝ} (hδ : 0 < δ) (W : Option (Set ST1.Sphere))
    (hOW : ∀ U, W = some U → Disjoint O U)
    (hm : Supported p ω (fun h m => OptionalReserve p ω h m W)) :
    Supported p ω (fun h m => SmallNear p ω h m K δ ∧ OptionalReserve p ω h m W) := by
  choose V ho hx hs using hl δ hδ
  have hc : K ⊆ ⋃ x, V x ∩ O := by
    intro x hxx
    exact mem_iUnion.mpr ⟨x, hx x, hKO hxx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => V x ∩ O)
    (fun x => (ho x).inter hO) hc
  have hc' : K ⊆ ⋃ i : t, V i ∩ O := by
    intro x hxK
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hxK)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  have hpatch := hp δ hδ t (fun i => V i ∩ O) W
    (fun i => (ho i).inter hO)
    (fun U hU i => (hOW U hU).mono_left inter_subset_right) hm
    (fun i => (hs i).mono fun _ _ hi => hi.mono inter_subset_left)
  exact hpatch.mono fun _ _ hi => ⟨hi.1.mono hc', hi.2⟩

theorem compact_mesh_support {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} (hl : LocalCharts p ω) (hp : Patching p ω)
    {K : Set ST1.Sphere} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    Supported p ω (fun h m => SmallNear p ω h m K δ) := by
  obtain ⟨V, _, _, hs⟩ := hl δ hδ ST1.sphereInfinity
  have hm : Supported p ω (fun h m => OptionalReserve p ω h m none) :=
    hs.mono fun _ _ _ => trivial
  have H := compact_support hl hp hK isOpen_univ (subset_univ K) hδ none
    (by simp) hm
  exact H.mono fun _ _ h => h.1

theorem compact_reserve_support {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {ω : Ω} (hl : LocalCharts p ω) (hp : Patching p ω)
    (hr : ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
      Supported p ω (fun h m => Reserve p ω h m U))
    {K U : Set ST1.Sphere} (hK : IsCompact K)
    (hU : IsOpen U) (hne : U.Nonempty) (hUK : Disjoint U K)
    {δ : ℝ} (hδ : 0 < δ) :
    Supported p ω (fun h m => SmallNear p ω h m K δ ∧ Reserve p ω h m U) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, ⟨hxW, hW⟩, hWU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
  have hKO : K ⊆ (closure W)ᶜ := by
    intro y hy hyW
    exact Set.disjoint_left.mp hUK (hWU hyW) hy
  have hOW : ∀ T, some W = some T → Disjoint (closure W)ᶜ T := by
    intro T he
    cases Option.some.inj he
    exact Set.disjoint_left.mpr fun y hy hyW => hy (subset_closure hyW)
  have H := compact_support hl hp hK isClosed_closure.isOpen_compl hKO hδ
    (some W) hOW (hr W hW ⟨x, hxW⟩)
  apply H.mono
  intro h m hh
  refine ⟨hh.1, ?_⟩
  have enlarge : ∀ {B} (r : S12.Retention B ST1.Sphere),
      StrongReserve r W → StrongReserve r U := by
    rintro B r ⟨i, ht, hi, hper, harea, hfin⟩
    exact ⟨i, ht, hi.trans (subset_closure.trans hWU), hper, harea, hfin⟩
  exact ⟨enlarge _ hh.2.1, hh.2.2.mono fun _ hj => enlarge _ hj⟩

end CriticalFK.P537
