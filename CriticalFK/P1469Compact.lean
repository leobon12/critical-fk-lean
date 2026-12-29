import CriticalFK.P590Hyp
import CriticalFK.P966ActualMain
import CriticalFK.P967Box
import CriticalFK.P591Topology

/-! P1469: at one good sample with its marks all entries of the cuts of a chart stay in one compact set: an entry is, up to its first
node, found at finitely many addresses of the primary tree (`P1665.sample_reach`), and the first nodes of stopped terminals converge
(`P1666.read_tendsto`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1469
open S08 I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- From some size on in a compact set. -/
def Kept {E : Type*} [TopologicalSpace E] (f : ℕ → E) : Prop := ∃ K : Set E, IsCompact K ∧ ∀ᶠ j in atTop, f j ∈ K

theorem Kept.all {E : Type*} [TopologicalSpace E] {f : ℕ → E} (h : Kept f) : ∃ K : Set E, IsCompact K ∧ ∀ j, f j ∈ K := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨K ∪ f '' (Iio N), hK.union ((finite_Iio N).image f).isCompact, fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact .inr ⟨j, hj, rfl⟩
  · exact .inl (hN j hj)

theorem kept_of_tendsto {E : Type*} [TopologicalSpace E] {f : ℕ → E} {y : E} (h : Tendsto f atTop (𝓝 y)) : Kept f :=
  ⟨_, h.isCompact_insert_range, .of_forall fun j => .inr ⟨j, rfl⟩⟩

/-- The first node of a stopped terminal. -/
theorem read_kept (g : P966.Fine p ω m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) {n : ℕ} {b t}
    (hr : (mosaicRequests c.key.requests)[n]? = some (.terminal b t)) (h0 : t ≠ .start) :
    Kept fun j => P1666.read c n (p.scale j) (p.finite j ω, m) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  obtain ⟨y, hy⟩ := P1666.read_tendsto (q := P966.sub p ω (· + N)) (g.sub (tendsto_add_atTop_nat N)) (fun j => hN _ (Nat.le_add_left _ _)) hr h0
  exact kept_of_tendsto ((tendsto_add_atTop_iff_nat (f := fun j => P1666.read c n (p.scale j) (p.finite j ω, m)) N).1 hy)

theorem node_kept (g : P966.Fine p ω m) (b : S12.Address) :
    Kept fun j => P967.nodePath (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) b) :=
  kept_of_tendsto ((P967.nodePath_continuous.tendsto _).comp (g.good.node b))

/-- **Paths of the cut.** -/
theorem path_kept (H : P1665.Nice p ω m) (g : P966.Fine p ω m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) : Kept fun j => P967.cutPath c (p.finite j ω) (p.scale j) m o i a := by
  obtain ⟨F, hF⟩ := P1665.sample_reach H hR o i a
  choose S hS hS' using fun b => node_kept g b
  have key : ∀ n, ∃ K : Set S12.SidePath, IsCompact K ∧ ∀ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) → t ≠ .start →
      ∀ᶠ j in atTop, P1666.read c n (p.scale j) (p.finite j ω, m) ∈ K := by
    intro n
    by_cases h : ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
    · obtain ⟨b, t, hr, ht⟩ := h
      obtain ⟨K, hK, hj⟩ := read_kept g hR hr ht
      exact ⟨K, hK, fun _ _ _ _ => hj⟩
    · exact ⟨∅, isCompact_empty, fun b t hr ht => absurd ⟨b, t, hr, ht⟩ h⟩
  choose K hK hj using key
  let B : Finset ℕ := (Finset.range (mosaicRequests c.key.requests).length).filter fun n =>
    ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
  refine ⟨((⋃ b ∈ F, S b) ∪ {P967.restPath}) ∪ ⋃ n ∈ B, K n, ((F.isCompact_biUnion fun b _ => hS b).union isCompact_singleton).union
    (B.isCompact_biUnion fun n _ => hK n), ?_⟩
  have h3 : ∀ᶠ j in atTop, ∀ n ∈ B, P1666.read c n (p.scale j) (p.finite j ω, m) ∈ K n := by
    refine (Finset.eventually_all B).2 fun n hn => ?_
    obtain ⟨-, b, t, hr, ht⟩ := Finset.mem_filter.1 hn
    exact hj n b t hr ht
  filter_upwards [hF, (Finset.eventually_all F).2 fun b _ => hS' b, h3] with j g1 g2 g3
  by_cases h0 : P967.cutPath c (p.finite j ω) (p.scale j) m o i a = P967.restPath
  · exact .inl (.inr h0)
  by_cases hs : a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m o i
  · obtain ⟨b, hb, he⟩ := g1 hs h0
    exact .inl (.inl (mem_iUnion₂.2 ⟨b, hb, by rw [he]; exact g2 b hb⟩))
  · push Not at hs
    obtain ⟨rfl, w, hw, ⟨b, t, hwr⟩, hl, he⟩ := hs
    obtain ⟨⟨r, n⟩, hrn, rfl⟩ := List.mem_map.1 hw
    have hr : (mosaicRequests c.key.requests)[n]? = some r := List.mem_zipIdx_iff_getElem?.1 hrn
    rw [P562.readMosaicPiece_request] at hwr
    subst hwr
    have ht : t ≠ .start := by rintro rfl; exact hl rfl
    have hB : n ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, b, t, hr, ht⟩
    refine .inr (mem_iUnion₂.2 ⟨n, hB, ?_⟩)
    have h4 := g3 n hB
    rw [P1666.read_eq hr] at h4
    rw [P1666.cut_entry, he]
    exact h4

/-- **All entries stay in one compact set.** -/
theorem entries_kept (H : P1665.Nice p ω m) (g : P966.Fine p ω m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ K : Set (P591.CutEntries c), IsCompact K ∧ ∀ j, (finiteChartCut c (p.finite j ω) (p.scale j) m).2 ∈ K := by
  choose S hS hS' using fun o i a => (path_kept H g hR o i a).all
  refine ⟨(univ.pi fun _ => univ.pi fun _ => P966.modeSet) ×ˢ (univ.pi fun o => univ.pi fun i => univ.pi fun a => P967.nodeSet a (S o i a)),
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => P966.modeSet_compact).prod
      (isCompact_univ_pi fun o => isCompact_univ_pi fun i => isCompact_univ_pi fun a => P967.nodeSet_compact a (hS o i a)), fun j => ?_⟩
  have hz : P967.Good (p.finite j ω).2.1.2 := fun k => ⟨(g.seeds j k).1, (g.seeds j k).2.le⟩
  refine ⟨fun o _ i _ => P966.cutMode_mem _ _ _ o i, fun o _ i _ a _ => ?_⟩
  have h1 := hS' o i a j
  simp only [P967.cutPath, finiteChartCut] at h1 ⊢
  cases h : cutEntry c (p.finite j ω) (p.scale j) m o i with
  | none => exact Or.inl ⟨(), rfl⟩
  | some d =>
    rw [h] at h1
    exact P967.callerTree_mem _ hz _ _ _ _ h1

end CriticalFK.P1469
#print axioms CriticalFK.P1469.entries_kept
