import CriticalFK.P1869Defs
import CriticalFK.P1837
import CriticalFK.P1838
import CriticalFK.P1839
import CriticalFK.P1831Plan

/-! PLAN for `P1830.Gap9` (the links of a loop are spread by its length). As typed it lacks the clause of K13; proved is
`Repaired`, which has the clause as a hypothesis, and `P1830.Gap9` follows from it with `P1832.Gap0`. Route: only the CENTRAL loop is looked at in the
limit. The targets of the blue root converge to the targets of the exploration (Gap1); the marked links between them fill the loop evenly, so the
mean over the links of the central loop converges to `rootSpread` (Gap2); this measure is a Borel function of label and loop (Gap3); each loop of
positive chance is central with positive probability, so the same holds for all of them (Gap4). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1869
open I01 P704 K13 P1830

/-- PLACES OF THE TARGETS. The edge of target n of the blue root converges to target n of the exploration. Idea: V is the tour (`Realizes.tour`), g
the goal of a visit. (a) CHAIN: for labels u < v and ε > 0 there is a kept piece a of the root (same caller, not fresh) with a cell of diameter < ε, whose goal has
its label in (u,v). For the tree of the fan this is `P1378.small_place`; carry it to the tree of any surface as a Borel property of nodes, in the way of `P1867.full_ae`: "outside of
every finite set of addresses there is a present a, not fresh since [], with a label of [] in (u,v) on its rim". Small cells: `S12.L7_2_mesh_exact`, a clause of `IsSurface`: all present
addresses outside of a finite set have cells of diameter < ε. (b) LIMIT: a target which stays lies in the closure of the piece (`S05.ApertureInheritance`, negative children:
the rim point at its height is a point of the rim of the child; or `P470.target_close`), and this closure is the placed cell (`Realizes.tour`). (c) FINITE: from some j on the edge of this
target lies in the finite cell at a (`P1730.edge_in_cell`, `P1647.old_under`), and this is near the placed cell (`PrimaryCellComparison`). So for a dense set of labels edge and target are
2ε-near. (d) ALL n: short slices of the central ring are small (`P1867.Seen.central_run`, `RingRun.mesh`, `RingRun.entry`), and `embed` is continuous, where near labels are near points
(`P1853.exploration_rims`, `S04.CircleLength`). For the branches of an exploration: `P1860Law.branches_run`, `P1860Cut`. -/
def Gap1 : Prop := ForDrawn fun _ _ x μ => ∀ᵐ w ∂μ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ spotAt x j w.1 n, dist y (targetPoint w.2 n) < ε

/-- MEAN OVER THE CENTRAL LOOP. Idea: deterministic at one good sample, from Gap1. Cut [0,1] into M equal pieces and take in each the label of one target n_k
(`P1867.Seen.dense`). FINITE: the links of the central loop are the letters of `centralPanel`; by `SliceBalance` each piece of the base slots has 1/M of all links up to
o(1); by `RingRun.mesh`, `RingRun.entry` all links over the piece k are near the edge of n_k, which is near `targetPoint` (Gap1). `startAt` is a corner of the
flag, near its link by `S09.placedFlagMesh`. LIMIT: by `Shows.labels` the label of a target of [] is `S04.lengthTurn` of the rim from the touching point ρ, up to an integer;
under `S11.seedLaw` this number is uniform (`P1853.exploration_rims`, `P1853.arc_turn`, `P1853.arcs_whole`), so each piece has mass 1/M and a small image under `embed`. CHART: along a subsequence
`surfaceMap .marks` tends to the identity (`P1830.fast_subsequence`, as in `P1830.approach_along`), which moves placed points to uniformized ones
(`P1830.coordinate_eq`). The same subsequence serves all continuous f. -/
def Gap2 : Prop := Gap1 → ForDrawn fun _ _ x μ => ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ w ∂μ, ∀ f : ST1.Sphere → ℝ, Continuous f →
  Tendsto (fun j => linkMean (bare x (r (s j)) w.1) (centralAt x (r (s j)) w.1) f) atTop (𝓝 (∫ y, f y ∂rootSpread w.2))

/-- LENGTH IS A FUNCTION OF THE LABEL. Idea: (a) BLUE SIDE: apply the hypothesis on c to the central loops, which converge to `centralLimit`
(`x.SpatialComparison`, `P539.tour_moved`; it is a loop of the label by `P192.marked_is_loop`): the blue side of the limit in the chart `marks` is `sideDomain` of this loop with the bit
c (label, loop) (`P705.blue_bit`, `P1838.central_settled`, `P783.moved_sides`, `P192.isOpen_jordan_side`). (b) The region of `rootCaller _ true` is this blue side: colours of the walls,
clause `field` of `IsExploration` (field `blue` of `P1862.WallFacts`). (c) So two draws with the same label and central loop have the same real field and the
same root region, that is `P1832.SameCaller`; then `P1863.exists_move` gives a Möbius map of the disk which carries one rim to the other and commutes with
the charts, and `rootSpread` is the same. The disks are good by `P1863.GoodCharts` (`K13.BirthMarginal`, `P1853.exploration_rims`). (d) Lusin: `K13.borel_reading` with
`P465.exists_core` gives a Borel function to `ProbabilityMeasure` of the sphere, off its domain a point mass, hence the kernel. `rootSpread` is measurable as in
`K13.freshPair_ae` (clause `root`). -/
def Gap3 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
  ∀ (q : Kernel Input Data), IsExploration q (inputLaw x) → ∀ (E : Ω → Input) (hE : Measurable E), surfaceInput x =ᵐ[x.primary.law] E →
  ∀ c : Label × ST3.Loop → Bool, Measurable c → (Along x fun r ω => BlueTo (fun j => bare x (r j) ω) (P704.label .marks x ω) c) →
    ∃ m : Kernel (Label × ST3.Loop) ST1.Sphere, IsMarkovKernel m ∧
      ∀ᵐ w ∂drawn x q hE, rootSpread w.2 = m (P704.label .marks x w.1,centralLimit x w.1)

/-- FROM THE CENTRAL LOOP TO ALL LOOPS (no exploration). Idea: fix f and put F (v,l) = ∫ f dm (v,l). (a) EXACT: given the bare map the loop i is central with the
chance `chanceAt` (`P1830Links`; the proof of `P1834.Gap1_of` without tape: any Borel function of bare map and loop in the place of the test). (b) The label is an
almost sure limit of bare maps: area and loops (`P1830.approach_along`), size, `mainBlue` (`P1828.main_limit`), and the state is a Borel function of the area
(`P705.StateFromArea_of P1437.sphere_area_input`). So for δ > 0 there is a continuous G of area, loops, size, `mainBlue` and loop with E |F - G| ≤ δ at
the central loop. (c) By (a) and the hypothesis, limsup E Σ_i chance_i |linkMean_i f - G_i| ≤ δ. (d) For ψ ≥ 0 continuous, E Σ_l q(v,l) ψ(v,l) ≤ E ψ(v,central loop), by Fatou, `ChancesTo` and the
partners of `P1828.chosen_of`; so E Σ_l q |F - G| ≤ δ over the loops of the label. (e) So Σ_l q(v,l) min(1,|linkMean of the partner of l - F(v,l)|) → 0 in probability; take a fast subsequence (`P1830.fast_subsequence`) and a
countable dense set of f (`P1840.linkMean_near`). (f) Every sequence which converges to l is the sequence of partners from some index on (`P1838.near_chosen`). -/
def Gap4 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
  ∀ q : Label × ST3.Loop → ℝ, Measurable q → (∀ p, 0 ≤ q p) → (∀ᵐ ω ∂x.primary.law, IsChance (P704.label .marks x ω) q) →
  (Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (P704.label .marks x ω) q) →
  ∀ m : Kernel (Label × ST3.Loop) ST1.Sphere, IsMarkovKernel m →
    (Along x fun r ω => ∀ f : ST1.Sphere → ℝ, Continuous f → Tendsto (fun j => linkMean (bare x (r j) ω) (centralAt x (r j) ω) f) atTop
      (𝓝 (∫ y, f y ∂m (P704.label .marks x ω,centralLimit x ω)))) →
    Along x fun r ω => LinksTo (fun j => bare x (r j) ω) (P704.label .marks x ω) q m

/-- **The repaired statement** from the four gaps. -/
theorem repaired_plan (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P1869.Gap1) (g2 : CriticalFK.P1869.Gap2) (g3 : CriticalFK.P1869.Gap3) (g4 : CriticalFK.P1869.Gap4) : Repaired := by
  intro κ Ω _ x hx hn hX q hq hq0 hqs hqa
  obtain ⟨hP, E, hE, he⟩ := K13.surface_input hx
  obtain ⟨p, hp⟩ := id hX
  have := hp.markov
  obtain ⟨c, hc, hca⟩ := P1839.Gap6_of hC h9 (P1838.Gap5_of hC h9) P1837.Gap4_of κ Ω x hx hn
  obtain ⟨m, hm, hmr⟩ := g3 κ Ω x hx hn p hp E hE he c hc hca
  refine ⟨m, hm, g4 κ Ω x hx hn q hq hq0 hqs hqa m hm fun r hr => ?_⟩
  obtain ⟨s, hs, h⟩ := g2 g1 κ Ω x hx hn hX p hp E hE he r hr
  refine ⟨s, hs, ?_⟩
  have h1 : ∀ᵐ w ∂x.primary.law ⊗ₘ p.comap E hE, ∀ f : ST1.Sphere → ℝ, Continuous f →
      Tendsto (fun j => linkMean (bare x (r (s j)) w.1) (centralAt x (r (s j)) w.1) f) atTop
        (𝓝 (∫ y, f y ∂m (P704.label .marks x w.1,centralLimit x w.1))) := by
    filter_upwards [h, hmr] with w a b f hf
    rw [← b]; exact a f hf
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with ω hω
  exact hω.exists.choose_spec

/-- **`P1830.Gap9`**, when the clause of K13 is there for all surfaces (`P1832.Gap0`). -/
theorem Gap9_plan (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h0 : CriticalFK.P1832.Gap0)
    (g1 : CriticalFK.P1869.Gap1) (g2 : CriticalFK.P1869.Gap2) (g3 : CriticalFK.P1869.Gap3) (g4 : CriticalFK.P1869.Gap4) : CriticalFK.P1830.Gap9 :=
  fun κ Ω _ x hx hn => repaired_plan hC h9 g1 g2 g3 g4 κ Ω x hx hn (h0 κ Ω x hx hn)

/-- What the users of `P1831.Gap5'` assume (`P1831.U8_7c_plan`, `P1831.U8_7e_plan`) gives the clause. -/
theorem clause_of_installed (hX : CriticalFK.P1831.Installed) : CriticalFK.P1832.Gap0 := fun κ Ω _ x hx _ => hX κ Ω x hx

end CriticalFK.P1869
#print axioms CriticalFK.P1869.repaired_plan
#print axioms CriticalFK.P1869.Gap9_plan
