import CriticalFK.P657Interfaces
import CriticalFK.P657Thinning

/-! P657: independent proof obligations for the finite fan branching law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P657
open I01 S48

/-- Root word with all root numbers, and its conditional window law.
Use `rootNumbers_law` (P657Root), `P480.core` (P480Core),
`P651.boltzmann_reroot`, and `P656.CallerExplores_of`.
First-hit sampling gives the uniform eligible nonactive slot; condition on
the source and full target list before using the fixed-split peeling law. -/
def Gap1 : Prop :=
  (∀ w, Measurable (rootRecord w)) ∧
  ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
    WordGivenNumbers k w ∧
    (fanLaw k).map (fun x => ((rootRecord w x).1,(rootRecord w x).2.1)) =
      ProbabilityTheory.cond (wordLaw k) (targetIn k w)

/-- Compute child intervals from the initial split and the successive steps.
Use `P656.bridge_boundary`, `P656.face_boundary` (P656JoinBoundary),
and the slot updates in S08DefsSlots. Intersect the inherited interval with
each detached bridge boundary; face children and empty intersections are fresh.
The comparison is a permutation because rooted rims can rotate. -/
def Gap2 : Prop := ∃ win : Windows, WindowGeometry win

/-- Detached fillings, conditioned on the complete root record, are Boltzmann.
Use `P480.core` and `P480.FiniteFresh_of` with `P656.CallerExplores_of`;
reroot by `P651.boltzmann_reroot`. The slot/child assignment is determined
by the split, word, and root list, and adds no information about the interiors.
Drop the stopped survivor and pad with the point disk (`P480.crit_zero`). -/
def Gap3 : Prop := ∀ k, 2 ≤ k → ∀ w, ValidWindow k w → FillingFactorization k w

/-- Independent thinning of one iid finite-alphabet list by its partition tags.
Prove the finite cylinder identity by summing the possible occurrence times;
then use `Measure.eq_infinitePi` and a pi-system argument for the tags.
The conditional laws are normalized restrictions, including singleton classes.
MoT.S04C2E.hasLaw_nthIn is a related single-class result; P348Seeds supplies
product-coordinate lemmas. -/
def Gap4 : Prop := SharedListLaw

/-- Construct the marked child inputs, using the explicit probabilistic and
geometric interfaces supplied as arguments (so this proof can be developed
independently). Use `CapGeometry` for disjoint interior seed keys,
the shared-list identity for inherited targets, and fresh auxiliary uniforms
for unobserved coordinates and within-slot jitters (P659Coordinates/P659Joint).
Only seed matching is required, not any descendant fan equality. -/
def Gap5 : Prop :=
  SharedListLaw → CapGeometry → ∀ win : Windows, WindowGeometry win →
    ∀ k, 2 ≤ k → ∀ w, ValidWindow k w →
      Measurable (rootRecord w) → WordGivenNumbers k w → FillingFactorization k w →
      ∃ Q : Measure (FanInput × (ℕ → FanInput)),
        IsProbabilityMeasure Q ∧ Q.map Prod.fst = fanLaw k ∧
        Q.map (fun v => (rootRecord w v.1,v.2)) =
          (Q.map fun v => rootRecord w v.1).bind (fun q =>
            (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q)) ∧
        ∀ᵐ v ∂Q, BranchSeedMatch win w v

/-- Deterministic replay from eligible-sublist matching and copied birth seeds.
Generalize P659Targets/Children/Descend from identical raw pools to `entry`
matching; `P657.nth_nested` preserves nested sublists. Use P659Scene for the
unique step, boundary loss to distinguish new birth keys, and P659Directions
for signs/directions below the root. Root positive bits need not agree. -/
def Gap6 : Prop :=
  ∀ k l (x : FiniteSample k) (y : FiniteSample l)
    (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) (φ : ℕ → ℕ),
    SeedMatch x y c d φ → ∀ a d', descendCaller y d a = some d' →
      0 < d'.disk.filling.1 → ∃ c', descendCaller x c a = some c' ∧
        SameRun x y c' d' φ ∧
        (a ≠ [] → c'.positive = d'.positive ∧ callerDirection x c' = callerDirection y d')

/-- Cap each detached disk and transport its physical seed coordinates.
Use P481.CapSphere_of, P659.occurrence_permutation, P659.localKeys_injective,
and the construction of P659.cut_sideData. Induct over valid peeling events
using P656 joins and P659.event_sub: siblings have disjoint dart images and
whole loop components; each misses an original root boundary occurrence.
Then use P659.birthMap_separate and translatedLoop_injective. -/
def Gap7 : Prop := CapGeometry

theorem FanBranch_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : CriticalFK.S48.FanBranch := by
  obtain ⟨win,hw⟩ := h2
  refine ⟨win,fun k hk w hw' => ?_⟩
  obtain ⟨hn,hl⟩ := h1.2 k hk w hw'
  obtain ⟨Q,hQ,hfst,hjoint,hm⟩ :=
    h5 h4 h7 win hw k hk w hw' (h1.1 w) hn (h3 k hk w hw')
  refine ⟨hn,Q,hQ,hfst,hl,hjoint,?_⟩
  filter_upwards [hm] with v hv
  obtain ⟨J,hJ,hc⟩ := hv
  refine ⟨J,hJ,fun i ev he hp => ?_⟩
  obtain ⟨J',hJ',φ,hseed⟩ := hc i ev he hp
  exact ⟨J',hJ',φ,fun a c' ha hp' => h6 _ _ _ _ _ _ _ hseed a c' ha hp'⟩

end CriticalFK.P657

#print axioms CriticalFK.P657.FanBranch_plan
