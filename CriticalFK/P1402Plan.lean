import CriticalFK.P1402Join
import CriticalFK.P1299Plan

/-! P1402. PLAN for `P1299.Gap1`, with the size-biased first run of the central ring in the reference. The assembly is complete. The same seven
pieces give the likelihood `P1300.KeyLikelihood` for `P563.Gap4`: `P1402Links.lean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1402
open I01 P1299

/-- PEELING PRODUCT AT FIXED MARKS. At marks m of the cell only the map is random.
The mass of its balanced charts is β(S)·gaussRatio(sizes, Z)·`markUnit`·`weight`. Exact part: central ring and
two critical disks (`palmWeight`; P659 `pairLaw_readCode`, P660). The marked link is uniform on the ring, so
r₀+1 ring words give the same runs: this is `headBias`. Then per
caller the word weight times f(end)/f(start) (`S08.E5_1`, `S08.wordLikelihood`), 1/perimeter per uniform source or
target; nuisance decorations and disks sum to 1 (`P529.ReferenceDecorationNormalization_of`, `P529.terminal_mass_sum`).
Limit part: f is regularly varying (S03), a designated jump costs 1/(TP), n runs with discrepancy e have the
mass of a Gaussian of variance 2n, which is `std`·`gaussRatio` in Z = e/√P (P1299Gauss). Keys of small
reference mass may be left out with `ok`; U leaves out scales where an order, cutoff or sign of the code changes. -/
def Gap1 : Prop := FixedMarks

/-- MARK CELLS. The neutral marks of one key prescribe
⌊T u⌋ for each cut of a clock and ⌊length * u⌋ for each cut of a ring, u uniform, so the cell has mass
γ(S)/`markUnit`, with γ the product of 1/(hi - lo) and P/length, or 0. The ranks are fixed by the key: in balanced
charts a jump crosses its cutoff only at scales outside of U. Separate marks cut separate axes (`MarksSeparate`,
now part of `Realized`). Use `Measure.infinitePi_pi`, `P1302.elapsed_cut`, `P1300.bounded_finite`. Keys which no map
realizes near a realizable scale (their cell is empty) go into the complement of `ok`. -/
def Gap2 : Prop := MarkCells

/-- BLOCK ATOMS of the corrected reference.
`P562.referenceExperiment_atom` (for any recipe) gives terminal law times completion law times first law. The first
normalizer is a product of sums of order T and P (`P562.decorated_words_sum`, `P562.chunks_sum`); the factor
`headBias` has mean 1 under the runs of a chunk of size n ≥ 1, so it does not change the normalizer: prove this first.
The terminal normalizer is 1 (`P562.terminal_product_total`), the completion one is a Gaussian sum over a translate of
a fixed lattice (`S13.U7_4_gaussian`; the translate over P converges for typical keys). -/
def Gap3 : Prop := BlockAtomsNear

/-- NUISANCE ATOMS. The numerator is explicit (`nuisanceMass`): it contains exp(-Z²/2) = `std` Z. The normalizer is by
`P1297.nuisanceMass_lengths_sum` a sum over discrepancies (order √P), over the completion fibre (a translate of a fixed
lattice, order P for each coordinate) and over durations with the weight `S12.endpointLaw` (order T/P² for each sweep,
`S12.L7_8_endpoints`). Its limit is a positive continuous function of the block parameters off a closed null
set, which U leaves out. See `P1298.Gap1` to `P1298.Gap4` (P1426 to P1429) for the same normalizer. -/
def Gap4 : Prop := NuisanceAtomsNear

/-- UNBALANCED MAPS ARE RARE. Total mass of bounded marks and
realized charts with an exposed ring whose sides differ by more than P^(3/4). For outer size n the
difference is a sum of n centred geometric variables up to a factor f(inner)/f(outer), so its probability is
at most exp(-c √P) while n ≤ C P; there are at most C T steps, rings above C P are rare, and bounded marks have
finite mass (`P1300.bounded_finite`). Use `S03.L3_2`, `S03.E3_3`, `S08.E5_1`, P529*, P309*. No limit law is needed. -/
def Gap5 : Prop := MostlyBalanced

/-- TYPICAL KEYS OF THE REFERENCE. Retained runs are iid
geometric given their number, except the first run at the marked link, which has mass (r+1) 2^(-r-2), also with an
exponential tail; retained steps are iid with the weights (5.1); the nuisance discrepancies have a Gaussian weight
at scale √P and a normalizer which is polynomially bounded. See `P1298.raw_second_moment`, `P1298.first_chebyshev`,
`P1298.discrepancy_vanishes`, P562RawMass, P562Nuisance, P1297Endpoints. -/
def Gap6 : Prop := ReferenceKeysTypical

/-- LIMIT LAW OF THE SCALES under the corrected reference.
This is the first coordinate of the convergence in `P563.Gap1`, for
every sequence of scales instead of an extraction. The first run is not seen by S (its size over P tends to 0),
so the bias changes nothing in the limit: `headBias` has mean 1 given the size, words and other chunks. -/
def Gap7 : Prop := ScaleLimits

/-- Almost all keys of the reference are fine. -/
theorem fine_usual (h6 : Gap6) : OnScales fun c _ P => Usual c P fun j k => KeyFine c (P j) k := by
  intro c hc bound P hP hlim
  refine Usual.and (ok := fun j k => completedReferenceLaw c (P j) {k} ≠ 0) ?_ (h6 c hc bound P hP hlim)
  have : ∀ j, (completedReferenceLaw c (P j)).real {k | ¬ completedReferenceLaw c (P j) {k} ≠ 0} = 0 := by
    intro j
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    rw [← biUnion_of_singleton {k | ¬ completedReferenceLaw c (P j) {k} ≠ 0}]
    exact (measure_biUnion_null_iff (to_countable _)).2 fun k hk => not_not.1 hk
  unfold Usual
  simp only [this]
  exact tendsto_const_nhds

/-- One sequence of scales, no extraction. -/
theorem scales_likelihood (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) : OnScales fun c bound P => ∀ K > 0, ∀ M > 0, ∀ ε > 0,
      ∃ G : ChartScales →ᵇ ℝ, (∀ s, 0 ≤ G s) ∧ ∀ᶠ j in atTop, ∫ k in keyTube c (P j) K,
        |(cap (goodLaw c bound (P j) + badLaw c bound (P j)) (completedReferenceLaw c (P j)) M k).toReal -
          min (G (keyPair c (P j) k).1 * gaussRatio (chunkScale c (keyPair c (P j) k).1)
            (keyPair c (P j) k).2) M| ∂completedReferenceLaw c (P j) ≤ ε := by
  intro c hc bound P hP hlim K hK M hM ε hε
  obtain ⟨ok₁, f, U₁, hok₁, ⟨o₁, n₁⟩, cf, pf, a₁⟩ := good_near h1 h2 c hc bound P hP hlim
  obtain ⟨ok₂, ρ, U₂, hok₂, ⟨o₂, n₂⟩, cρ, pρ, a₂⟩ := reference_near h3 h4 c hc bound P hP hlim
  obtain ⟨R₀, hR⟩ := h7 c hc bound P hP hlim
  have hP0 : ∀ j, 0 < P j := fun j => by linarith [hP j]
  have i₁ := fun j => good_finite c bound (hP0 j)
  have i₂ := fun j => bad_finite c bound (hP0 j)
  have i₃ := fun j => reference_probability c (P j)
  have hfine := fine_usual h6 c hc bound P hP hlim
  have hok := hfine.and (hok₁.and hok₂)
  exact tube_likelihood (s := chunkScale c)
    (ok := fun j k => KeyFine c (P j) k ∧ (ok₁ j k ∧ ok₂ j k)) (U := U₁ ∩ U₂)
    (fun j k => weight_nonneg c (hP j) k) (o₁.inter o₂) (cf.mono inter_subset_left)
    (cρ.mono inter_subset_right) (fun s hs => pf s hs.1) (fun s hs => pρ s hs.2)
    (Near.restrict (fun j k h => ⟨h.1, h.2.1⟩) (Near.mono a₁ inter_subset_left))
    (Near.restrict (fun j k h => ⟨h.1, h.2.2⟩) (Near.mono a₂ inter_subset_right))
    (h5 c hc bound P hP hlim) hok hR
    (by rw [compl_inter]; exact measure_union_null (n₁ R₀ hR) (n₂ R₀ hR)) hK hM hε

/-- THE PLAN. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) : P1299.Gap1 := by
  intro Ω _ p F L hex c hc _ bound K hK M hM ε hε
  have hp : IsPrimaryExtraction p := hex.1.1
  have hs := hp.1
  obtain ⟨G, hG, ev⟩ := scales_likelihood h1 h2 h3 h4 h5 h6 h7 c hc bound (fun j => max (p.scale j) 2)
    (fun j => lt_of_lt_of_le one_lt_two (le_max_right _ _))
    (tendsto_atTop_mono (fun j => le_max_left _ _) hs) K hK M hM ε hε
  refine ⟨G, hG, ?_⟩
  filter_upwards [ev, hs.eventually_ge_atTop 2] with j hj h₂
  simp only [max_eq_left h₂] at hj
  simpa only [keyLikelihood, actual_split c bound p hp j, cap] using hj

#print axioms Gap1_plan

end CriticalFK.P1402
