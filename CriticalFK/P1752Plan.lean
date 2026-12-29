import CriticalFK.P1752Count

/-! Proved: the cell of a
key is a union of boxes, one for each realized pair (ranks, spots); places and lengths are sums of recorded sizes;
the exact mass of the cell; the count is locally constant as soon as twins exist. Three statements are left: two
on the limit law of the scales (no map in them) and one on the existence of maps. -/
noncomputable section
namespace CriticalFK.P1752

/-- SPREAD OF THE OUTER COUNTS. A nontrivial linear form Σ a_j Y_j / P of recorded outer
counts has no atom at 0 in a limit law of the scales. By `P1402.open_mass` it is enough that the reference mass of the
stages S_δ = {n: |Σ a_j Y_j| < δ P} is at most ε + M(ε) δ for large j, with M independent of δ. Copy the proof of
`P1406.Gap5_of` with S_δ in place of `badStage`: `P1406.law_bad`, `P1406.bad_mean` do not use the shape of the set
(outer counts, retained or not, are coordinates of the nuisance stage: `P1406.outer_mem`, `outerAt_key`), with
`P1406.rows_tight`, `P1298.lower_mass`, `P1298.discrepancy_vanishes`, `P1430.Gap5_of P1427.Gap2_of`, `P1431.short_blocks`,
`P1406.powers`. New is only the free sum over S_δ in place of `P1406.bad_free_sum`: pick j₀ with a_j₀ ≠ 0; its coordinate
is not in the range of φ (`P1431.sweep_coordinates`, `P1406.key_of_value`), so the words do not see it; given the others it
has at most 2δP/|a_j₀| + 1 values, each of weight ≤ 1 (`P1406.gw_le_one`). For the rest use `P1406.free_gen` with the weight
"value = 0" at that coordinate. Different slices have different coordinates (`P1752.rank_lt`, `chunkRank`). -/
def Gap1 : Prop := SpreadOuter

/-- SPREAD OF THE DURATIONS. A nontrivial linear form of durations has no atom in a limit
law of the scales. Take ONE sweep i with coefficient ≠ 0 and resample its word with everything else fixed, also its two
endpoints z. The mass of a key sees this word only through (a) `S13.positiveCountMass T n` times the step weights and (b) its
endpoint: for a nuisance sweep by `P1297.sweepWordMass` and `P1431.nuisance_free`, for a retained one by
`P1753.block_atom` or `P562.referenceExperiment_atom` with `P562.decorated_words_sum`. So given the rest the duration n
has the law proportional to `positiveCountMass T n * S12.endpointLaw n {z}` (`P1297.rawWords_endpoint_sum`). Above: at most
C/P² for each n ≥ δT (`P1427.Gap2_of`), and a window of the form leaves at most 2ηT/|a_i| + 1 values of n. Below: the sum over
all n is at least c T/P² for |z| ≤ B P, from the positive and continuous limit in `P1426.Gap1_of`. Short durations are rare
(`P1431`: `short_blocks`, `Gap6_of`), endpoints are tight (coordinates of the scales, whose laws converge: hypothesis, or
`P1757.Gap7_of`). End with `P1402.open_mass`. -/
def Gap2 : Prop := SpreadDurations

/-- TWINS EXIST (maps; the hard piece, a guess is 1200 lines or more: it wants a plan of its own). If a
usual key k near a good scale s is realized with ranks r and certain places, then EVERY usual key k' near s is
realized with the same ranks and with the places which are the same sums of ITS sizes. Build the map of k': take the
words of k' in the order in which the pieces of k follow each other, cut the rings into the slices of k', fill every
disk which the key does not record in any way. U leaves out the scales where this could fail: a side of a
caller has minimum 0, a jump has exactly the size of a cutoff, a cut stands at an edge of its window. `ok` leaves out
untypical micro-structure at the cuts, so that the code of the new map is c again (ports, signs of the transports).
With `Linked` and `NoGap` the order is read off the requests, except where a designated jump begins at a mark; there several
orders are possible, and the twin keeps the one of k. Tools: `P1302.chartCode`, `P1302.Codes`, `P659.pairLaw_readCode` (every
code of positive weight has maps of positive mass), `P1752.spot_read`, `P1752.realized_same`, `P1752.type_map`. -/
def Gap3 : Prop := TwinsExist

/-- THE PLAN. -/
theorem Gap2_plan (h1 : CriticalFK.P1752.Gap1) (h2 : CriticalFK.P1752.Gap2) (h3 : CriticalFK.P1752.Gap3) :
    CriticalFK.P1402.Gap2 :=
  markCells_of h1 h2 (countStable_of h1 h2 h3)

#print axioms Gap2_plan

end CriticalFK.P1752
