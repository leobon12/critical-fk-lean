import CriticalFK.P1758Assemble
import CriticalFK.P1758Moved
import CriticalFK.P1758Few

/-! PLAN for `P1602.Gap1` (`P1602.RootPools`, pools for the central loop alone). Proved here: the pools from exact chances (P1758Pick,
Swap, Split, Hidden, Pools, Root), the exact chances from five facts (Limit, Read, Lists, Count, Laws, Good, Assemble), and two of
the five facts: walls move with similarities (P1758Moved), few loops are long (P1758Few). Three facts are left; none uses another one. -/
noncomputable section
namespace CriticalFK.P1758

/-- (A) Exact chances of the central loop. Given sphere, loops and height h, the central loop is the loop l with chance
g(e^h len l)/Z, where g(s) = s^a exp(-b s - c/s); one g for the surface, Z depends on sphere and height only. Finite maps: give the
map WITHOUT its marked flag; by `I01.pairLaw` and `I01.palmWeight` the flag e has chance proportional to perimeterDensity P k / (f k f l)
(k, l blue and red length of its loop; the factor normalizedZ/(4n) belongs to Z), so a loop has the sum over its own flags. For lengths
of order P use f k ~ 8 log k / (π^2 k^2) (S03StatementsAnalytic, used in P1062Asym) and k/l → 1 (`S03.centralWindow`): the weight is g(k/P) times a factor of P.
Limit: for bounded continuous φ, ψ compare E φ(sphere, height, loop) with the sum over all loops; `P539.read_limit` gives length and
height of the central loop, `S09.FullLoopComparison` (inside `x.SpatialComparison`) places and lengths of all loops of positive diameter,
`P539.density_limit` the passage of densities. CARE: this comparison says nothing about the length of loops of small diameter. No chance is
lost there, because the central loop itself has a limit loop, of positive diameter: the central loop has small diameter with small
probability, uniformly in the size. By `P1758.counting_int` the sum over the loops is an integral. The
law of the limit is known only as a class (`I01.pairContinuumClass`), so Z comes out as a density over the law of the sphere. Then
pass to the chart of the marks: `P701.target_law`, `P539.length_moved`. This is the hardest piece. -/
def Gap1 : Prop := CentralChance

/-- (B) The colour of the first mark is a fair coin, independent of sphere, loops, height and central loop. For finite maps the duality
`P72.dualMap` (P72Dual: `ell_dual`) exchanges blue and red; it keeps sphere, loops and area marks, and it moves the first mark from
the blue to the red side of the marked loop. It does not keep `I01.pairLaw` exactly, since `palmWeight` reads the BLUE length and asks for
the flag bit `false`; but blue/red → 1 in `S03.centralWindow`, so the densities of the two laws differ by a factor which tends to 1
(`P539.density_limit`). Move the flag to the neighbouring flag of the same loop to keep the bit. Limit: `P705.blue_bit` and
`P705.BlueLimit_of` say that the finite event `P705.FirstBlue` becomes `I01.markBlue`; readings of sphere, loops, height and central loop
as in `P539.read_limit`. Both sides of the equation are then limits for a class of continuous tests which decides laws. -/
def Gap2 : Prop := FairColour

/-- (C) One Borel function Λ reads the length of a loop inside the ring from the field in the ring, at all places and scales. The ring
is `P1602.protoWindow`; the similarity w ↦ z + r w adds 2 log r to the field, and an additional height τ multiplies lengths by exp τ (γ = 2).
The closed ball of the hypothesis contains no mark, so the field there is a free field plus a continuous function. Locality: the length is the
boundary length of either side disk (`P189.intrinsicLength_eq`, `S09.ProperPair`); two fields equal in a neighbourhood of the loop give
the same length by `P223.length_local` and `P223.edge_global`; the change under a similarity is `P539.length_moved` with
`S04.boundaryCritical` (its covariance: P87). Borel choice of ONE Λ: countably many places and scales are not enough, so define Λ on
the law of the pair (field in the ring, loop) of one reference place by `P189.borel_version`, and carry it to all others by absolute
continuity on the ring (P205, P208), or define Λ directly as a limit of regularized masses along the loop. -/
def Gap3 : Prop := LocalLength

/-- **`P1602.Gap1`** from the three facts and named steps. -/
theorem Gap1_plan (hF : CriticalFK.S43.U6_1a) (hS : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw)
    (hD : CriticalFK.S10.U6_1c_disk) (hR : CriticalFK.S10.U6_1c_removal) (h6 : CriticalFK.S10.P6_1) (h9 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops)
    (s7 : CriticalFK.S44.Q13_dense) (h1 : CriticalFK.P1758.Gap1) (h2 : CriticalFK.P1758.Gap2) (h3 : CriticalFK.P1758.Gap3) :
    CriticalFK.P1602.Gap1 :=
  have H : P1761.WallInputs := ⟨hF, hS, hC, hD, hR, h6⟩
  gap_of H h9 h1 h2 h3 (movedWalls_of H ⟨s1, s2, s3, s4, s5, s6, s7⟩) (fewLong_of h9)

end CriticalFK.P1758
#print axioms CriticalFK.P1758.Gap1_plan
