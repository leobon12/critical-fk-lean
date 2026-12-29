import CriticalFK.P1247Assembly
import CriticalFK.P1247LabelFlip
import CriticalFK.P1064Final
import CriticalFK.P1206
import CriticalFK.P1207Gap3
import CriticalFK.P1208HandIn
import CriticalFK.P1209Plan
import CriticalFK.P1249
import CriticalFK.P1250
import CriticalFK.P1251
import CriticalFK.P1252
import CriticalFK.P1210
import CriticalFK.P1211
import CriticalFK.P1212

/-! Plan for `P1225.Gap3`, the case of equal heights. The proof is the REVERSAL OF ONE COIN: the labels
`±2λ` of the first layer are fair and independent (`S43.U6_1a_signs`). Let `P` be the cell of the first
system, `Y` the parent of the other cell `R` in the second system. A child `O` of `P` which lies in `Y`
and has the OTHER height than `Y` lies in a child of `Y`, by STAR applied twice. Reversing the label
of `O` changes the field by `4λ` in `O` only; the second system does not see this as long as one of its
cells contains the closure of `O`. So the same holds for children with the height of `Y`. The same with
the systems exchanged; then no open set is left between the two loops. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801 P1018 P1065 P1225

/-- The sphere law is Gibbs at the pole. -/
def Gap1 : Prop := P1065.Gap1

/-- Annulus estimate for heights which differ. -/
def Gap2 : Prop := P1225.Gap2

/-- Reversal of one label on the sphere. Choose `P n` by the outermost wall of a window
(`P1207.exists_half`, P1207Half; the choice is seen in the outside record of `SideFresh`), the child by a
rational point of its inner side, and the lift with height `P.datum`. Freeze the base record
(`P1152.ae_condDistrib_setIntegral`, as in P1210): the field in the side of `P` is `gffLaw` there, and by
the child record of `SideFresh` the pair (field, closed set off the children, heights) is a
`TwoValuedCoupling`: the carpet of disjoint loops with diameters tending to 0 is connected and has no
area. The uniqueness clause of `S43.U6_1a` identifies it with `twoValued`, so `LabelFlip` (the premise, PROVED
in P1247LabelFlip) applies. Tests which cross the loop of `P` split as in P1205Defs (`inn`). Only the cell is recorded, NOT the marks of the
child: they depend on the label. Traces exist by P206GaussianBoundary. If the side contains the pole
it is an exterior Dirichlet domain, and the pole is off the carpet: the loss of variance given the child
record is at most `4λ²` for every nonnegative test of mass 1. The walls avoid the pole by hypothesis (reader
H14): without it the side need not be a Dirichlet domain. -/
def Gap3 : Prop := S43.U6_1a → (∀ U : Window, IsDirichletDomain U → ∀ c : ℝ, LabelFlip U c) →
  ∀ (a : ST3.Sphere) (ρ : Measure WallSample), RootLaw a ρ →
    (∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace) → FlipLaw a ρ

/-- Exterior readout of one system. Choose cells `R n` by the outermost wall of a window
(`P1207.exists_half`). Sum over the walls `Z` (`wallCampbell`): `Z = R n` for `child = false`, `Z` a child
of `R n` for `child = true`, at most one for each sample if `D` is not empty (for empty `D` take `w` the
conditional probability itself). The choice, `R n` and the height of `R n` are read from the outside
record of the side of `Z`, which contains the closure of `D`. Given this record the field is a mean plus
the Dirichlet field of the side; given moreover its values off the closure of `D`, the field in `D` is
their harmonic extension plus a Dirichlet field of `D` (stable window), as for the field without any
record. So the event is independent of the field given the field off `D`. Lifts: count all integer
shifts, a sigma-finite measure on real fields. P1207Out, P1208Conv, P1208Mul (`fresh_inter`), P1150Stable. -/
def Gap4 : Prop := ∀ (b : ST3.Sphere) (σ : Measure WallSample) [IsFiniteMeasure σ],
  RootLaw b σ → Exterior b σ

/-- The moved law avoids the pole: the original one avoids the point `0`. -/
theorem moved_avoids (s1 : S44.Q13_chart) (s2 : S44.Q13_fresh)
    (s3 : S44.Q13_transport) (s4 : S44.CritMap_exists) (s5 : S44.Q13_trunk) (s6 : S44.Q13_loops)
    (s7 : S44.Q13_dense) (hF : S43.U6_1a) (hb : BoundaryComparison) (Q : ProbabilityMeasure WallSample)
    (hg : P203.SphereGeometry false (Q : Measure WallSample))
    (hl : P203.LocalDiskLimit false (Q : Measure WallSample)) (g : Generator) :
    ∀ᵐ x ∂movedLaw (Q : Measure WallSample) g, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace := by
  have hpoint := (P1196.Gap3_of hF hb (P1194.Gap1_of hF)
    (P1195.Gap2_of s3 s4 s5 s6 s7 hF s1 s2) false).2
  have hz : ∀ z : ℂ, ∀ᵐ x ∂(Q : Measure WallSample), P1064.Avoids (pt z) x.2 :=
    fun z => P1064.ae_avoids hF hg hl z (hpoint z)
  refine P1206.ae_map_sample g ((P1064.avoids_all hg hz (g.homeo.symm pole)).mono
    fun x hx W hW => ?_)
  obtain ⟨V, hV, rfl⟩ := (P1206.occurs_map g.homeo).1 hW
  rw [P1206.trace_map]
  rintro ⟨y, hy, he⟩
  exact hx V hV (by rw [← he, Homeomorph.symm_apply_apply]; exact hy)

/-- **The exact target.** -/
theorem Gap3_plan (hS : S43.U6_1a_signs) (s1 : S44.Q13_chart) (s2 : S44.Q13_fresh)
    (s3 : S44.Q13_transport) (s4 : S44.CritMap_exists) (s5 : S44.Q13_trunk) (s6 : S44.Q13_loops)
    (s7 : S44.Q13_dense) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    CriticalFK.P1225.Gap3 := by
  intro hF hj hb hx hd Q hg hl
  have hB : P1065.Gap5 := P1209.Gap5_plan P1249.Gap1_of P1250.Gap2_of P1251.Gap3_of P1252.Gap4_of
  have hQ : RootLaw pole (Q : Measure WallSample) := h1 hF Q hg hl
  have hM : RootLaw (Generator.inversion.homeo pole)
    (movedLaw (Q : Measure WallSample) .inversion) := P1206.Gap2_of _ hQ _
  have hp := moved_avoids s1 s2 s3 s4 s5 s6 s7 hF hb Q hg hl .inversion
  obtain ⟨a1, a2⟩ := P1225.Gap1_of_P1065 h1 P1206.Gap2_of P1207.Gap3_of P1208.Gap4_of hB hF hj Q hg hl
    Annulus (h2 hF hj P1210.Gap6_of)
  have hc : Comparisons Q .inversion := P1065.Gap3_plan h1 P1206.Gap2_of P1207.Gap3_of P1208.Gap4_of hB
    P1210.Gap6_of P1211.Gap7_of P1212.Gap8_of hF hj hb hx hd Q hg hl .inversion
  have hr : RootedLifts Q .inversion :=
    P1064.Gap2_of s1 s2 s3 s4 s5 s6 s7 hF hj hb hd Q hg hl .inversion
  have hfl : ∀ U : Window, IsDirichletDomain U → ∀ c : ℝ, LabelFlip U c :=
    fun _ hU c => labelFlip_of hF hS hU c
  exact near_ae Q hg hr hc a1 a2
    (transfer_of hQ.field hM.field hQ.valid hM.valid (h3 hF hfl _ _ hQ hQ.avoids) (h4 _ _ hM))
    (transfer_of hM.field hQ.field hM.valid hQ.valid (h3 hF hfl _ _ hM hp) (h4 _ _ hQ))

#print axioms Gap3_plan

end CriticalFK.P1247
