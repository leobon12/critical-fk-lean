import CriticalFK.P2030Twin
import CriticalFK.P2030Rings
import CriticalFK.P2030Ends
import CriticalFK.P2067Charts
import CriticalFK.P2066
import CriticalFK.P2069Final
import CriticalFK.P2070
import CriticalFK.P2071
import CriticalFK.P2026
import CriticalFK.P2027
import CriticalFK.P2028Final
import CriticalFK.P2029
import CriticalFK.P2031
import CriticalFK.P2032
import CriticalFK.P1621Close
import CriticalFK.P1991
import CriticalFK.P1992Last
import CriticalFK.P1993Final

/-! PLAN for `P2030.TiedGap5` and, with it, for `P1899.StandardSlices`. Three open pieces, which do not use each other. All else is proved: the supply of the tied links (`TiedFamily_of`, from
`P2030Rings`, `P2030Ends`, `P2030Family`), the code e' which is good for x and y with its marks (`P2030Twin.tied_from`), and the assembly (`StandardSlices_plan`). READ FIRST `P2030Rel`, `P2030Defs`, and the head of `P2030Twin`.
Order of the argument: the chart e of x is cut again with one new list h' of requests, with new bands of the clocks. With new marks it cuts x, and with other new marks y, into the pieces of e (1). The finished pieces of P1995, used for
the pairs (x,x) and (x,y), give two codes c₁, c₂ with the list h' on which the charts settle, with groups, interfaces and rows of e. They are ONE code, since they read the same marks (2) and have the same transports (3). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S15 I01 P701 P557 P598 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P1868 (Full IsTidy)
open K13 (IsExploration)

/-- ONE LIST CUTS BOTH (`Cuts`, `P2030Defs`). Names of the callers stay, with cutoffs and ranks (they count in units of the blue perimeter, `P1995.TreeName`; φ = id: `FirstAlike` gives the same births, cells and labels at the first m addresses); the clock of y is θ s = 2^i s in the unit of y, and the
fractions of the rings are the same (`SameRings`, so g = id). Hence only the bands of the times change: h' takes for the request number j a rational band which contains the time s of the old mark and also 2^i s, and which meets no birth on the
clocks (it may depend on the point: h' is chosen after r and u; f h' and g h' depend on h', i and e only). The new mark is the affine function of the old one: f h' u = place of s in the new band, g h' u = place of 2^i s. For slices of rings the
band and mark may stay. One mark cuts one axis, a clock or a ring, in one band (`MarksSeparate`, part of `marksHaveShape`), so
each mark keeps its number and has one new place (`P887.clockBand`, `moveMarks`, `P2067.Place.unique`). `Keeps`: finitely many coordinates are changed by affine maps with slope ≠ 0, the others stay; for a list h' without usable bands take the identity (`P1548.affine_marks`, `P2068.affine_null`, `P2068.marks_ae`). A cutoff of a jump counts in the unit P, that of
y is 2^i times smaller: a jump above it in x is above it in y; its rank is counted anew (l' is chosen after r and u; for x it stays u.2). `BothCut.one`: use the link of x with itself (`link_refl`), `BothCut.two`: `TiedLink.rooted`.
`Exact` is proved for all lists by the one-surface theorems `P2135.Gap1_of`, `P2136.Gap2_of`, `P2137.Gap3_of` and `P2067.transfer`; copy the end of `P2067Plan` (`ExactCuts_plan`), with `P2067.toured`, `tree_fine`, `new_marks`, `free_of`.
Clauses `cut`, `free` of `Exact` hold for h' since addresses and numbers of requests stay (`P1629.Normal e.1`, `P2067.free_of`). First test: a time at a birth, `.start` and `.stop`, the central request, two requests with one time. Files: P2030Defs, P2067Defs, P2067Tree,
P2067Transfer, P2067Plan, P2068Density, P2136. -/
def Gap1 : Prop := Cuts

/-- THE SAME MARKS ARE READ (`SameKeys`, `P2030Defs`). c₁ and c₂ have the same list h', and at late stages their marks are `chartMarkKeys` of the finite maps of x and of y for h' (`Realized`, `P1598.marks_eq`, `P2122.marks_eq`). So show that for
large j `callerMarkKeys` agree at every request of h'. (a) Birth of the pool: the first prefix with the pool of the caller; it is read from the freshness of the prefixes, and `Settled.walk` (clause `fresh`) of both codes compares it with the one chart e.
(b) Number of the target: the least number of a target which is eligible and is not the active slot. For large j it is the number of the goal of the visit, that is the least label of the node which lies in the part (`P1337Mark`: `targetPoolIndex`
along the sequence; `P1860.Fit`, `P2078Limits`; `P2136.follows_of` leads from the address of the request to the address b < m of the tree). `FirstAlike` gives the same labels at b in x and y (`RimAlike`, `noArea`), hence the same number.
A target equal to the root or to the active slot, and a request without a caller, are excluded by admissibility (`Settled.stable`). Null sets: those of `P1860.Fit` and of `P964.Gap3_of` (the marks settle) for x and for y, over all lists h'.
Files: P2030Defs, I01DefsSlotChart, P1598Birth, P1337Mark, P2115Birth, P2117Whole (kept disks), P2136. -/
def Gap2 : Prop := SameKeys

/-- THE SAME TRANSPORTS (`SameTransports`, `P2030Defs`). An entry of `transports` has the orientation and, for each branch, the rank and the sign of its integer. Orientation and number of branches of c₁ and c₂ agree already (`Settled.branches`; `P2116.carry_of`,
`P2117.transports_of` at two regular points). Left: order and signs of the integers. Each is a difference or a sum of two readings of one slot at two interfaces, constant along a branch (`P2116.Arcs`, `BLine`). (a) Divided by the scale it converges, to a combination
of lengths of sides and rims at the first m addresses and of cuts of rings (`P1893`, `P2126`, `P1986.seen_cb`, `P2114.Gap4`). In `TiedLink` ALL these lengths of y are those of x times one factor: sides and rims by `FirstAlike` (`RimAlike`, whole nodes), the
clock by the same factor, ring slices by `SameRings`. (This fails for the links of P1995 alone, therefore the piece is new.) So different limits have the same order and the same signs in x and y. (b) Integers with equal limits, and those with limit 0, have a bounded
difference (`P2116.Free`: a combination of perimeters vanishes only with all coefficients 0), and bounded differences are the same number in both: `P2113` (`Rigid`, `Duo.rigid`) with `P2114` (`Order`). Take x and y as one family `P2115.Duo` along an ultrafilter
on the sizes where the claim fails. Files: P2030Defs, P2113Rigid, P2115Mix, P2116Arcs, P2116Free, P2116, P2117, P1986Seen, P965Assembly. -/
def Gap3 : Prop := SameTransports

/-- **`P2030.TiedGap5`** from the three pieces and named steps. -/
theorem TiedGap5_plan (s1 : CriticalFK.I01.FieldInputMeasurable) (s2 : CriticalFK.I01.PrimaryExtractionExists) (s3 : CriticalFK.I01.MosaicLimitsExist) (s4 : CriticalFK.S48.TreeExists)
    (s5 : CriticalFK.S48.FanTheorem) (s6 : CriticalFK.S02.T1_1) (s7 : CriticalFK.S02.CLE4SphereLaw) (s8 : CriticalFK.S08.P5_9) (s9 : CriticalFK.S07.P5_3) (s10 : CriticalFK.S07.P5_3_complete)
    (s11 : CriticalFK.S07.P5_7_repaired) (s12 : CriticalFK.S10.P6_1) (s13 : CriticalFK.S10.U6_1a_signs) (s14 : CriticalFK.S43.U6_1a_signs) (s15 : CriticalFK.S44.P5_3) (s16 : CriticalFK.S44.P5_3_mixed)
    (s17 : CriticalFK.S44.Q13_dense) (s18 : CriticalFK.S44.Q17_clock) (g1 : CriticalFK.P2030.Gap1) (g2 : CriticalFK.P2030.Gap2) (g3 : CriticalFK.P2030.Gap3) : CriticalFK.P2030.TiedGap5 :=
  tied_from s1 s4 s5 ⟨s9,s15,s11,s16,s17,s18⟩ (P2066.Gap1_of s4 s5) (CriticalFK.P2069.Gap4_of s4 s5 s1 s6 s8 s7 s10 s11 s12 s13 s15 s16 s17 s18 s14 s9) (P2070.Gap5_of s1 s4 s5 s2 s3) (P2071.Gap6_of s4 s5 s6 s8) g1 g2 g3

/-- **The supply of the tied links**, from named steps. -/
theorem TiedFamily_of (s1 : CriticalFK.I01.FieldInputMeasurable) (sX : CriticalFK.I01.WholeWallExhaustion) (s4 : CriticalFK.S48.TreeExists) (s5 : CriticalFK.S48.FanTheorem) (s6 : CriticalFK.S02.T1_1)
    (s7 : CriticalFK.S02.CLE4SphereLaw) (s8 : CriticalFK.S08.P5_9) (s9 : CriticalFK.S07.P5_3) (s10 : CriticalFK.S07.P5_3_complete) (s11 : CriticalFK.S07.P5_7_repaired) (t1 : CriticalFK.S07.P5_7a)
    (s12 : CriticalFK.S10.P6_1) (s13 : CriticalFK.S10.U6_1a_signs) (t2 : CriticalFK.S10.L6_8) (t3 : CriticalFK.S10.P5_7_line) (t4 : CriticalFK.S10.U6_1c_disk) (t5 : CriticalFK.S10.U6_1c_removal)
    (s14 : CriticalFK.S43.U6_1a_signs) (s15 : CriticalFK.S44.P5_3) (s16 : CriticalFK.S44.P5_3_mixed) (s17 : CriticalFK.S44.Q13_dense) (s18 : CriticalFK.S44.Q17_clock) (u1 : CriticalFK.S44.CritMap_exists)
    (u2 : CriticalFK.S44.CriticalReadout_measurable) (u3 : CriticalFK.S44.P5_7_line) (u4 : CriticalFK.S44.P5_7a) (u5 : CriticalFK.S44.Q13_chart) (u6 : CriticalFK.S44.Q13_fork) (u7 : CriticalFK.S44.Q13_fresh)
    (u8 : CriticalFK.S44.Q13_loops) (u9 : CriticalFK.S44.Q13_meet) (u10 : CriticalFK.S44.Q13_transport) (u11 : CriticalFK.S44.Q13_trunk) (u12 : CriticalFK.S44.Q16_curve) (u13 : CriticalFK.S44.Q17_law)
    (u14 : CriticalFK.S44.R_jumpNodes) : CriticalFK.P2030.TiedFamily :=
  have g3 : CriticalFK.P1899.Gap3 := CriticalFK.P2028.Gap3_of s9 s15 s11 s16 s17 s18 u6 t3 t1 u2 u13 s7 s12 s8 s14 s4 s5 u14 t2 u7 s6
  family_from s1 s7 s12.1 (P705.BothColours_of s7 s8 s12 sX) (P2026.Gap1_of s6 s7 s8 s12 s14 s4 s5 s15 u8 u9 s17 s18 u5 u7 u10 u1 u11) (P2027.Gap2_of s7 s12 t2) g3
    (P2029.Gap4_of s6 s7 s8 s12 t2 t3 s14 s4 s5 s9 t1 s11 s15 s16 s17 s18 u6 u13 u14 u7 u2) (P1991.Gap5_of s6 s7 s8 s12 s14 t3 s4 s5 s9 s11 t1 s15 s16 s17 s18 u13 u2 u6 u14 u7)
    (CriticalFK.P1992.Gap6_last s7 s6 s10 s11 t1 s8 t2 t3 s12 s13 t4 t5 u1 u2 s15 s16 u3 u4 u5 s17 u6 u7 u8 u9 u10 u11 u12 s18 u13 u14 s5 s4)
    (CriticalFK.P1993.Gap7_of s1 s4 s5 s7 s8 s12 s14 u3 u4 s9 s15 s11 s16 s17 s18 u6 u12 u13 t3 u2 u14 u7 t2 t1 t4 t5 s6 s10 s13)
    (RingsSupply_of s6 s7 s8 s12 t2 t3 s14 s4 s5 s9 t1 s11 s15 s16 s17 s18 u6 u13 u14 u7 u2) (EndsSupply_of s6 s7 s8 s12 t2 t3 s14 s4 s5 s9 t1 s11 s15 s16 s17 s18 u6 u13 u14 u7 u2)

/-- **`P1899.StandardSlices`** from the tied links and `TiedGap5` (`P1899.StandardSlices_plan`, changed). -/
theorem slices_from (hi : FieldInputMeasurable) (hv : P1621.PairReaders) (fam : TiedFamily) (g5 : TiedGap5) (g6 : P1899.Gap6) (g7 : P1899.Gap7) (e5 : P2067.ChartsNormal) : P1899.StandardSlices := by
  intro Ω₀ _ x₀ hx₀ q hq ht c i hc hl Ω Ω' _ _ _ _ x y T T' F F' L N bx bY s1 s2 hs
  have iq := hq.markov
  have hv := hv _ _ Ω Ω' x y _ _ _ _ L N bx bY
  have sxy : SameInput x y := s2.trans s1.symm
  have ex : K13.HasExploration (I01.inputLaw x) := ⟨q,by rw [show I01.inputLaw x = I01.inputLaw x₀ from s1]; exact hq⟩
  obtain ⟨S,ρ,hS,Δ,hΔ,cΔ⟩ := fam Ω₀ x₀ hx₀ q hq ht c i hc hl Ω Ω' x y T T' F F' L N bx bY s1 s2 hv hs
  obtain ⟨D,hD,cD⟩ := e5 .free Ω x T F L bx (shellBandOf c) (shellInner c) (band_compact c) (band_sub c) (shell_compact c)
  choose E hE cE hΛ using fun e => g5 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs e (D e) (hD e).1 (hD e).2.1 (hD e).2.2
  refine assemble hi hx₀ bx.1 bY.1 s1 s2 (R := TiedLink c i S ρ) (A := fun r r' => P1868.SliceAlike c i r r' ∧ (onRed r.1 → onRed r'.1))
    (F := fun p => ∃ c' b, P1629.Normal c' ∧ SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b (ptChart p.1,ptChart p.2) ∧
      P701.SameNames L N c' b (ptChart p.1,ptChart p.2)) hΔ cΔ (fun e m => (hE e m).1) ?_ ?_ |>.imp fun Λ h => ?_
  · have h1 : ∀ᵐ ω ∂x.primary.law, ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (ω,u) ∈ D e → ∃ m, (ω,u) ∈ E e m :=
      ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (cE e)
    filter_upwards [cD,h1] with ω ⟨e,he⟩ h
    refine ⟨e,?_⟩
    by_contra hn
    push Not at hn
    refine he (measure_mono_null (t := {u | (ω,u) ∈ D e ∧ ¬∃ m, (ω,u) ∈ E e m} ∪ ⋃ m, {u | (ω,u) ∈ E e m}) (fun u hu => ?_) (measure_union_null ?_ (measure_iUnion_null hn)))
    · by_cases h' : ∃ m, (ω,u) ∈ E e m
      · exact .inr (mem_iUnion.2 h')
      · exact .inl ⟨hu,h'⟩
    · exact measure_eq_zero_iff_ae_notMem.2 ((h e).mono fun u hu hu' => hu'.2 (hu hu'.1))
  · intro e m Γ hΓ hR
    obtain ⟨Λ,l1,l2,l3,l4⟩ := hΛ e S ρ hS m Γ hΓ hR
    refine ⟨Λ,l1,l2,l3,?_⟩
    have hR' : ∀ᵐ p ∂Λ, Linked c i m (ptInput x p.1) (ptInput y p.2) := (ae_of_ae_map samples_measurable.aemeasurable (l2.ae_le hR)).mono fun _ h => h.link
    filter_upwards [l4,g6 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs m Λ l1 hR',g7 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs m Λ l1 hR']
      with p ⟨e',hN,he,hb⟩ h6 h7
    have h6' := h6 e' he hb
    have h7' := h7 e' he hb
    obtain ⟨⟨⟨a1,⟨b1,w1⟩,k1⟩,a2,-⟩,⟨⟨-,⟨b2,w2⟩,k2⟩,-,-⟩,hw⟩ := he
    exact ⟨e'.1,e'.2,hN,⟨a1,a2,⟨mem_iUnion.2 ⟨b1,w1⟩,k1⟩,⟨mem_iUnion.2 ⟨b2,w2⟩,k2⟩,⟨closure (points innerWindow),inner_compact,inner_sub,fun r => (h6' r).2⟩,
      fun r => (h6' r).1,hw⟩,h7'⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    exact ⟨h1,h2,h3,h4,h5,h6,h7.mono fun r hr => ⟨hr.1.1,hr.1.2,hr.2⟩⟩

/-- **`P1899.StandardSlices`** from the three pieces and named steps. -/
theorem StandardSlices_plan (s1 : CriticalFK.I01.FieldInputMeasurable) (sX : CriticalFK.I01.WholeWallExhaustion) (s2 : CriticalFK.I01.PrimaryExtractionExists) (s3 : CriticalFK.I01.MosaicLimitsExist)
    (s4 : CriticalFK.S48.TreeExists) (s5 : CriticalFK.S48.FanTheorem) (s6 : CriticalFK.S02.T1_1)
    (s7 : CriticalFK.S02.CLE4SphereLaw) (s8 : CriticalFK.S08.P5_9) (s9 : CriticalFK.S07.P5_3) (s10 : CriticalFK.S07.P5_3_complete) (s11 : CriticalFK.S07.P5_7_repaired) (t1 : CriticalFK.S07.P5_7a)
    (s12 : CriticalFK.S10.P6_1) (s13 : CriticalFK.S10.U6_1a_signs) (t2 : CriticalFK.S10.L6_8) (t3 : CriticalFK.S10.P5_7_line) (t4 : CriticalFK.S10.U6_1c_disk) (t5 : CriticalFK.S10.U6_1c_removal)
    (s14 : CriticalFK.S43.U6_1a_signs) (s15 : CriticalFK.S44.P5_3) (s16 : CriticalFK.S44.P5_3_mixed) (s17 : CriticalFK.S44.Q13_dense) (s18 : CriticalFK.S44.Q17_clock) (u1 : CriticalFK.S44.CritMap_exists)
    (u2 : CriticalFK.S44.CriticalReadout_measurable) (u3 : CriticalFK.S44.P5_7_line) (u4 : CriticalFK.S44.P5_7a) (u5 : CriticalFK.S44.Q13_chart) (u6 : CriticalFK.S44.Q13_fork) (u7 : CriticalFK.S44.Q13_fresh)
    (u8 : CriticalFK.S44.Q13_loops) (u9 : CriticalFK.S44.Q13_meet) (u10 : CriticalFK.S44.Q13_transport) (u11 : CriticalFK.S44.Q13_trunk) (u12 : CriticalFK.S44.Q16_curve) (u13 : CriticalFK.S44.Q17_law)
    (u14 : CriticalFK.S44.R_jumpNodes) (g1 : CriticalFK.P2030.Gap1) (g2 : CriticalFK.P2030.Gap2) (g3 : CriticalFK.P2030.Gap3) : CriticalFK.P1899.StandardSlices :=
  slices_from s1 (P1621.PairReaders_of s4 s5 s6 s7 s8) (TiedFamily_of s1 sX s4 s5 s6 s7 s8 s9 s10 s11 t1 s12 s13 t2 t3 t4 t5 s14 s15 s16 s17 s18 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14)
    (TiedGap5_plan s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 g1 g2 g3) (P2031.Gap6_of s6 s7 s8 s12 s14 s4 s5 s9 s15 s11 s16 s17 s18) (P2032.Gap7_of s1 s4 s5 s6 s8) (P2067.ChartsNormal_of s4 s5 s2 s3)

end CriticalFK.P2030
#print axioms CriticalFK.P2030.TiedGap5_plan
#print axioms CriticalFK.P2030.TiedFamily_of
#print axioms CriticalFK.P2030.StandardSlices_plan
