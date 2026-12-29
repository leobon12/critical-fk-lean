import CriticalFK.P567Assembly
import CriticalFK.P567TransportEnd
import CriticalFK.P570Covers

/-! P567: the plan of Lemma 9.6 before counting (pp.161--167). The definitions are in `P567Defs`; the assembly is proved
(`P567Local`, `P567Success`, `P567Gain`, `P567Effect`, `P567Choice`, `P567Assembly`), and so are the reference measure and the transports
(`P567Shift`, `P567Transport*`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

/-- Cameron--Martin for the reference measure of the fields: `ShiftFormula`. Three area marks of a critical sphere put at
0, 1, ∞ and the unnormalized height e^{2t} dt make the shift formula exact, without a barrier and without a normalization.
Route: the maximum sampler with Lebesgue height and Lebesgue position is translation invariant; restricted to {maximum < K}
it is a mixture of slab samplers, for which `P354.SlabGaussianFormula_of` is the formula; let K → ∞ (monotone). A test
function off 0 and ∞ but charging a neighbourhood of 1 is excluded; the passage between cylinder and plane with the mark 1
is the resampling clause of ST2 (`P1433`: `keeps_place`, `pcrit_swap`, `good_shape`; `P266.limit_law`), the energy and the
pairing are conformally invariant (`P354Potential`, `P355Energy`). The auxiliary field is an independent factor and does not
move. Test: f = 0 gives 1; the coefficient 2 in e^{2t} is 3 marks times 2 minus the charge 4. -/
def Gap1 : Prop := ShiftFormula

/-- The explicit density of (limit, height) for every ordinary extraction: `PalmFormula`. The finite laws are
palmWeight = perimeterDensity(P,k) normalizedZ(n+1) / (4(n+1) f(k) f(k')) on a counting measure. With u = lim k/P and
e^{2t} = lim of the area, exp(-k/P-P/k) gives exp(-u-1/u), the ring weights and the partition function are regularly varying
(S03.E3_1a, S03.E3_1b) and give a power of u and an exponential of t; the marked spheres converge with the loop chosen by
counting. The general comparison of finite and limit laws is in `P539Weights` (`weights`, `ordinaryLaw_quot`),
`P539.density_limit`, `P539Read`, S09.P5_16, S09StatementsSampling; uniform integrability at u → 0 and u → ∞ comes from the
factor exp(-u-1/u). The class statement of `IsOrdinaryExtraction` alone does not give a density. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → PalmFormula x

/-- Stability of the density of the fields: from the explicit formula of (limit, height), `FieldStable`. Equivalence with
`refFields` is `P1451.ordinary_class` and equivalence of Gaussian and weighted Lebesgue heights. Given (h, J) the density is a
sum over the loops of J which separate 0 from ∞ and have the right colour (`P705.paintedKernel`, `P513.fieldLaw_eq`), of
c e^{bt} u^p exp(-u-1/u) with u = length * e^t. A recipe in a disk of radius ≤ e^{-aN} changes the area by at most
e^{2M} times the area of the disk (`P569Area`: `area_change`, `small_balls`) and the length of a loop by at most e^M times its
length in the disk; both are uniformly small, since area and length have no atoms. All terms are positive and finitely many
loops carry 3/4 of the sum up to small probability (convergence of the sum), so the sum falls by less than a factor 2.
G N is empty for the finitely many N at which a shell with centre in K can reach a mark. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → PalmFormula x →
    FieldStable x

/-- The kernels of hole, exterior and plateau after a shift: `RegionKernels`. The profiles of the closed hole region and of
compacts outside the closed disk do not see f = 0 there, the plateau sees the constant b, and disjoint regions are independent
given the fields. For compacts: `P545` (`Carrier.local_on`, `ker_change`, `ker_smooth`, `products`, `kernel_eq`; plan
P545.Gap1 is still open), S16.P8_9, I01.L8_8_ordinary_actual, I01.OrdinaryProfileProducts_actual. The exterior also has tests
with unbounded support; they are limits of the third mark: exhaust by compacts and use that the profile of a test is a
supremum over shrinking buffers. A.e. statements pass to F + f and F + b by
`P513.OrdinaryHeightQuasiInvariant_of` and `P353.FullShiftStability_of`. -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), RegionKernels x.val ξ

/-- Events near the prototype ring keep positive probability when a small whole wall is required: `SmallWalls`, uniformly in
the offset i and in the event. The marks 0 and 1 are typical area points: resample them (the mark at ∞ stays), which is an
affine change of the chart. With high conditional probability some disk of a wall around the image of the ring avoids the new
marks, for a range of new positions (z,a) of positive probability. There I01.OrdinaryKernelConversion gives the same kernel as
in the prototype place on `smallWall`, and the zoomed fields have the class of the prototype fields (`P545.nu_change`,
`P568`/`P1451.field_comparison`); absolute continuity of the FIELD laws only is uniform in i and in the event. Needed because
the locality ball of U9_4a_actual contains the marks. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), SmallWalls x.val ξ

/-- Shortcuts with one local success law in all mark-free places: `Able`. Cutoffs a, A from I01.OrdinaryShortcutCutoffs; the
finite cap geometry as in `P566.Gap1` (P1464), here with V a slim convex neighbourhood of the rectangle and with balls that
stick out of V; measurable selection of ends and certificate as in `P566.Gap2`, `P566.Gap4` (P1465, P1467). `SmallWalls`
applied to the event read from the profiles gives mass inside a whole wall in the ball of radius 8 around 10, which avoids
the marks; there the kernel is one function of the fields on the ball, and I01.OrdinaryKernelConversion (offsets 0 and l)
carries the event to every place s with label l. Outside walls the events are empty and χ = 0 (walls are local:
S10.P6_1). Metric scaling: S18.E9_4_metric. -/
def Gap6 : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), SmallWalls x.val ξ.val →
    ∀ (c₁ : ℝ≥0) (d δ p : ℝ), 0 < d → 0 < δ → d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 → 0 < p → p < 1 →
    ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ e : ℝ, 0 < e → ∃ (r : CapShape) (p₂ : ℝ), r.Geometry ∧ 0 < p₂ ∧
      ∀ l : ℤ, ENNReal.ofReal p ≤ x.val.law (ordinaryShortcutEvent x.val ξ D d δ c₁ l) → Able x.val ξ D c₁ r a A e p₂ l

/-- Amplification by many compartments and heights (S18.U9_4b), uniform in the local law χ, a statement on fields only. The
field law is equivalent to a full plane field with a Gaussian height and an independent auxiliary field
(`P1451.ordinary_class`, `P1604`). Put M small disjoint disks with relative buffers into the ring; given the field outside the
buffers the fields in the disks are independent, and up to a small number of disks the harmonic parts are bounded
(`P348Pair.pair_shift`, `P348.shift_bound`, `P53`). In a disk some b of a finite grid puts the local height into the range of
the prototype, so χ has conditional mean at least p' = p'(p) there; p' depends neither on M nor on s nor on χ. Take
(1-p')^(M/2) < q/2; then m only translates the grid H. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (p q : ℝ), 0 < p → 0 < q →
    ∃ (M : ℕ) (z : Fin M → ℂ) (s : ℝ), Packed z s ∧ ∀ m : ℕ, ∃ H : Finset ℚ,
      ∀ χ : S15.LocalPair nest → ℝ≥0∞, Measurable χ → (∀ v, χ v ≤ 1) →
        ENNReal.ofReal p ≤ ∫⁻ F, χ (S15.zoomPair nest 10 1 0 F.1 F.2) ∂fieldLaw x.val →
        ∫⁻ F, ∏ j, ∏ b ∈ H, (1 - χ (S15.zoomPair nest (10 + z j) s (m * Real.log 2) (shift F.1 (b:ℝ)) F.2)) ∂fieldLaw x.val ≤
          ENNReal.ofReal (q/2)

/-- The metric effect of the recipes (pp.163--167), a statement on fields and the reference metric only, no maps. Finite
templates: entry and exit arcs on the circle of radius 2, two disjoint tubes to the two balls of a compartment, walls elsewhere
(S18.U9_4c, S18.U9_4c_plateaux, S18.U9_4d_positive_centers); f is the height b near closure V. `Reg` bounds the
distances across the ring and around it, tubes, wall margins and the pairings, in units of the label (`P569.metric_change`,
`P546Mesh`, S18.E9_4_metric); it exists by `P1451.uniform_small`-type compactness, scale invariance and
`P568`-type comparison of shells with the prototype. The offset m comes from S18.E9_6, before the heights H. Effect: the
detour through the compartment is cheaper than a crossing of the hole (S18.E9_7, E9_7_geometric, E9_8), so every new shortest
path uses the lowered tubes; itinerary S18.U9_4e_finite_itinerary, S18.U9_4e_chamber; between the last point in one ball and the
first point in the other the recipe is ≥ b. The choice depends on F and the anchors by a measurable selection of a visiting
shortest path. -/
def Gap8 : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (a A e η : ℝ) (r : CapShape)
      (M : ℕ) (z : Fin M → ℂ) (s : ℝ), 0 < a → a < A → 0 < e → e ≤ a/16 → 0 < η → r.Geometry → Packed z s →
    ∃ (m : ℕ) (B a' dm : ℝ), 0 < B ∧ 0 < a' ∧ 0 < dm ∧ ∀ H : Finset ℚ,
      ∃ (L : Layout) (comp : Fin (L.count+1) → Fin M) (bin : Fin (L.count+1) → Fin r.bins)
        (Reg : Set (S15.LocalPair shellWindow)) (M₀ : ℝ), L.Admissible ∧ (∀ α, L.slot α = comp α) ∧
        (∀ α, L.region α = (fun w => z (comp α) + s * w) '' r.V (bin α)) ∧ MeasurableSet Reg ∧
        fieldLaw x.val {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal η ∧
        Works x.val ξ D r a A e z s m B a' dm H L comp bin Reg M₀

theorem L9_6_shells_actual_plan (h1 : CriticalFK.P567.Gap1) (h2 : CriticalFK.P567.Gap2) (h3 : CriticalFK.P567.Gap3)
    (h4 : CriticalFK.P567.Gap4) (h5 : CriticalFK.P567.Gap5) (h6 : CriticalFK.P567.Gap6) (h7 : CriticalFK.P567.Gap7)
    (h8 : CriticalFK.P567.Gap8) (hdens : CriticalFK.I01.L9_5_density_actual)
    (hin : CriticalFK.I01.OrdinaryShortcutInput) (hreal : CriticalFK.I01.OrdinaryProposalRealization_repaired) :
    CriticalFK.I01.L9_6_shells_actual := by
  intro ξ D hD Ω _ _ x hu h0 hfin hgap
  refine ⟨1/4, by norm_num, fun q hq => ?_⟩
  have hx := x.property.1
  obtain ⟨c₁, d, δ, p, -, hcC, hd, hδ, hsize, hp, hp1, hlab⟩ := shortcut_labels_of hdens ξ D hD Ω x hu h0 hfin hgap
  obtain ⟨hE, hpos, hreg⟩ := P570.regular_ae (P570.coverInput_of hin) hD x hfin
  obtain ⟨a, A, ha, haA, hcap⟩ := h6 ξ D hD Ω x (h5 Ω x ξ.val) c₁ d δ p hd hδ hsize hp hp1
  set C : ℝ≥0 := ((x.val.comparison ξ D).C 0).toNNReal with hCdef
  have hc : c₁ < C := by
    rw [← ENNReal.coe_lt_coe, hCdef, ENNReal.coe_toNNReal hfin.ne]; exact hcC
  have hc' : (0:ℝ) < C - c₁ := sub_pos.2 (by exact_mod_cast hc)
  have hC0 : (0:ℝ) < C := lt_of_le_of_lt c₁.coe_nonneg (by exact_mod_cast hc)
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (show 0 < a/16 by positivity) (show 0 < ((C:ℝ) - c₁) * a / (16 * C) by positivity))
  obtain ⟨r, p₂, hr, hp₂, hable⟩ := hcap e he
  obtain ⟨M, z, s, hz, hamp⟩ := h7 Ω x p₂ q hp₂ hq
  obtain ⟨m, B, a', dm, hB, ha', hdm, hH⟩ := h8 ξ D hD Ω x a A e (q/2) r M z s ha haA he
    (he'.le.trans (min_le_left _ _)) (by positivity) hr hz
  obtain ⟨H, hampH⟩ := hamp m
  obtain ⟨L, comp, bin, Reg, M₀, hL, hslot, hregion, hRm, hR, hW⟩ := hH H
  exact shells hx hreal hc hE hpos hreg hr ha he (he'.trans_le (min_le_right _ _)) hB ha' hdm hq hz.2.1
    (fun j v hv => by
      obtain ⟨a1, a2⟩ := hz.2.2.1 j hv
      exact ⟨by linarith, by linarith⟩)
    hampH ((hlab m).mono fun N ⟨G, g1, g2⟩ => ⟨G, g1, fun i hi => hable _ (g2 i hi)⟩) hL hslot hregion hRm hR hW
    (transport_of h1 hx (h3 Ω x.val hx (h2 Ω x.val hx)) (h4 Ω x ξ.val) hL)

end CriticalFK.P567

#print axioms CriticalFK.P567.L9_6_shells_actual_plan
