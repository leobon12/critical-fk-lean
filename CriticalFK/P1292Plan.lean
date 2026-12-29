import CriticalFK.P1292FiniteDefs
import CriticalFK.P1342Joined

/-! Three independent finite obligations for P559.Gap4. Closedness,
measurability, root-sign removal, zero roots and the measure assembly are proved. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1292
open I01

/-- Relate the two
images of each original disk dart and extend occurrence numbers by
P1118.Fit.names. Use P1118.exact_loopMatch and P659.birthMap_key to
transport loop and positive birth coordinates in localizedDiskSeeds.
The cap's outside loop is excluded; no descendant recursion belongs here. -/
def Gap1 : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)),
    Function.Injective D.dart → P659.Located D →
    ∀ J : JoinedDisk D.filling.1 D.filling.2, joinedDisk D.filling.2 = some J →
      ∃ S : P659.Across (J.sample, localizedDiskSeeds x D J) x,
        P659.Marked S (!D.blue) ∧ P659.DiskRel S.rel J.interior D

/-- Apply P659.fresh_related, children_related and descend_related; compare
callerNode's source, path, area, raw labels and order using CallerRel.
Complete the direction argument for zero-perimeter face children:
P659.detached_direction currently treats positive perimeter only.
Zero children have empty target rims; absent addresses must agree too. -/
def Gap2 : Prop :=
  ∀ (k l : ℕ) (x : FiniteSample k) (y : FiniteSample l)
    (S : P659.Across x y) (twist : Bool), P659.Marked S twist →
    ∀ (D : EmbeddedDisk (ST1.representative x.1.1))
      (E : EmbeddedDisk (ST1.representative y.1.1)),
      P659.DiskRel S.rel D E → E.blue = (twist ^^ D.blue) →
      Function.Injective D.dart → Function.Injective E.dart →
      P659.Located D → P659.Located E →
      ∀ (s : Bool) (P unit : ℝ) (a : S12.Address), a ≠ [] →
        callerTree x (freshCaller x D s) P unit a =
          callerTree y (freshCaller y E s) P unit a

/-- Unfold blockEntry,
actualBlockDisk, actualBlockAtom and query zero in blockPayload. Use
P1118.disk_place/At.fit and P659.event_located through mosaic descent.
Fresh entries are literal freshCaller values, with the same filling and
localized tape as the payload. Missing ranks use the empty point disk.
This is an identity of the input readers, not covariance of their trees. -/
def Gap3 : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
    c.Realized x P m → ∀ (b : Fin c.blocks) (i : ℕ) (r : LocalReading c b),
      match blockEntry c b x P m i with
      | none => payloadTree (actualBlockPair c b x P m r).2 i 0 = S12.emptyPrimary
      | some e => e.fresh = true →
          e = freshCaller x.2.1 e.disk e.positive ∧
          Function.Injective e.disk.dart ∧ P659.Located e.disk ∧
          payloadTree (actualBlockPair c b x P m r).2 i 0 =
            localFreshTree x.2.1 e.disk P (pairAreaUnit P)

theorem localFreshTree_eq (h1 : Gap1) (h2 : Gap2)
    {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1))
    (hi : Function.Injective D.dart) (hl : P659.Located D)
    (s : Bool) (P unit : ℝ) (a : S12.Address) (ha : a ≠ []) :
    localFreshTree x D P unit a = callerTree x (freshCaller x D s) P unit a := by
  cases hj : joinedDisk D.filling.2 with
  | none =>
    have hp : D.filling.1 = 0 := by
      by_contra hn
      obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ (Nat.pos_of_ne_zero hn) D.filling.2
      rw [hj] at hJ
      cases hJ
    rw [localFreshTree, hj, freshTree_zero x D hi hp s P unit a ha]
    rfl
  | some J =>
    obtain ⟨S, hM, hD⟩ := h1 k x D hi hl J hj
    have hblue : D.blue = (!D.blue ^^ J.interior.blue) := by
      change D.blue = (!D.blue ^^ true)
      cases D.blue <;> rfl
    have he := h2 _ _ (J.sample, localizedDiskSeeds x D J) x S (!D.blue) hM
      J.interior D hD hblue (P1118.joined_injective J) hi
      (P659.cap_located (P1118.joined_exact hj)) hl true P unit a ha
    simpa only [localFreshTree, hj] using
      he.trans (freshTree_sign x D true s P unit a ha)

theorem realized_equalizer (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (hc : c.Separable) (j : ℕ) (z : Ω × MosaicMarks)
    (hz : c.Realized (p.finite j z.1) (p.scale j) z.2) (b : Fin c.blocks) :
    finiteJointAt p F c j z ∈ freshEqualizer c b := by
  intro i hi a ha
  have hd := h3 c hc (p.finite j z.1) (p.scale j) z.2 hz b i (F j c b)
  change payloadTree (actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)).2 i 0 a =
    (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map
      (fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
        (pairAreaUnit (p.scale j)))).getD S12.emptyPrimary) a
  change (signedMode _ (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map
    (callerMode (p.finite j z.1).2.1)).getD freshMode)).1 = true at hi
  cases he : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i with
  | none =>
    simp only [he] at hd
    rw [hd]
    rfl
  | some e =>
    simp only [he, Option.map_some, Option.getD_some, signedMode, callerMode_fst] at hi
    simp only [he] at hd
    obtain ⟨hfresh, hinj, hloc, htree⟩ := hd hi
    simp only [Option.map_some, Option.getD_some]
    rw [htree, localFreshTree_eq h1 h2 _ e.disk hinj hloc e.positive _ _ a ha]
    conv_rhs => rw [hfresh]

theorem finiteSupport_of (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel) : FiniteSupport := by
  intro hf _ Ω _ p F L hp c hsep b bound j
  have hm := finiteJoint_measurable hr hc hf p F L hp c j
  have hC := (equalizerRegular_of c b).2.compl
  change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j)
    (freshEqualizer c b)ᶜ = 0
  rw [Measure.map_apply hm hC, finiteChartMeasure, Measure.restrict_apply (hm hC)]
  have he : (finiteJointAt p F c j ⁻¹' (freshEqualizer c b)ᶜ) ∩
      finiteChartEvent p c bound j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.1 (realized_equalizer h1 h2 h3 p F c hsep j z hz.2.2 b)
  rw [he, measure_empty]

theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel) : P559.Gap4 :=
  Gap4_outline equalizerRegular_of (finiteSupport_of h1 h2 h3 hr hc)

#print axioms Gap4_plan
end CriticalFK.P1292
