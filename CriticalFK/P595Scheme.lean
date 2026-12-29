import CriticalFK.P595Squeeze
import CriticalFK.P595Test
import CriticalFK.P1625Test
import CriticalFK.P599Cut
import CriticalFK.P967Disks

/-! P595: from finite tests to the readout. A scheme is one reading Φ of raw blocks with a countable list of tests, and a rule
`Vis` which says, from signature and payload, that test m is a discrete copy of the spatial test q up to the slack 1/(k+1).
The limit step (`P595Squeeze`) turns a scheme into the repaired Lemma 7.20, also for moved tests. What a scheme asks about
finite maps is `Finer`, `Below`, `Above`: nothing on limits of lengths. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595
open I01

/-- Passage cost or extremal length. -/
def side (b : Bool) (v : ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ := if b then v.2 else v.1

/-- The place in the payload of test m for the cost with label a. -/
def slot (m a : ℕ) (b : Bool) : ℕ := Nat.pair m (Nat.pair a (if b then 1 else 0))

section Events
variable {Ω : Type} [MeasurableSpace Ω]

/-- What the finite block reads for test m, at stage j. -/
def stageCost (Φ : UnitReading) (x : RawSurfaceData Ω) (T : CostUnits) (c : FiniteChartCode) (b : Fin c.blocks)
    (m l : ℕ) (e : Bool) (j : ℕ) (s : Ω × MosaicMarks) : ℝ≥0∞ :=
  (((finiteJointAt x.primary (stageReaders Φ T) c j s).2.1 b).2.1 (slot m l e)).2.2.2

/-- The limit samples where the block protects the image of K and test m shows q up to 1/(k+1), seen through w ↦ z + a w. -/
def Shown (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (g : ReadChart) (x : RawSurfaceData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z a : ℂ) (K : Set ℂ) (q m k : ℕ) : Set (Ω × MosaicMarks) :=
  {s | BlockProtects g x c b ((fun w => z + a * w) '' K) s ∧
    (P1625.movedSignature z a (localSignature g x L c b s),(L.actual c b s).2) ∈ Vis m k q}

/-- `Secure` for the charts of code c with marks up to `bound`. -/
def SecureChart (Φ : UnitReading) (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω) (c : FiniteChartCode)
    (bound : ℕ) (V : Set (Ω × MosaicMarks)) (Bad : ℕ → Set (Ω × MosaicMarks)) : Prop :=
  Secure (x.primary.law.prod mosaicMarkLaw) (finiteChartEvent x.primary c bound) (stableChartEvent x.primary c bound)
    (markedReading x T) (finiteJointAt x.primary (stageReaders Φ T) c) (limitJointAt x.primary L c) V Bad

/-- Every test in K is shown by discrete tests, as finely as one likes. -/
def Finer (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (g : ReadChart) (x : RawSurfaceData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z a : ℂ) (K : Set ℂ) (q : ℕ) : Prop :=
  ∀ᵐ s ∂allChartMeasure x.primary c, BlockProtects g x c b ((fun w => z + a * w) '' K) s →
    ∃ k₀, ∀ k ≥ k₀, ∃ m, s ∈ Shown Vis g x L c b z a K q m k

/-- A shown test costs at most as much as some test of the map which contains the image of q. -/
def Below (Φ : UnitReading) (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (g : ReadChart) (x : RawSurfaceData Ω)
    (T : CostUnits) (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z a : ℂ) (K : Set ℂ) (q : ℕ) : Prop :=
  ∀ m k l e bound, ∃ q' k', TestInto z a (testCode q) (testCode q') ∧
    SecureChart Φ x T L c bound (Shown Vis g x L c b z a K q m k)
      fun j => {s | side e (surfaceValues g x T j s.1 l q' k') < stageCost Φ x T c b m l e j s}

/-- Fine shown tests cost at least as much as any given test of the map which contains the image of q. -/
def Above (Φ : UnitReading) (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (g : ReadChart) (x : RawSurfaceData Ω)
    (T : CostUnits) (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z a : ℂ) (K : Set ℂ) (q : ℕ) : Prop :=
  ∀ q' k' l e bound, TestInto z a (testCode q) (testCode q') → ∃ k₁, ∀ k ≥ k₁, ∀ m,
    SecureChart Φ x T L c bound (Shown Vis g x L c b z a K q m k)
      fun j => {s | stageCost Φ x T c b m l e j s < side e (surfaceValues g x T j s.1 l q' k')}

end Events

/-- A reading of raw blocks with a rule which finds the discrete copies of the spatial tests. -/
structure IsScheme (Φ : UnitReading) (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) : Prop where
  borel : ∀ u c b, Measurable (Φ u c b)
  loc : LocalUnitReading Φ
  rule : ∀ m k q, MeasurableSet (Vis m k q)
  units : ∀ r : ℝ, 0 < r → ∀ m k q σ u, (convertSignature r σ,convertPayload r u) ∈ Vis m k q ↔ (σ,u) ∈ Vis m k q
  squeeze : ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K → ∀ z a : ℂ, a ≠ 0 →
    ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω),
      IsSurfaceBlocks κ x T (stageReaders Φ T) L → ∀ c : FiniteChartCode, c.Separable → ∀ b, ∀ q, testSupport q ⊆ K →
        Finer Vis g x L c b z a K q ∧ Below Φ Vis g x T L c b z a K q ∧ Above Φ Vis g x T L c b z a K q

/-- The reader R: the supremum of the payload readings over all tests which are shown. -/
def schemeValue (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (l q : ℕ) (e : Bool)
    (v : LocalSignature × BlockPayload) : ℝ≥0∞ :=
  ⨆ (k) (m) (_ : v ∈ Vis m k q), (v.2.1 (slot m l e)).2.2.2

def schemeReader (Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)) (K : Set ℂ)
    (v : LocalSignature × BlockPayload) : SurfaceProfiles := fun l q =>
  let p := schemeValue Vis l (supportCoordinate K q) false v
  let d := schemeValue Vis l (supportCoordinate K q) true v
  ((p,p),(d,d))

variable {Φ : UnitReading} {Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)}

theorem schemeReader_measurable (h : IsScheme Φ Vis) (K : Set ℂ) : Measurable (schemeReader Vis K) := by
  have h1 (l q : ℕ) (e : Bool) : Measurable (schemeValue Vis l q e) := by
    refine .iSup fun k => .iSup fun m => ?_
    have h2 : Measurable fun v : LocalSignature × BlockPayload => (v.2.1 (slot m l e)).2.2.2 :=
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).snd.snd.snd
    have h3 : (fun v : LocalSignature × BlockPayload => ⨆ (_ : v ∈ Vis m k q), (v.2.1 (slot m l e)).2.2.2) =
        (Vis m k q).indicator fun v => (v.2.1 (slot m l e)).2.2.2 := by
      funext v
      by_cases hv : v ∈ Vis m k q <;> simp [hv]
    rw [h3]
    exact h2.indicator (h.rule m k q)
  exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun q =>
    ((h1 l _ false).prodMk (h1 l _ false)).prodMk ((h1 l _ true).prodMk (h1 l _ true))

theorem schemeReader_units (h : IsScheme Φ Vis) (K : Set ℂ) (r : ℝ) (hr : 0 < r) (σ : LocalSignature) (u : BlockPayload) :
    schemeReader Vis K (convertSignature r σ,convertPayload r u) = schemeReader Vis K (σ,u) := by
  have h1 (l q : ℕ) (e : Bool) : schemeValue Vis l q e (convertSignature r σ,convertPayload r u) =
      schemeValue Vis l q e (σ,u) := by
    simp only [schemeValue, h.units r hr]
    rfl
  funext l q
  simp only [schemeReader, h1]

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {L : BlockLimits Ω}

theorem marked_aemeasurable (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) :
    AEMeasurable (markedReading x T) (x.primary.law.prod mosaicMarkLaw) := by
  refine (P599.Cut.markedInput_aemeasurable κ x hx.1).prodMk (Measurable.aemeasurable ?_)
  exact measurable_pi_iff.2 fun g => (hx.2.2.1 g).2.1.comp measurable_fst

theorem surface_stable (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) (c : FiniteChartCode) (bound : ℕ) :
    Stable (x.primary.law.prod mosaicMarkLaw) (finiteChartEvent x.primary c bound) (stableChartEvent x.primary c bound)
      (markedReading x T) (finiteJointAt x.primary (stageReaders Φ T) c) (limitJointAt x.primary L c) := by
  have hr := marked_aemeasurable hx
  obtain ⟨h1, _, _, h4, _, h6, h7⟩ := hx
  have hB := h6.2.2 c bound
  exact ⟨fun z hz => hz, hB.1, isFiniteMeasure_restrict.1 hB.2.1, hr,
    P599.Cut.finiteJoint_measurable P967.cut_borel P967.readout_borel κ x h1 _ h4 c,
    P599.Cut.limitJoint_measurable κ x h1 L h6.1 h6.2.1 c, h7 c bound⟩

/-- One component of the moved profile, as a number read from the marked reading. -/
def target (g : ReadChart) (z a : ℂ) (q l : ℕ) (e : Bool) (r : MarkedReading) : ℝ≥0∞ :=
  ⨆ (q') (_ : TestInto z a (testCode q) (testCode q')), if e then (r.2 g l q').2.1 else (r.2 g l q').1.1

theorem target_measurable (g : ReadChart) (z a : ℂ) (q l : ℕ) (e : Bool) : Measurable (target g z a q l e) := by
  refine .iSup fun q' => .iSup fun _ => ?_
  have h : Measurable fun r : MarkedReading => r.2 g l q' :=
    (measurable_pi_apply q').comp ((measurable_pi_apply l).comp ((measurable_pi_apply g).comp measurable_snd))
  cases e
  · simpa using h.fst.fst
  · simpa using h.snd.fst

theorem scheme_value (h : IsScheme Φ Vis) {g : ReadChart} (hg : g ≠ .finite) {K : Set ℂ} (hK : IsCompact K) (z : ℂ) {a : ℂ}
    (ha : a ≠ 0) (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks)
    {q : ℕ} (hq : testSupport q ⊆ K) (l : ℕ) (e : Bool) : ∀ᵐ s ∂allChartMeasure x.primary c,
      BlockProtects g x c b ((fun w => z + a * w) '' K) s →
        schemeValue Vis l q e (P1625.movedSignature z a (localSignature g x L c b s),(L.actual c b s).2) =
          target g z a q l e (markedReading x T s) := by
  obtain ⟨hF, hB, hA⟩ := h.squeeze g hg K hK z a ha κ Ω x T L hx c hc b q hq
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hF := (ae_allCharts x.primary c _).1 hF bound
  have hS := surface_stable hx c bound
  have := (P1290.nice_joint c).bo
  have := (P1290.nice_joint c).pm
  let ν := x.primary.law.prod mosaicMarkLaw
  let f : ℕ → BlockJoint c → ℝ≥0∞ := fun m X => ((X.2.1 b).2.1 (slot m l e)).2.2.2
  have hf (m : ℕ) : Continuous (f m) := by
    have h1 : Continuous fun X : BlockJoint c => X.2.1 b := (continuous_apply b).comp continuous_snd.fst
    have h2 : Continuous fun X : BlockJoint c => (X.2.1 b).2.1 (slot m l e) := (continuous_apply _).comp h1.snd.fst
    exact h2.snd.snd.snd
  have hW0 (q' k' j : ℕ) : Measurable fun s : Ω × MosaicMarks => side e (surfaceValues g x T j s.1 l q' k') := by
    have h1 : Measurable fun s : Ω × MosaicMarks => surfaceValues g x T j s.1 l q' k' :=
      (measurable_pi_apply k').comp ((measurable_pi_apply q').comp ((measurable_pi_apply l).comp
        (((hx.2.2.1 g).1 j).comp measurable_fst)))
    cases e
    · simpa [side] using h1.fst
    · simpa [side] using h1.snd
  -- the profiles of the map are the suprema of the limits
  have hlow (s : Ω × MosaicMarks) (q' : ℕ) :
      (if e then ((markedReading x T s).2 g l q').2.1 else ((markedReading x T s).2 g l q').1.1) =
        ⨆ k', liminf (fun j => side e (surfaceValues g x T j s.1 l q' k')) atTop := by cases e <;> rfl
  have hup : ∀ᵐ s ∂ν.restrict (stableChartEvent x.primary c bound), ∀ q',
      (⨆ k', limsup (fun j => side e (surfaceValues g x T j s.1 l q' k')) atTop) =
        if e then ((markedReading x T s).2 g l q').2.1 else ((markedReading x T s).2 g l q').1.1 := by
    refine ae_restrict_of_ae ?_
    have h1 : ∀ᵐ s ∂ν, ∀ a q, (surfaceProfiles g x T s.1 a q).1.1 = (surfaceProfiles g x T s.1 a q).1.2 ∧
        (surfaceProfiles g x T s.1 a q).2.1 = (surfaceProfiles g x T s.1 a q).2.2 :=
      Measure.quasiMeasurePreserving_fst.ae (hx.2.2.1 g).2.2.2
    filter_upwards [h1] with s hs q'
    cases e
    · exact ((hs l q').1).symm
    · exact ((hs l q').2).symm
  have hupper : ∀ᵐ s ∂ν.restrict (stableChartEvent x.primary c bound), ∀ m k, s ∈ Shown Vis g x L c b z a K q m k →
      f m (limitJointAt x.primary L c s) ≤ target g z a q l e (markedReading x T s) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun k => ?_
    obtain ⟨q', k', hi, hs⟩ := hB m k l e bound
    refine hS.upper (target_measurable g z a q l e) (hf m) (fun j => (hW0 q' k' j).aemeasurable) hs ?_
    filter_upwards [hup] with s hs
    exact (le_iSup (fun k' => limsup (fun j => side e (surfaceValues g x T j s.1 l q' k')) atTop) k').trans
      ((hs q').le.trans (le_iSup₂ (f := fun q' (_ : TestInto z a (testCode q) (testCode q')) =>
        if e then ((markedReading x T s).2 g l q').2.1 else ((markedReading x T s).2 g l q').1.1) q' hi))
  have hlower := hS.lower (target_measurable g z a q l e) hf
    (W := fun i j s => if TestInto z a (testCode q) (testCode i.unpair.1) then
      side e (surfaceValues g x T j s.1 l i.unpair.1 i.unpair.2) else 0)
    (V := fun m k => Shown Vis g x L c b z a K q m k)
    (Prot := {s | BlockProtects g x c b ((fun w => z + a * w) '' K) s})
    (fun i j => by
      by_cases hi : TestInto z a (testCode q) (testCode i.unpair.1)
      · simpa only [hi, ite_true] using (hW0 _ _ j).aemeasurable
      · simpa only [hi, ite_false] using aemeasurable_const)
    (fun i => by
      by_cases hi : TestInto z a (testCode q) (testCode i.unpair.1)
      · obtain ⟨k₁, hk⟩ := hA i.unpair.1 i.unpair.2 l e bound hi
        refine ⟨k₁, fun k hk' m => ?_⟩
        simp only [hi, ite_true]
        exact hk k hk' m
      · refine ⟨0, fun k _ m => ?_⟩
        simpa only [hi, ite_false, not_lt_zero, ofPred_false] using secure_empty _)
    hF (Eventually.of_forall fun s => by
      refine iSup₂_le fun q' hi => ?_
      rw [hlow]
      refine iSup_le fun k' => le_iSup_of_le (Nat.pair q' k') ?_
      simp only [Nat.unpair_pair, hi, ite_true, le_refl])
  filter_upwards [hupper, hlower] with s h1 h2 hp
  refine le_antisymm (iSup_le fun k => iSup_le fun m => iSup_le fun hm => h1 m k ⟨hp, hm⟩) ((h2 hp).trans ?_)
  exact iSup_mono fun k => iSup_mono fun m => iSup_mono' fun hm => ⟨hm.2, le_rfl⟩

theorem scheme_reads (h : IsScheme Φ Vis) {g : ReadChart} (hg : g ≠ .finite) {K : Set ℂ} (hK : IsCompact K) (z : ℂ) {a : ℂ}
    (ha : a ≠ 0) (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) :
    ∀ᵐ s ∂allChartMeasure x.primary c, BlockProtects g x c b ((fun w => z + a * w) '' K) s →
      schemeReader Vis K (P1625.movedSignature z a (localSignature g x L c b s),(L.actual c b s).2) =
        movedProfiles z a K (surfaceProfiles g x T s.1) := by
  have hq (q : ℕ) : testSupport (supportCoordinate K q) ⊆ K := P705.support_coordinate K q
  have h1 := ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun e =>
    scheme_value h hg hK z ha hx hc b (hq q) l e
  have h2 : ∀ᵐ s ∂allChartMeasure x.primary c, ∀ a q, (surfaceProfiles g x T s.1 a q).1.1 =
      (surfaceProfiles g x T s.1 a q).1.2 ∧ (surfaceProfiles g x T s.1 a q).2.1 = (surfaceProfiles g x T s.1 a q).2.2 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (hx.2.2.1 g).2.2.2)
  filter_upwards [h1, h2] with s h1 h2 hp
  funext l q
  have e1 := h1 q l false hp
  have e2 := h1 q l true hp
  change ((_, _), (_, _)) = movedTest z a (surfaceProfiles g x T s.1 l) (supportCoordinate K q)
  rw [e1, e2]
  have h3 (q' : ℕ) := h2 l q'
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [target, movedTest, Prod.fst_iSup, Prod.snd_iSup, ite_true, Bool.false_eq_true, ite_false, markedReading, h3]

end Surface

/-- For z = 0, a = 1 nothing moves. -/
theorem still_places {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) :
    P1625.movedSignature 0 1 (localSignature g x L c b s) = localSignature g x L c b s := by
  have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
  have ha : P701.affineSphere 0 1 = id := by rw [P701.affineSphere, hi]; exact OnePoint.map_id
  have h1 : P1625.movedPlaces 0 1 (blockPlaces g x c b s) = blockPlaces g x c b s := by
    rw [P1625.moved_chart_places 0 one_ne_zero, ha]; rfl
  simp only [P1625.movedSignature, localSignature, h1]

/-- A scheme gives the repaired Lemma 7.20 with the moved clause. -/
theorem IsScheme.moving {Φ : UnitReading} {Vis : ℕ → ℕ → ℕ → Set (LocalSignature × BlockPayload)} (h : IsScheme Φ Vis) :
    P701.MovingReadout := by
  have hm : P1625.IsMovedReading Φ := by
    intro g hg K hK
    refine ⟨schemeReader Vis K, ⟨fun _ _ => schemeReader_measurable h K,
      fun r hr _ _ σ u => schemeReader_units h K r hr σ u, ?_⟩, ?_⟩
    · intro κ Ω _ x T L hx c hc b
      have hi : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
      filter_upwards [scheme_reads h hg hK 0 one_ne_zero hx hc b] with s hs hp
      rw [hi, image_id, still_places] at hs
      rw [hs hp]
      exact (P556.moved_eq (Homeomorph.refl _) (fun w => by simp) hK _ _ _ (fun _ _ => rfl) T).symm
    · intro z a ha κ Ω _ x T L hx c hc b
      exact scheme_reads h hg hK z ha hx hc b
  exact ⟨Φ, profile_of_moved h.borel h.loc hm, hm⟩

end CriticalFK.P595
