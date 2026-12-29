import CriticalFK.P1831Predict
import CriticalFK.P1832Transfer
import CriticalFK.K13Borel

/-! P1831. The tree of a surface with an exploration (`K13.IsExploration`) is settled, from five statements: finite histories are
measurable, the limit history is measurable, the scenes converge, the start converges, and two explorations with the same limit history
have the same tree (`tree_settled_of`). The definitions of the limit history are those of `P1832Hist` (P1832), copied, because that file
is still being written. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704 K13

/-- The loop with trace S encloses the disk of a positive node with direction bit s. -/
def HasSign (v : Input) (s : Bool) (S : Set Sph) : Prop :=
  ∃ a p, nodeAt v a = some p ∧ signOf p = (true,s) ∧ frontier (frame v.2.1.1.1 '' placed v a) = S

/-- The loops with sign s, in the chart `marks`. -/
def signed (v : Input) (s : Bool) : ST3.LoopCollection where
  multiplicity a := if HasSign v s a.val.trace then (framed v.2.1.1.1).2.multiplicity a else 0
  locallyFinite ε hε := ((framed v.2.1.1.1).2.locallyFinite ε hε).subset fun a h => by
    refine ⟨h.1, fun h0 => h.2 ?_⟩
    simp [h0]

/-- Label number i of a node, 0 if there is none. -/
def labelOf (p : S12.PrimaryNode) (i : ℕ) : ℝ := (p.2.2.2.2.2.2.2.1 i).elim (fun _ => 0) id

/-- Seeds which a tree shows: the source of a fresh node, and the places of its targets counted from the source. Other addresses show e. -/
def limitPool (T : S12.PrimaryInput) (e : Pool) : Pool := fun a =>
  match T a with
  | .inl _ => e a
  | .inr p => if sourceOf p = 0 then e a else (sourceOf p,fun i => Int.fract (labelOf p i - sourceOf p))

/-- The limit of `P704.history`: area, area of the blue side, central loop, signed loops, mass, pools. -/
def limitScene (v : Input) (e : Pool) : P704.History :=
  let area : ST1.AreaMeasure := (framed v.2.1.1.1).1.2
  (((area,area.toFiniteMeasure.restrict (frame v.2.1.1.1 '' S08.sideDomain v.2.1.1.2.1 v.2.1.1.2.2)),
    (v.2.1.1.2.1.map (frame v.2.1.1.1),(signed v true,signed v false))),(Real.exp (2 * v.2.1.2),limitPool v.1 e))

/-- The limit of `P1831.history`; ρ is the root point of the exploration. -/
def limitHistory (v : Input) (e : Pool) (ρ : Sph) : History := (limitScene v e,ρ)

/-! The five statements. -/

/-- Finite histories are random variables. -/
def FiniteMeasurable : Prop := ∀ P : ℝ, Measurable fun q : PalmSample × Pool => history P q.1 q.2

/-- For a surface: q is an exploration, and the finite maps are near the identity in the chart of the marks. -/
structure Explored {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind) (x : RawSurfaceData Ω) (q : Kernel Input Data) : Prop where
  surface : IsSurface κ x
  near : MarksNear x
  tour : IsExploration q (inputLaw x)

/-- Φ holds for every surface with an exploration. -/
def ForExplored (Φ : ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Kernel Input Data → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel Input Data), Explored κ x q → Φ Ω x q

def SceneMeasurable : Prop := ForExplored fun _ _ x _ =>
  AEMeasurable (fun w : Input × Pool => limitScene w.1 w.2) ((inputLaw x).prod poolLaw)

def ScenesConverge : Prop := ForExplored fun _ _ x _ =>
  P1832.SubLimit (pooledLaw x) (P704.historyAt x) fun p => limitScene (surfaceInput x p.1) p.2

def StartConverges : Prop := ForExplored fun Ω _ x q => ∃ ρ : Ω → Sph, AEMeasurable ρ x.primary.law ∧
  P1832.SubLimit x.primary.law (fun j ω => startPoint (x.primary.finite j ω)) ρ ∧
  x.primary.law.map (fun ω => (surfaceInput x ω,ρ ω)) = (inputLaw x ⊗ₘ q).map fun r => (r.1,r.2.2)

/-- The same limit history, the same tree. -/
def SameTree : Prop := ForExplored fun _ _ x q => ∃ S : Set (Input × Data), (∀ᵐ r ∂(inputLaw x ⊗ₘ q), r ∈ S) ∧
  ∀ r ∈ S, ∀ r' ∈ S, ∀ e e', limitHistory r.1 e r.2.2 = limitHistory r'.1 e' r'.2.2 → r.1.1 = r'.1.1

/-! The assembly. -/

/-- The histories of different limits are separated by countably many Borel tests. -/
theorem history_code : ∃ c : History → ℕ → Bool, Measurable c ∧ Function.Injective c := by
  have : T2Space (FiniteMeasure ST1.Sphere) := inferInstance
  have : T2Space P704.History := inferInstance
  have : T2Space History := inferInstance
  have : SecondCountableTopology History := P1832.history_second
  have : OpensMeasurableSpace History := P1832.history_borel.opensMeasurable
  have : MeasurableSpace.CountablyGenerated History := inferInstance
  have : MeasurableSpace.SeparatesPoints History := inferInstance
  have : MeasurableSpace.CountablySeparated History := MeasurableSpace.countablySeparated_of_separatesPoints
  exact MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated History

/-- A random variable of the first factor, seen on the product. -/
theorem pull_prod {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} [IsProbabilityMeasure μ]
    {ν : Measure C} [IsProbabilityMeasure ν] {f : A → B} (hf : AEMeasurable f μ) :
    AEMeasurable (fun p : A × C => (f p.1,p.2)) (μ.prod ν) ∧
      (μ.prod ν).map (fun p : A × C => (f p.1,p.2)) = (μ.map f).prod ν := by
  have h1 : AEMeasurable (fun p : A × C => f p.1) (μ.prod ν) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : ∀ᵐ p ∂μ.prod ν, f p.1 = hf.mk f p.1 := Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk
  have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  refine ⟨h1.prodMk measurable_snd.aemeasurable, ?_⟩
  rw [Measure.map_congr (h2.mono fun p hp => by rw [hp]), Measure.map_congr hf.ae_eq_mk]
  have := Measure.map_prod_map μ ν hf.measurable_mk measurable_id
  rw [Measure.map_id] at this
  exact this.symm

/-- The tree is one Borel function of the limit history. -/
theorem tree_reading (hM : SceneMeasurable) (hU : SameTree) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {q : Kernel Input Data} (h : Explored κ x q) :
    ∃ φ : History → S12.PrimaryInput, Measurable φ ∧
      ∀ᵐ w ∂((inputLaw x ⊗ₘ q).map fun r => (r.1,r.2.2)).prod poolLaw, w.1.1.1 = φ (limitHistory w.1.1 w.2 w.1.2) := by
  have hq := h.tour.markov
  obtain ⟨hp, hi⟩ := P589.SurfaceInputMeasurable_of κ Ω x h.surface
  have : IsProbabilityMeasure (inputLaw x) := (Measure.isProbabilityMeasure_map_iff hi).2 hp
  let μ : Measure (Input × Data) := inputLaw x ⊗ₘ q
  have m2 : Measurable fun r : Input × Data => ((r.1,r.2.2) : Input × Sph) := by fun_prop
  have hs := hM κ Ω x q h
  let L : Input × Pool → P704.History := hs.mk _
  have hL : Measurable L := hs.measurable_mk
  have e1 : ∀ᵐ w ∂(inputLaw x).prod poolLaw, limitScene w.1 w.2 = L w := hs.ae_eq_mk
  -- the same on the space of explorations
  have e2 : ∀ᵐ a ∂μ.prod poolLaw, limitScene a.1.1 a.2 = L (a.1.1,a.2) := by
    have hf : (μ.prod poolLaw).map (Prod.map Prod.fst id) = (inputLaw x).prod poolLaw := by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
      congr 1; exact Measure.fst_compProd _ _
    rw [← hf] at e1
    exact ae_of_ae_map (measurable_fst.prodMap measurable_id).aemeasurable e1
  obtain ⟨S, hS, hS'⟩ := hU κ Ω x q h
  have e3 : ∀ᵐ a ∂μ.prod poolLaw, a.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hS
  obtain ⟨t, t1, t2, t3⟩ := exists_measurable_superset_of_null (e2.and e3)
  obtain ⟨c, hc, hci⟩ := history_code
  let K (a : (Input × Data) × Pool) : History := (L (a.1.1,a.2),a.1.2.2)
  have hK : Measurable K := (hL.comp (by fun_prop)).prodMk (by fun_prop)
  let R : Set (((Input × Data) × Pool) × (ℕ → Bool)) := {y | y.1 ∈ tᶜ ∧ y.2 = c (K y.1)}
  have hR : MeasurableSet R := (measurable_fst t2.compl).inter
    (measurableSet_eq_fun measurable_snd ((hc.comp hK).comp measurable_fst))
  have good {a : (Input × Data) × Pool} (ha : a ∈ tᶜ) : limitScene a.1.1 a.2 = L (a.1.1,a.2) ∧ a.1 ∈ S := by
    by_contra hn; exact ha (t1 hn)
  have : Nonempty S12.PrimaryInput := ⟨fun _ => .inl ()⟩
  obtain ⟨F, hF, hF'⟩ := borel_reading (f := fun a : (Input × Data) × Pool => a.1.1.1) hR (by fun_prop) (by
    rintro a a' b ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨g1, g2⟩ := good h1
    obtain ⟨g3, g4⟩ := good h3
    refine hS' _ g2 _ g4 a.2 a'.2 ?_
    have := hci (h2.symm.trans h4)
    simpa only [limitHistory, g1, g3] using this)
  refine ⟨F ∘ c, hF.comp hc, ?_⟩
  -- on the smaller space
  have hψ : Measurable fun w : (Input × Sph) × Pool => ((L (w.1.1,w.2),w.1.2) : History) :=
    (hL.comp (by fun_prop)).prodMk (by fun_prop)
  have key : ∀ᵐ w ∂(μ.map fun r => (r.1,r.2.2)).prod poolLaw,
      limitScene w.1.1 w.2 = L (w.1.1,w.2) ∧ w.1.1.1 = F (c (L (w.1.1,w.2),w.1.2)) := by
    have hprob : IsProbabilityMeasure (μ.map fun r : Input × Data => ((r.1,r.2.2) : Input × Sph)) :=
      (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
    refine Eventually.and ?_ ?_
    · have hf : ((μ.map fun r : Input × Data => ((r.1,r.2.2) : Input × Sph)).prod poolLaw).map (Prod.map Prod.fst id) =
          (inputLaw x).prod poolLaw := by
        rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, Measure.map_map measurable_fst m2]
        congr 1; exact Measure.fst_compProd _ _
      have e1' := e1
      rw [← hf] at e1'
      exact ae_of_ae_map (measurable_fst.prodMap measurable_id).aemeasurable e1'
    · have hf : (μ.prod poolLaw).map (Prod.map (fun r : Input × Data => ((r.1,r.2.2) : Input × Sph)) id) =
          (μ.map fun r => (r.1,r.2.2)).prod poolLaw := by
        rw [← Measure.map_prod_map _ _ m2 measurable_id, Measure.map_id]
      rw [← hf]
      have hm : MeasurableSet {w : (Input × Sph) × Pool | w.1.1.1 = F (c (L (w.1.1,w.2),w.1.2))} :=
        measurableSet_eq_fun (by fun_prop) (hF.comp (hc.comp hψ))
      refine (ae_map_iff (m2.prodMap measurable_id).aemeasurable hm).2 ?_
      have t4 : ∀ᵐ a ∂μ.prod poolLaw, a ∉ t := measure_eq_zero_iff_ae_notMem.1 t3
      filter_upwards [t4] with a ha
      exact hF' a _ ⟨ha, rfl⟩
  filter_upwards [key] with w hw
  rw [hw.2, limitHistory, hw.1]; rfl

/-- **The tree of a surface with an exploration is settled.** -/
theorem tree_settled_of (h0 : FiniteMeasurable) (h1 : SceneMeasurable) (h2 : ScenesConverge) (h3 : StartConverges) (h4 : SameTree)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel Input Data} (h : Explored κ x q) :
    Settled x fun ω => (x.primary.limit ω).tree := by
  obtain ⟨hp, hi⟩ := P589.SurfaceInputMeasurable_of κ Ω x h.surface
  have hpp : IsProbabilityMeasure poolLaw := by unfold poolLaw; infer_instance
  obtain ⟨φ, hφ, he⟩ := tree_reading h1 h4 h
  obtain ⟨ρ, r1, r2, r3⟩ := h3 κ Ω x q h
  have hfin : ∀ j, Measurable (x.primary.finite j) := by
    cases κ with
    | free => exact fun j => (h.surface.1.1.1.2.1 j).2.1
    | unit n => exact fun j => (h.surface.1.2.2.1 j).1
  have hm (j : ℕ) : AEMeasurable (historyAt x j) (pooledLaw x) :=
    ((h0 (x.primary.scale j)).comp (((hfin j).comp measurable_fst).prodMk measurable_snd)).aemeasurable
  let H (p : Ω × Pool) : History := limitHistory (surfaceInput x p.1) p.2 (ρ p.1)
  have hq1 : Measure.QuasiMeasurePreserving Prod.fst (pooledLaw x) x.primary.law := Measure.quasiMeasurePreserving_fst
  obtain ⟨a1, a2⟩ := pull_prod (ν := poolLaw) hi
  have mscene : AEMeasurable (fun p : Ω × Pool => limitScene (surfaceInput x p.1) p.2) (pooledLaw x) := by
    have := h1 κ Ω x q h
    change AEMeasurable _ ((x.primary.law.map (surfaceInput x)).prod poolLaw) at this
    rw [← a2] at this
    exact this.comp_aemeasurable a1
  have hH : AEMeasurable H (pooledLaw x) := mscene.prodMk (r1.comp_quasiMeasurePreserving hq1)
  have hlim : P1832.SubLimit (pooledLaw x) (historyAt x) H := (h2 κ Ω x q h).prod (P1832.SubLimit.lift r2)
  refine P1832.settled_of_read hm hH hlim hφ ?_
  obtain ⟨b1, b2⟩ := pull_prod (ν := poolLaw) (hi.prodMk r1)
  rw [← r3, ← b2] at he
  exact ae_of_ae_map b1 he

end CriticalFK.P1831
