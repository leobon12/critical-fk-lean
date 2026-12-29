import CriticalFK.P1915Moved
import CriticalFK.P1915New
import CriticalFK.P1764
import CriticalFK.P1917Back

/-! P1915: the conditional law `lam` of the passage profiles of a surface, given the input, is read off the tree, the cells in the
chart of the marks and nothing else. With two new marks it is the law of the moved profiles (`lam_new`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 P705 P1641 P1764

/-- The record with other limit marks. -/
def remk (e : Rec) (m : Mk) : Rec := (e.1,withMarks e.2.1 m,e.2.2)

theorem remk_measurable : Measurable fun q : Rec × Mk => remk q.1 q.2 := by unfold remk withMarks; fun_prop

/-- The passage profiles among all profiles. -/
def first (S : SurfaceProfiles) : PassageProfiles := (fun q => (S 0 q).1.1,fun q => (S 0 q).1.2)
theorem first_measurable : Measurable first := by unfold first; fun_prop

/-- Tree and cells in the chart of the marks. -/
def look (v : SurfaceInput) : S12.PrimaryInput × Placements := (v.1,chartCells .marks v)
theorem look_measurable : Measurable look := measurable_fst.prodMk (P1602.chartCells_measurable .marks)

variable {Ω : Type} [MeasurableSpace Ω]

/-- One Borel function gives the profiles for all marks, at almost every record. -/
theorem reading_all (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {T : CostUnits} (hT : T.Positive) :
    ∃ Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles, Measurable Φ ∧
      ∀ᵐ e ∂lawOf x, ∀ m, told x.primary.scale T .marks (remk e m) = Φ (seen .marks (remk e m)) := by
  have hb := facts_ae h1 h3 hx
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hb)
  have : StandardBorelSpace (Nᶜ : Set Rec) := hNm.compl.standardBorel
  have good : ∀ e : (Nᶜ : Set Rec), _ := fun e => not_not.1 fun h => e.2 (hN h)
  have hm : Measurable fun a : (Nᶜ : Set Rec) × Mk => remk a.1.1 a.2 :=
    remk_measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨Φ, hΦ, h⟩ := blackwell (A := (Nᶜ : Set Rec) × Mk) (X := fun a => seen .marks (remk a.1.1 a.2))
    (g := fun a => told x.primary.scale T .marks (remk a.1.1 a.2))
    ((seen_measurable .marks).comp hm) ((told_measurable _ hT .marks).comp hm)
    fun a b hab => told_eq (e := remk a.1.1 a.2) (e' := remk b.1.1 b.2) hT (by simp) (by simp) (good a.1).1 (good a.1).2 (good b.1).2 hab
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with e he m
  exact congrFun h (⟨e, he⟩, m)

/-- **New marks: the profiles of a record are moved.** -/
theorem told_new (P : ℕ → ℝ) (T : CostUnits) (e : Rec) {p : Duo} (hm : ST2.DistinctMarks (marksOf e.2.1))
    (hn : ST2.DistinctMarks (newTriple (marksOf e.2.1) p)) (K : Set ℂ) :
    P1874.keepRead K (first (told P T .marks (remk e (newTriple (marksOf e.2.1) p)))) =
      P1874.moveRead (coords (marksOf e.2.1) p).1 ((coords (marksOf e.2.1) p).2 - (coords (marksOf e.2.1) p).1) K
        (first (told P T .marks e)) := by
  set c := coords (marksOf e.2.1) p with hc
  have hne : c.1 ≠ c.2 := coords_ne hm hn
  have ha : c.2 - c.1 ≠ 0 := sub_ne_zero.2 hne.symm
  have hmap : ∀ j y, surfaceMap .marks (copy P 0) e j y =
      P1914.aff c.1 (c.2 - c.1) ha (surfaceMap .marks (copy P 0) (remk e (newTriple (marksOf e.2.1) p)) j y) := fun j y => by
    have e1 : surfaceMap .marks (copy P 0) e j y =
        S16.prescribedNormalization (marksOf e.2.1) ((primaryCoordinate (copy P 0).primary e j).symm y) :=
      congrArg (fun f : ST1.Sphere ≃ₜ ST1.Sphere => f _) (gaugeMap_marks _)
    have e2 : surfaceMap .marks (copy P 0) (remk e (newTriple (marksOf e.2.1) p)) j y =
        S16.prescribedNormalization (newTriple (marksOf e.2.1) p) ((primaryCoordinate (copy P 0).primary e j).symm y) :=
      congrArg (fun f : ST1.Sphere ≃ₜ ST1.Sphere => f _) (gaugeMap_marks _)
    rw [e1, e2, chart_new hm hn, nm_chart hne]
    exact (Homeomorph.apply_symm_apply (P1917.aff c.1 (c.2 - c.1) ha) _).symm
  have h := fun q => profile_moved (surfaceStage (copy P 0) e) (T.passage 0) ha hmap q
  exact Prod.ext (funext fun q => (h _).1) (funext fun q => (h _).2)

theorem told_mono (P : ℕ → ℝ) (T : CostUnits) (e : Rec) :
    P1917.Mono (first (told P T .marks e)).1 ∧ P1917.Mono (first (told P T .marks e)).2 :=
  P1917.array_mono (placedPassage (surfaceStage (copy P 0) e) (surfaceMap .marks (copy P 0) e) (T.passage 0))
    (fun j w t => surfaceMap .marks (copy P 0) e j (walkPoint (surfaceStage (copy P 0) e j).2 w t))
    (fun j => {w | w.Valid (surfaceStage (copy P 0) e j).2})
    (fun j w => ENNReal.ofReal ((w.steps.length : ℝ) / T.passage 0 j)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The conditional law of the passage profiles given the input. -/
def lam (r : Kernel S12.PrimaryInput (ℕ → UnmarkedSample)) (Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles)
    (v : SurfaceInput) : Measure PassageProfiles := (r v.1).map fun u => first (Φ (u,look v))

theorem drawn_apply {A U Y W : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace W] (r : Kernel A U)
    [IsMarkovKernel r] {pr : W → A} (hpr : Measurable pr) {Φ : U × W → Y} (hΦ : Measurable Φ) (w : W) :
    drawn r pr hpr Φ w = (r (pr w)).map fun u => Φ (u,w) := by
  rw [drawn, Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.comap_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map hΦ (by fun_prop)]
  rfl

/-- **The conditional law of the passage profiles**: for the marks of the surface, and for two new marks. -/
theorem lam_exists (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {T : CostUnits} (hT : T.Positive) [IsFiniteMeasure x.primary.law] :
    ∃ (r : Kernel S12.PrimaryInput (ℕ → UnmarkedSample)) (Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles),
      IsMarkovKernel r ∧ Measurable Φ ∧
      (∀ᵐ v ∂inputLaw x, condDistrib (surfacePassage .marks x T) (surfaceInput x) x.primary.law v = lam r Φ v) ∧
      (∀ᵐ v ∂inputLaw x, ∀ᵐ w ∂lam r Φ v, P1917.Mono w.1 ∧ P1917.Mono w.2) ∧
      ∀ᵐ v ∂inputLaw x, ∀ p : Duo, ST2.DistinctMarks (marksOf v) → ST2.DistinctMarks (newTriple (marksOf v) p) → ∀ K : Set ℂ,
        (lam r Φ (newInput (v,p))).map (P1874.keepRead K) = (lam r Φ v).map
          (P1874.moveRead (coords (marksOf v) p).1 ((coords (marksOf v) p).2 - (coords (marksOf v) p).1) K) := by
  obtain ⟨Φ, hΦ, h⟩ := reading_all h1 h3 hx hT
  have hR := record_aemeasurable hx
  obtain ⟨hp, hn, -, q, hq, hE⟩ := P589.surface_core .free x hx
  have hi := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  let t : Ω → S12.PrimaryInput := fun ω => (x.primary.limit ω).tree
  let u : Ω → ℕ → UnmarkedSample := fun ω => (neutralPast x ω).2
  have ht : Measurable t := hn.fst
  have hu : Measurable u := hn.snd
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure x.primary.law
  have : Nonempty (ℕ → UnmarkedSample) := ⟨u ω₀⟩
  let r := condDistrib u t x.primary.law
  have hs := draw_swap (P := x.primary.law) ht hu hi.snd q r (compProd_map_condDistrib ht.aemeasurable hu.aemeasurable).symm hE
  have hΦ' : Measurable fun z : (ℕ → UnmarkedSample) × (S12.PrimaryInput × Placements) => first (Φ z) := first_measurable.comp hΦ
  let G : Rec → SurfaceInput × (ℕ → UnmarkedSample) := fun e => (e.2.1,bare e)
  have hG : Measurable G := measurable_snd.fst.prodMk (seen_measurable .marks).fst
  have hl : (lawOf x).map G = inputLaw x ⊗ₘ r.comap Prod.fst measurable_fst := by
    refine (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hR).trans ?_
    exact hs
  have : IsProbabilityMeasure (lawOf x) := lawOf_prob hx
  have : Nonempty Rec := ⟨record x ω₀⟩
  have : IsProbabilityMeasure (inputLaw x) := (Measure.isProbabilityMeasure_map_iff hi).2 inferInstance
  have m1 : ∀ w, Measurable fun u => first (Φ (u,w)) := fun w => hΦ'.comp (measurable_id.prodMk measurable_const)
  refine ⟨r, Φ, inferInstance, hΦ, ?_, ?_, ?_⟩
  · have hω : ∀ᵐ ω ∂x.primary.law, surfacePassage .marks x T ω = first (Φ (u ω,look (surfaceInput x ω))) := by
      filter_upwards [ae_of_ae_map hR h] with ω hω
      have := hω (marksOf (surfaceInput x ω))
      have e1 : told x.primary.scale T .marks (record x ω) = surfaceProfiles .marks x T ω := told_record x T .marks ω
      exact congrArg first (e1.symm.trans this)
    have hd := drawn_law (P := x.primary.law) (v := surfaceInput x) (u := u) (y := surfacePassage .marks x T) hi hu (r := r)
      (pr := Prod.fst) measurable_fst look_measurable hΦ' hω hs
    filter_upwards [hd] with v hv
    exact hv.trans (drawn_apply r measurable_fst hΦ' _)
  · have hv : ∀ᵐ w ∂inputLaw x ⊗ₘ r.comap Prod.fst measurable_fst,
        P1917.Mono (first (Φ (w.2,look w.1))).1 ∧ P1917.Mono (first (Φ (w.2,look w.1))).2 := by
      rw [← hl]
      refine P202.ae_map_of hG ?_
      filter_upwards [h] with e he
      have e1 := congrArg first (he (marksOf e.2.1))
      have e2 := told_mono x.primary.scale T e
      exact e1 ▸ e2
    filter_upwards [Measure.ae_ae_of_ae_compProd hv] with v hv
    have hs : MeasurableSet {w : PassageProfiles | P1917.Mono w.1 ∧ P1917.Mono w.2} :=
      (measurable_fst P1917.mono_measurable).inter (measurable_snd P1917.mono_measurable)
    exact (ae_map_iff (m1 _).aemeasurable hs).2 hv
  · have hv : ∀ᵐ w ∂inputLaw x ⊗ₘ r.comap Prod.fst measurable_fst, ∀ p : Duo, ST2.DistinctMarks (marksOf w.1) →
        ST2.DistinctMarks (newTriple (marksOf w.1) p) → ∀ K : Set ℂ,
          P1874.keepRead K (first (Φ (w.2,look (newInput (w.1,p))))) =
            P1874.moveRead (coords (marksOf w.1) p).1 ((coords (marksOf w.1) p).2 - (coords (marksOf w.1) p).1) K
              (first (Φ (w.2,look w.1))) := by
      rw [← hl]
      refine P202.ae_map_of hG ?_
      filter_upwards [h] with e he p hm hn K
      have e1 := he (marksOf e.2.1)
      have e2 := he (newTriple (marksOf e.2.1) p)
      have := told_new x.primary.scale T e hm hn K
      rw [e2] at this
      exact this.trans (congrArg _ (congrArg first e1))
    filter_upwards [Measure.ae_ae_of_ae_compProd hv] with v hv p hm hn K
    unfold lam
    rw [Measure.map_map (P1917.keep_measurable K) (m1 _), Measure.map_map (P1917.move_measurable _ _ K) (m1 _)]
    exact Measure.map_congr (hv.mono fun u hu => hu p hm hn K)

end CriticalFK.P1915
#print axioms CriticalFK.P1915.lam_exists
