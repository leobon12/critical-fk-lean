import CriticalFK.P1704Skorokhod
import CriticalFK.P1637Bare

/-! P1704: the marks of the sphere are drawn again from uniform variables; the law of the embedded part, together with every
reading given which the marks are free, stays the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01 P1637

/-- Three independent uniform variables. -/
def cube : Measure (Fin 3 → ℝ) := Measure.pi fun _ => unif

instance cube_prob : IsProbabilityMeasure cube := by unfold cube; infer_instance

/-- E with the marks w. -/
def join (v : EmbeddedPart × (Fin 3 → ST1.Sphere)) : EmbeddedPart := ((((v.1.1.1.1.1,v.2),v.1.1.1.2),v.1.1.2),v.1.2)

theorem join_measurable : Measurable join := by unfold join; fun_prop

theorem join_marks (E : EmbeddedPart) : join (erase E,marksOf E) = E := rfl

/-- E with marks read from three uniform variables. -/
def newPart (T : Measure ST1.Sphere → ℝ → ST1.Sphere) (E : EmbeddedPart) (u : Fin 3 → ℝ) : EmbeddedPart :=
  join (E,fun i => T (areaOf E) (u i))

theorem cube_map {T : ℝ → ST1.Sphere} (hT : Measurable T) {ρ : Measure ST1.Sphere} [IsProbabilityMeasure ρ] (h : unif.map T = ρ) :
    cube.map (fun u i => T (u i)) = ST2.threeAreaMarks ρ := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin 3 => unif) (f := fun _ => T) fun _ => hT.aemeasurable
  rw [P49.threeAreaMarks_eq_pi]
  refine h1.trans ?_
  rw [h]; rfl

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {T : Measure ST1.Sphere → ℝ → ST1.Sphere}

theorem area_prob (E : EmbeddedPart) : IsProbabilityMeasure (areaOf E) := (E.1.1.1.1.1.2).2

theorem points_measurable (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    {ρ : Ω → Measure ST1.Sphere} (hρ : Measurable ρ) (hp : ∀ ω, IsProbabilityMeasure (ρ ω)) (i : Fin 3) :
    Measurable fun s : Ω × (Fin 3 → ℝ) => T (ρ s.1) (s.2 i) :=
  (hT Ω ρ hρ hp).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- **The law with new marks**, for a measurable embedded part. -/
theorem law_new' (μ : Measure Ω) [IsProbabilityMeasure μ] {n : Ω → S} (hn : Measurable n) {E : Ω → EmbeddedPart} (hE : Measurable E)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ) (h : FreeMarksGiven μ n E) :
    (μ.prod cube).map (fun s => (n s.1,newPart T (E s.1) s.2)) = μ.map fun ω => (n ω,E ω) := by
  have hρ : Measurable fun ω => areaOf (E ω) := area_measurable.comp hE
  have hpts : Measurable fun (s : Ω × (Fin 3 → ℝ)) (i : Fin 3) => T (areaOf (E s.1)) (s.2 i) :=
    measurable_pi_iff.2 fun i => points_measurable hT hρ (fun ω => area_prob _) i
  have h1 : Measurable fun s : Ω × (Fin 3 → ℝ) => (n s.1,erase (E s.1),fun i => T (areaOf (E s.1)) (s.2 i)) :=
    (hn.comp measurable_fst).prodMk ((erase_measurable.comp (hE.comp measurable_fst)).prodMk hpts)
  have h2 : Measurable fun ω => (n ω,erase (E ω),marksOf (E ω)) :=
    hn.prodMk ((erase_measurable.comp hE).prodMk (marksOf_measurable.comp hE))
  have key : (μ.prod cube).map (fun s => (n s.1,erase (E s.1),fun i => T (areaOf (E s.1)) (s.2 i))) =
      μ.map fun ω => (n ω,erase (E ω),marksOf (E ω)) := by
    have : IsProbabilityMeasure ((μ.prod cube).map fun s => (n s.1,erase (E s.1),fun i => T (areaOf (E s.1)) (s.2 i))) :=
      (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
    refine Measure.ext_prod₃ fun {C A B} hC hA hB => ?_
    have hm := hC.prod (hA.prod hB)
    rw [Measure.map_apply h1 hm, Measure.map_apply h2 hm, Measure.prod_apply (h1 hm)]
    refine Eq.trans ?_ (h C A B hC hA hB).symm
    have hCA : MeasurableSet {ω | n ω ∈ C ∧ erase (E ω) ∈ A} := (hn hC).inter ((erase_measurable.comp hE) hA)
    rw [← lintegral_indicator hCA]
    refine lintegral_congr fun ω => ?_
    have hT1 : Measurable (T (areaOf (E ω))) := (hT Unit (fun _ => areaOf (E ω)) measurable_const fun _ => area_prob _).comp
      (measurable_prodMk_left (x := ()))
    by_cases hω : n ω ∈ C ∧ erase (E ω) ∈ A
    · rw [indicator_of_mem (show ω ∈ {ω | n ω ∈ C ∧ erase (E ω) ∈ A} from hω)]
      have := area_prob (E ω)
      have hu : Measurable fun (u : Fin 3 → ℝ) (i : Fin 3) => T (areaOf (E ω)) (u i) :=
        measurable_pi_iff.2 fun i => hT1.comp (measurable_pi_apply i)
      rw [← cube_map hT1 (hl _ this), Measure.map_apply hu hB]
      refine congrArg cube ?_
      ext u
      exact ⟨fun a => a.2.2,fun a => ⟨hω.1,hω.2,a⟩⟩
    · rw [indicator_of_notMem (show ω ∉ {ω | n ω ∈ C ∧ erase (E ω) ∈ A} from hω)]
      refine measure_mono_null (t := ∅) (fun u a => hω ⟨a.1,a.2.1⟩) measure_empty
  have hj : Measurable fun v : S × (EmbeddedPart × (Fin 3 → ST1.Sphere)) => (v.1,join v.2) :=
    measurable_fst.prodMk (join_measurable.comp measurable_snd)
  have h3 := congrArg (Measure.map fun v : S × (EmbeddedPart × (Fin 3 → ST1.Sphere)) => (v.1,join v.2)) key
  rwa [Measure.map_map hj h1, Measure.map_map hj h2] at h3

theorem law_new (μ : Measure Ω) [IsProbabilityMeasure μ] {n : Ω → S} (hn : Measurable n) {E : Ω → EmbeddedPart} (hE : AEMeasurable E μ)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ) (h : FreeMarksGiven μ n E) :
    (μ.prod cube).map (fun s => (n s.1,newPart T (E s.1) s.2)) = μ.map fun ω => (n ω,E ω) := by
  have h1 := law_new' μ hn hE.measurable_mk hT hl (freeMarks_congr (Eventually.of_forall fun _ => rfl) hE.ae_eq_mk h)
  refine (Measure.map_congr ?_).trans (h1.trans (Measure.map_congr ?_))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE.ae_eq_mk] with s hs
    rw [hs]
  · filter_upwards [hE.ae_eq_mk] with ω hω
    rw [hω]

/-- The embedded part of a surface before its marks is a random variable up to null sets. -/
theorem embedded_aemeasurable {x : RawSurfaceData Ω} (hx : Bare x) : AEMeasurable (embeddedPart x) x.primary.law := by
  have hp : IsProbabilityMeasure x.primary.law := hx.primary.2.2.1.1
  obtain ⟨q,hq,he⟩ := hx.neutral
  have hm := P538.neutralPast_measurable x hx.primary
  refine measurable_snd.comp_aemeasurable (P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x) hm (fun a he => ?_)
    (q.comap Prod.fst measurable_fst) he)
  let F : S12.PrimaryInput × (ℕ → UnmarkedSample) → ℝ := fun v => P589.unmarkedSeed (v.2 0)
  have hF : Measurable F := P589.unmarkedSeed_measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
  have h := congrArg (fun μ => μ (F ⁻¹' {F a})) he
  rw [Measure.map_apply hm (hF (measurableSet_singleton _)), Measure.dirac_apply' _ (hF (measurableSet_singleton _))] at h
  have h1 : x.primary.law (x.primary.finite 0 ⁻¹' (P589.palmSeed ⁻¹' {F a})) = 0 := by
    rw [← Measure.map_apply (hx.primary.2.1 0).2.1 (P589.palmSeed_measurable (measurableSet_singleton _)), (hx.primary.2.1 0).2.2]
    exact P589.pair_level_null _ _
  have h2 : x.primary.law (neutralPast x ⁻¹' (F ⁻¹' {F a})) = 0 := h1
  rw [h2] at h
  simp at h

end CriticalFK.P1704
#print axioms CriticalFK.P1704.law_new
#print axioms CriticalFK.P1704.embedded_aemeasurable
