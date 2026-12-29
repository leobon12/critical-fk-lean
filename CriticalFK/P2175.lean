import CriticalFK.P2175Copy
import CriticalFK.P1620
import CriticalFK.P1622Defs
import CriticalFK.P590

/-! P2175: **`P1622.StandardBlocks`**. First every surface is copied to the standard Borel space of its records (`P2175Copy`), with the same joint law
of input and profiles. Then the proof of P590 gives the blocks on (sample space) × (tape), which is standard Borel again, and the
two subsequences are put together as in `P1620.Gap1_of`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01

/-- Every surface has a copy on a standard Borel space, along the whole sequence. -/
def StandardSurface : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits), IsSurface κ x → T.Positive →
    HasSurfaceLimits x T →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'),
      y.primary.scale = x.primary.scale ∧ IsSurface κ y ∧ HasSurfaceLimits y T ∧
      y.primary.law.map (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y T ω)) =
        x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω))

theorem StandardSurface_of (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) : StandardSurface := by
  intro κ Ω _ x T hx hT hl
  have hc := core_of hx
  exact ⟨P1641.Rec,inferInstance,inferInstance,P1641.rebuilt x,rfl,rebuilt_surface h9 hC hx,rebuilt_limits hc hT hl,
    rebuilt_joint_law hc hT⟩

/-- `I01.SurfaceBlockExtractionExists` with a standard Borel space for every standard Borel space (proof of P590). -/
theorem standard_blocks (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (κ : SurfaceKind) (Ω : Type)
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (hx : IsSurface κ x)
    (hT : T.Positive) (hl : HasSurfaceLimits x T) (hF : F.Borel) :
    ∃ (r : ℕ → ℕ) (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω') (L : BlockLimits Ω'),
      StrictMono r ∧ y.primary.scale = x.primary.scale ∘ r ∧
      y.primary.law.map (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y (T.restrict r) ω)) =
        x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) ∧
      IsSurfaceBlocks (κ.restrict r) y (T.restrict r) (F ∘ r) L := by
  have settle : P548.SurfacesSettle := P548.surfacesSettle_of (P1513.Gap1_of h1 h2) (P1514.Gap2_of h1 h2)
  have hy := P590.hyp_of h1 h2 (P590.extraction_of hx).1 (P590.extraction_of hx).2
  obtain ⟨r₀,μ,hr₀,hμ⟩ := P551.reference_diagonal (P551.reference_probability_of_fan P962.Gap1_of)
    ((P967.Gap6_of h1 h2).1 (P966.Gap5_of h1 h2).1) x.primary.scale hy.pos hy.lim F hF
  have hx₀ : IsSurface (κ.restrict r₀) (x.restrict r₀) := P542.surface_restrict hx (settle κ Ω x hx) hr₀
  have hF₀ : LocalReaders.Borel (F ∘ r₀) := fun j => hF (r₀ j)
  obtain ⟨e₀,m₀⟩ := P590.extraction_of hx₀
  obtain ⟨r₁,L,hr₁,hL,hS⟩ := P590.stable_blocks (P590.hyp_of h1 h2 e₀ m₀) hF₀
    (P551.ChartCodeStabilizes_of h1 h2 Ω _ e₀ m₀) (P590.actual_tight h1 h2 e₀ m₀ _)
  have hr := hr₀.comp hr₁
  have hx₁ : IsSurface (κ.restrict (r₀ ∘ r₁)) (x.restrict (r₀ ∘ r₁)) := P542.surface_restrict hx (settle κ Ω x hx) hr
  have pp : IsProbabilityMeasure (x.restrict (r₀ ∘ r₁)).primary.law := hy.prob
  have hseeds : StandardBorelSpace Seeds := inferInstance
  exact ⟨r₀ ∘ r₁,Ω × Seeds,inferInstance,inferInstance,P969.tape (x.restrict (r₀ ∘ r₁)),{ L with reference := μ },hr,
    (P590.stages_tape hx _).1,P590.profile_law hx hl hr,P590.surface_tape hx₁,fun a j => hT a _,
    P590.limits_tape (P542.surfaceLimits_restrict hl hr),fun j => hF _,fun c b => ⟨(hμ c b).1,
      P551.weakLimit_subseq (hμ c b).2 hr₁⟩,hL,hS _⟩

/-- **`P1622.StandardBlocks`.** -/
theorem StandardBlocks_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h9 : CriticalFK.S08.P5_9)
    (hC : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P1622.StandardBlocks := by
  intro κ κ' Ω Ω' _ _ x₀ y₀ T Φ hx₀ hy₀ hT hlx₀ hly₀ hΦ
  obtain ⟨W,_,_,x,sx,hx,hlx,ex⟩ := StandardSurface_of h9 hC κ Ω x₀ T hx₀ hT hlx₀
  obtain ⟨W',_,_,y,sy,hy,hly,ey⟩ := StandardSurface_of h9 hC κ' Ω' y₀ T hy₀ hT hly₀
  obtain ⟨r,Ω₁,_,_,x₁,L,hr,hs₁,e₁,hb₁⟩ := standard_blocks h1 h2 κ W x T (stageReaders Φ T) hx hT hlx fun j c b => hΦ.1 _ c b
  obtain ⟨s,Ω₂,_,_,y₁,N,hs,hs₂,e₂,hb₂⟩ := standard_blocks h1 h2 (κ'.restrict r) W' (y.restrict r) (T.restrict r)
    (stageReaders Φ (T.restrict r)) (P542.surface_restrict hy (P1620.settled h1 h2 hy) hr) (fun a j => hT a (r j))
    (P542.surfaceLimits_restrict hly hr) fun j c b => hΦ.1 _ c b
  refine ⟨r ∘ s,Ω₁,Ω₂,inferInstance,inferInstance,inferInstance,inferInstance,x₁.restrict s,y₁,L,N,hr.comp hs,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg (· ∘ s) hs₁).trans (congrArg (· ∘ r ∘ s) sx)
  · exact hs₂.trans (congrArg (· ∘ r ∘ s) sy)
  · exact ((P1620.inputProfiles_restrict hb₁.2.2.1 hs).trans e₁).trans ex
  · exact (e₂.trans (P1620.inputProfiles_restrict hly hr)).trans ey
  · rw [← P1620.kind_restrict]
    exact P1620.blocks_restrict h1 h2 hb₁ hs
  · rw [← P1620.kind_restrict]
    exact hb₂

end CriticalFK.P2175

#print axioms CriticalFK.P2175.StandardBlocks_of
