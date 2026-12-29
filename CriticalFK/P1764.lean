import CriticalFK.P1764Same
import CriticalFK.P1764Factor
import CriticalFK.P557Plan

/-! P1764: `P557.Gap7` (`P557.FrameKernels`): one conditional law of the profiles for both frames. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open I01 P557 P1641

/-- One Borel function gives the profiles in both charts at almost every sample. -/
theorem reading (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {T : CostUnits} (hT : T.Positive) :
    ∃ Φ : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements → SurfaceProfiles, Measurable Φ ∧
      ∀ g, g ≠ ReadChart.finite → ∀ᵐ ω ∂x.primary.law, surfaceProfiles g x T ω = Φ (seen g (record x ω)) := by
  have hb := facts_ae h1 h3 hx
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hb)
  have : StandardBorelSpace (Nᶜ : Set Rec) := hNm.compl.standardBorel
  have good : ∀ e : (Nᶜ : Set Rec), _ := fun e => not_not.1 fun h => e.2 (hN h)
  let ch : Bool → ReadChart := fun b => if b then .marks else .sphere
  have hch : ∀ b, ch b ≠ .finite := fun b => by cases b <;> simp [ch]
  obtain ⟨Φ, hΦ, h⟩ := blackwell (A := (Nᶜ : Set Rec) × Bool) (X := fun a => seen (ch a.2) a.1.1)
    (g := fun a => told x.primary.scale T (ch a.2) a.1.1)
    (measurable_from_prod_countable_left fun b => (seen_measurable (ch b)).comp measurable_subtype_coe)
    (measurable_from_prod_countable_left fun b => (told_measurable _ hT (ch b)).comp measurable_subtype_coe)
    fun a b hab => told_eq hT (hch _) (hch _) (good a.1).1 (good a.1).2 (good b.1).2 hab
  refine ⟨Φ, hΦ, fun g hg => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, ch b = g := by
    cases g with
    | sphere => exact ⟨false, rfl⟩
    | marks => exact ⟨true, rfl⟩
    | finite => exact absurd rfl hg
  have hr : ∀ᵐ ω ∂x.primary.law, record x ω ∉ N :=
    ae_of_ae_map (record_aemeasurable hx) (measure_eq_zero_iff_ae_notMem.1 hN0)
  filter_upwards [hr] with ω hω
  rw [← told_record]
  exact congrFun h (⟨record x ω, hω⟩, b)

/-- **`P557.Gap7`** from the existence of the tree and the fan theorem of Section 4.8. -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P557.Gap7 := by
  intro Ω _ x T hx hT _ _ _
  obtain ⟨Φ, hΦ, h⟩ := reading h1 h3 hx hT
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
  let Φ' : (ℕ → UnmarkedSample) × View → SurfaceProfiles := fun z => Φ (z.1, z.2.2.1, z.2.2.2)
  have hΦ' : Measurable Φ' := hΦ.comp (by fun_prop)
  have hpr : Measurable fun w : View => w.2.1 := by fun_prop
  refine ⟨drawn r (fun w : View => w.2.1) hpr Φ', drawn_markov hpr hΦ', fun g hg => ?_⟩
  have hd := drawn_law (P := x.primary.law) (v := surfaceInput x) (u := u) (y := surfaceProfiles g x T) hi hu (r := r) hpr
    (P1602.viewOf_measurable g) hΦ' (h g hg) hs
  exact hd.mono fun w hw _ => hw

end CriticalFK.P1764
#print axioms CriticalFK.P1764.Gap7_of
