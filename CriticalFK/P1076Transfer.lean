import CriticalFK.P1013Plan
import CriticalFK.P202SideWindow

/-! Transfer of geometric events from fixed side fields to an arbitrary
preliminary witness. Completion measurability is retained throughout. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1076
open S10 P801 P1013

def SideGeometry (W : S10.Wall) (s : Side) (h : Fld (sideWindow W s)) : Prop :=
  ∃ D : JordanHierarchy, D.tree.domain [] = W.side s ∧
    RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s) h) D ∧
    TreeRegular D

def sideEvent (s : Side) : Set (S10.Wall × PlaneField) :=
  {x | x.1.Valid → pole ∉ x.1.loop.trace →
    SideGeometry x.1 s (restrictField (sideWindow x.1 s) x.2)}

/-- The fixed-domain obligation, separate from joint measurability. -/
def FixedSides : Prop := ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace →
  ∀ s : Side, ∀ᵐ h ∂gffLaw (sideWindow W s) (fun _ => W.datum s),
    SideGeometry W s h

/-- The geometric event need only be measurable in finite completions. -/
def NullSideEvents : Prop := ∀ s : Side, P38.FiniteUniversallyMeasurable (sideEvent s)

theorem ae_compProd_of_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {K : Kernel α β} {E : Set (α × β)}
    (hE : NullMeasurableSet E (μ.compProd K))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, (a, b) ∈ E) :
    ∀ᵐ x ∂μ.compProd K, x ∈ E := by
  obtain ⟨B, hBE, hB, he⟩ := hE.compl.exists_measurable_subset_ae_eq
  have hb : ∀ᵐ a ∂μ, ∀ᵐ b ∂K a, (a, b) ∈ Bᶜ := by
    filter_upwards [h] with a ha
    filter_upwards [ha] with b hb using fun hbb => hBE hbb hb
  have hg := Measure.ae_compProd_of_ae_ae hB.compl hb
  filter_upwards [hg, he] with x hx heq
  exact not_not.mp fun hn => hx ((iff_of_eq heq).mpr hn)

theorem ae_campbell_of_windows {Q : Measure WallSample}
    (hs : SigmaFinite ((wallCampbell Q).map Prod.snd)) {R : PalmSample → Prop}
    (h : ∀ B : Set S10.Wall, MeasurableSet B →
      wallCampbell Q (Prod.snd ⁻¹' B) < ∞ → ∀ᵐ x ∂wallWindow Q B, R x) :
    ∀ᵐ x ∂wallCampbell Q, R x := by
  have hu : ⋃ k, (Prod.snd ⁻¹' spanningSets ((wallCampbell Q).map Prod.snd) k :
      Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  rw [← Measure.restrict_univ (μ := wallCampbell Q), ← hu]
  refine (ae_restrict_iUnion_iff _ _).2 fun k =>
    h _ (measurableSet_spanningSets _ k) ?_
  rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ k)]
  exact measure_spanningSets_lt_top _ k

theorem side_marginal {W : S10.Wall} (hW : W.Valid)
    {M : Measure PlaneField}
    (hM : M.map (fun h => (restrictField (sideWindow W .left) h,
      restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))) (s : Side) :
    M.map (restrictField (sideWindow W s)) =
      gffLaw (sideWindow W s) (fun _ => W.datum s) := by
  have hm := (Lib.N2_3R.measurable_restrictField (U := (⊤ : Window))
    (V := sideWindow W .left) le_top).prodMk
      (Lib.N2_3R.measurable_restrictField (U := (⊤ : Window))
        (V := sideWindow W .right) le_top)
  have := P202.isProbability_gff (P209.sideWindow_adm hW .left) (W.datum .left)
  have := P202.isProbability_gff (P209.sideWindow_adm hW .right) (W.datum .right)
  cases s with
  | left =>
    have he := congrArg (fun μ => μ.map Prod.fst) hM
    simpa only [Measure.map_map measurable_fst hm, Function.comp_def,
      Measure.map_fst_prod, measure_univ, one_smul] using he
  | right =>
    have he := congrArg (fun μ => μ.map Prod.snd) hM
    simpa only [Measure.map_map measurable_snd hm, Function.comp_def,
      Measure.map_snd_prod, measure_univ, one_smul] using he

/-- This reduction does not require measurability of the dependent field
restriction in the wall variable. Its joint event is completion measurable. -/
theorem regular_sides_of_fixed (hf : FixedSides) (hn : NullSideEvents)
    {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField} (hm : Measurable L) (hj : JointSideLaws Q L) :
    ∀ᵐ x ∂wallCampbell Q, ∀ s, ∃ D : JordanHierarchy,
      CanonicalSide x L s D ∧ TreeRegular D := by
  apply ae_all_iff.2
  intro s
  apply ae_campbell_of_windows hQ.2.2.2.2.2.2.2.2.2
  intro B hB hfin
  have : IsFiniteMeasure (wallWindow Q B) :=
    ⟨by simpa only [wallWindow, Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨K, hK, he, hk⟩ := hj B hB hfin
  have := hK
  have hnull := hn s (((wallWindow Q B).map Prod.snd).compProd K) inferInstance
  have hgeom : ∀ᵐ y ∂((wallWindow Q B).map Prod.snd).compProd K, y ∈ sideEvent s := by
    apply ae_compProd_of_null hnull
    filter_upwards [hk] with W hW
    have hg := hf W hW.1 hW.2.1 s
    rw [← side_marginal hW.1 hW.2.2 s] at hg
    exact (ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable hg).mono
      fun _ hh _ _ => hh
  rw [he] at hgeom
  have hh := ae_of_ae_map (measurable_snd.prodMk hm).aemeasurable hgeom
  have hv0 : ∀ᵐ W ∂(wallWindow Q B).map Prod.snd,
      W.Valid ∧ pole ∉ W.loop.trace := hk.mono fun _ hW => ⟨hW.1, hW.2.1⟩
  have hv := ae_of_ae_map measurable_snd.aemeasurable hv0
  filter_upwards [hh, hv] with x hx hv
  obtain ⟨D, hr, hd, hreg⟩ := hx hv.1 hv.2
  exact ⟨D, ⟨hr, hd⟩, hreg⟩

/-- Initial outline: fixed-side geometry and a common completed-measurable
event suffice; finite-window disintegration and exhaustion are proved above. -/
theorem Gap2_of_inputs
    (hf : S43.U6_1a → U6_1c_disk → BoundaryComparison → FixedSides)
    (hn : S43.U6_1a → NullSideEvents) : P1013.Gap2 := by
  intro hF hD hB p Q hQ L hm _ hj
  exact regular_sides_of_fixed (hf hF hD hB) (hn hF) hQ hm hj

#print axioms regular_sides_of_fixed
#print axioms Gap2_of_inputs
end CriticalFK.P1076
