import CriticalFK.P1065Field
import CriticalFK.P206SleeveLocal
import CriticalFK.P205Level

/-! Boundary traces only see the field off one point, so the two lifts of the
punctured field and the lift of the whole field give the same heights up to
their integer shifts. Swap of the two kernels of a product. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1065
open S10 P801 P1018 P205

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

/-- Sleeve tests avoid `0` eventually, wherever `0` lies: inside the side, on
the loop, or outside. -/
theorem sleeve_punctured {f : SphereMap} {V : Region} (hf : Extended f disc V) (θ : ℝ)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ points deletedPlane := by
  rw [Lib.N35_1.points_deletedPlane]
  by_cases h0 : pt 0 ∈ V
  · filter_upwards [P206.transported_support_collar hf θ hψ (coord_spec hf h0).1] with n hn z hz h
    rw [mem_singleton_iff.1 h] at hz
    exact lt_irrefl _ (hn 0 hz).2
  · filter_upwards [P206.transported_support_collar hf θ hψ zero_lt_one] with n hn z hz h
    rw [mem_singleton_iff.1 h] at hz
    exact h0 (hn 0 hz).1

/-- Two fields which differ by the constant `d` off the origin. -/
def OffZero (h k : PlaneField) (d : ℝ) : Prop :=
  ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points deletedPlane → k φ = h φ + d * mass φ

theorem trace_offZero {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {h k : PlaneField} {c d : ℝ} (hd : OffZero h k d) (hc : AngularTrace h f c) :
    AngularTrace k f (c + d) := by
  intro θ ψ hψ
  have h1 := (hc θ ψ hψ).add_const (d * ∫ t, ψ t)
  rw [← add_mul] at h1
  refine h1.congr' ?_
  filter_upwards [mass_sleeve hf θ hψ, sleeve_punctured hf θ hψ] with n hn hs
  rw [hd _ hs, hn]

theorem ae_fullPair_swap (ρ σ : Measure WallSample) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] {A : AuxiliaryField × (WallSystem × WallSystem) → Prop}
    (h : ∀ᵐ y ∂fullPair σ ρ, A y) : ∀ᵐ y ∂fullPair ρ σ, A (y.1, (y.2.2, y.2.1)) := by
  have he : (fullPair ρ σ).map (Prod.map id Prod.swap) = fullPair σ ρ := by
    unfold fullPair
    rw [← Kernel.map_prod_swap ρ.condKernel σ.condKernel, Measure.compProd_map measurable_swap]
  rw [← he] at h
  exact ae_of_ae_map (measurable_id.prodMap measurable_swap).aemeasurable h

/-- Deterministic assembly for one sample. `J` is a full field which reads as
the common punctured field. The two one-sided facts hold in the lift `J.rep`. -/
theorem rootedComparison_of {a b : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {p : Bool}
    {d i : ℝ} {m : PlaneField} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hh : OffZero h m i) (hk : OffZero k m (i - d))
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (hstar : ∀ (V W : S10.Wall) (t s : Side) (c e : ℝ), Occurs T V → Occurs S W →
      b ∉ V.side t → a ∉ W.side s → AngularTrace m (sideChart V t) c →
      AngularTrace m (sideChart W s) e → W.side s ⊆ V.side t → 2 * heightGap ≤ |e - c| →
      ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t)
    (hcross : ∀ (W V : S10.Wall) (s t : Side) (c e : ℝ), Occurs S W → Occurs T V →
      a ∉ W.side s → b ∉ V.side t → AngularTrace m (sideChart W s) c →
      AngularTrace m (sideChart V t) e → 2 * heightGap ≤ |e - c| →
      ¬ ProperBoundaryComponent (W.side s) (V.side t)) :
    RootedComparison a b h k S T d := by
  have hW : ∀ W, Occurs S W → ∀ s, AngularTrace m (sideChart W s) (realSideMean h W s + i) :=
    fun W hW s => trace_offZero (sideChart_spec (hS.1 W hW).1 s).1 hh ((hs.1 W hW).2 s)
  have hV : ∀ V, Occurs T V → ∀ t,
      AngularTrace m (sideChart V t) (realSideMean k V t + (i - d)) :=
    fun V hV t => trace_offZero (sideChart_spec (hT.1 V hV).1 t).1 hk ((ht.1 V hV).2 t)
  refine ⟨?_, ?_, ?_⟩
  · intro W V s t hWS hVT ha hb hsub hg
    refine hstar V W t s _ _ hVT hWS hb ha (hV V hVT t) (hW W hWS s) hsub ?_
    convert hg using 2
    ring
  · intro W V s t hWS hVT ha hb hg
    refine hcross W V s t _ _ hWS hVT ha hb (hW W hWS s) (hV V hVT t) ?_
    rw [← abs_neg]
    convert hg using 2
    ring
  · intro W V s t hWS hVT _ _ he
    have h1 := hW W hWS s
    have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
    rw [hc] at h1
    have := trace_unique h1 (hV V hVT t)
    linarith

#print axioms rootedComparison_of
#print axioms ae_fullPair_swap

end CriticalFK.P1065
