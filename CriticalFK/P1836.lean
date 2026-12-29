import CriticalFK.P1836Extract
import CriticalFK.P1836Facts
import CriticalFK.P1836Mean
import CriticalFK.P1830Plan

/-! P1836: **`P1830.Gap3`**. The chance of a loop l of the label v is g(e^h ℓ(l)) / Σ g, g(s) = s^5 exp(-s-1/s) (`chanceOf`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830 ST3 S09

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem scale_nonneg (hx : IsSurface κ x) (j : ℕ) : 0 ≤ x.primary.scale j := by
  cases κ with
  | free => exact (hx.1.1.1.2.1 j).1.le
  | unit n => rw [hx.1.2.1]; exact zero_le_two.trans (le_max_left _ _)

theorem chanceOf_measurable {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) : Measurable (chanceOf ℓ) := by
  have h1 : Measurable (P1758.total P1816.shape ℓ) :=
    Measurable.lintegral_kernel_prod_right' (κ := P1758.loopsOf) (P1758.loopWeight_measurable P1816.shape hℓ)
  have h2 : Measurable fun p : Label × Loop => ((p.1.1,p.2) : P1758.Place × Loop) := measurable_fst.fst.prodMk measurable_snd
  exact (((P1758.loopWeight_measurable P1816.shape hℓ).comp h2).div (h1.comp measurable_fst.fst)).ennreal_toReal

/-- Along a subsequence the chances converge. -/
theorem along_of (hx : IsSurface κ x) (hn : MarksNear x) (hw : P1830.Gap2) {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ)
    (hg : ∀ᵐ ω ∂x.primary.law, Good ℓ x ω) {r : ℕ → ℕ} (hr : StrictMono r) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂x.primary.law,
      IsChance (label .marks x ω) (chanceOf ℓ) ∧
        ChancesTo (x.primary.scale ∘ (r ∘ s)) (fun j => bare x ((r ∘ s) j) ω) (label .marks x ω) (chanceOf ℓ) := by
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hP := scale_atTop hx
  -- the marks and the window
  obtain ⟨s₁, hs₁, h1⟩ := fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  obtain ⟨s₂, hs₂, h2⟩ := fast_subsequence (A := fun ε j => {ω | ∃ i : Loops (bare x j ω),
      ε * x.primary.scale j ≤ S03.bluePerimeter (ST1.representative (bare x j ω).2.1) i ∧
      ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative (bare x j ω).2.1) i)
        (S03.redPerimeter (ST1.representative (bare x j ω).2.1) i)}) (hw κ Ω x hx)
    (fun j a b hab ω ⟨i, h, h'⟩ => ⟨i, (mul_le_mul_of_nonneg_right hab (scale_nonneg hx j)).trans h, h'⟩) (hr.comp hs₁)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hP.comp ((hr.comp hs₁).comp hs₂).tendsto_atTop).eventually_gt_atTop 1)
  have hs₃ : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  set u : ℕ → ℕ := s₁ ∘ s₂ ∘ fun n => n + N with hu
  have hum : StrictMono u := hs₁.comp (hs₂.comp hs₃)
  have hR : StrictMono (r ∘ u) := hr.comp hum
  have hP1 (j) : 1 < x.primary.scale ((r ∘ u) j) := hN (j + N) (Nat.le_add_left _ _)
  have near : ∀ᵐ ω ∂x.primary.law, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω ((r ∘ u) j) z) z ≤ ε := by
    filter_upwards [h1] with ω h ε hε
    refine ((hs₂.comp hs₃).tendsto_atTop.eventually (h ε hε)).mono fun j hj z => ?_
    by_contra hc
    exact hj ⟨z, not_le.1 hc⟩
  have window : ∀ᵐ ω ∂x.primary.law, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i : Loops (bare x ((r ∘ u) j) ω),
      ε * x.primary.scale ((r ∘ u) j) ≤ S03.bluePerimeter (ST1.representative (bare x ((r ∘ u) j) ω).2.1) i →
      S03.centralWindow (S03.bluePerimeter (ST1.representative (bare x ((r ∘ u) j) ω).2.1) i)
        (S03.redPerimeter (ST1.representative (bare x ((r ∘ u) j) ω).2.1) i) := by
    filter_upwards [h2] with ω h ε hε
    refine (hs₃.tendsto_atTop.eventually (h ε hε)).mono fun j hj i hi => ?_
    by_contra hc
    exact hj ⟨i, hi, hc⟩
  have tracks : ∀ᵐ ω ∂x.primary.law, Tracks ℓ (x.primary.scale ∘ (r ∘ u)) (fun j => bare x ((r ∘ u) j) ω) (label .marks x ω) := by
    filter_upwards [hg, near, window] with ω a1 a2 a3 using a1.tracks hR hP a2 a3
  -- the mean share of the small loops
  let τ : ℕ → ℝ := fun m => ∫ ω, (1 - cut m (centre x ω).diameter) ∂x.primary.law
  have bound (m : ℕ) (d : ℝ) : ‖1 - cut m d‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (cut_le _ _))]
    exact sub_le_self _ (cut_nonneg _ _)
  have lim (m : ℕ) : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => 1 - cut m (P539.centralRead (x.primary.finite ((r ∘ u) j) ω)).diameter)
      atTop (𝓝 (1 - cut m (centre x ω).diameter)) := by
    filter_upwards [hg, near] with ω a1 a2
    exact tendsto_const_nhds.sub ((((cut_continuous m).comp P140.loop_diameter_continuous).tendsto _).comp (a1.centre_limit hR a2))
  have hT (m : ℕ) : Tendsto (fun j => ∫ ω, (1 - cut m (P539.centralRead (x.primary.finite ((r ∘ u) j) ω)).diameter) ∂x.primary.law)
      atTop (𝓝 (τ m)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun j => (central_cut_measurable hx m _).aestronglyMeasurable)
      (integrable_const 1) (fun j => Eventually.of_forall fun ω => bound m _) (lim m)
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := x.primary.law) (F := fun m ω => 1 - cut m (centre x ω).diameter)
      (f := fun _ => 1 - 1) (fun _ => 1)
      (fun m => aestronglyMeasurable_of_tendsto_ae atTop (fun j => (central_cut_measurable hx m ((r ∘ u) j)).aestronglyMeasurable) (lim m))
      (integrable_const 1) (fun m => Eventually.of_forall fun ω => bound m _)
      (hg.mono fun ω h => tendsto_const_nhds.sub (cut_limit h.centre_pos))
    simpa using this
  obtain ⟨φ, hφ, hlim⟩ := extract (μ := x.primary.law)
    (A := fun m j ω => above (x.primary.scale ((r ∘ u) j)) m (bare x ((r ∘ u) j) ω))
    (U := fun j ω => totalAt (x.primary.scale ((r ∘ u) j)) (bare x ((r ∘ u) j) ω))
    (S := fun m ω => aboveOf ℓ (label .marks x ω) m) (τ := τ)
    (fun m j => (above_measurable _ m).comp (bare_measurable hx _)) (fun j => (total_measurable _).comp (bare_measurable hx _))
    (fun m j ω => above_bounds (scale_nonneg hx _) m _)
    (by
      filter_upwards [hg, tracks] with ω a1 a2 m
      obtain ⟨e, he⟩ := a2.loops.matched
      exact above_limit a1.pos a2 he m)
    (hg.mono fun ω h => aboveOf_mono h.pos) (hg.mono fun ω h => aboveOf_pos h.pos h.central.choose)
    (fun m => (hT m).congr fun j => (rest_mean hx m _ (hP1 j)).symm) hτ
  refine ⟨u ∘ φ, hum.comp hφ, ?_⟩
  filter_upwards [hg, near, window, hlim] with ω a1 a2 a3 ⟨s, b1, b2, b3⟩
  have ht := hφ.tendsto_atTop
  have a4 := a1.tracks (r := (r ∘ u) ∘ φ) (hR.comp hφ) hP (fun ε hε => ht.eventually (a2 ε hε)) fun ε hε => ht.eventually (a3 ε hε)
  obtain ⟨e, he⟩ := a4.loops.matched
  exact ⟨isChance_of a1.pos hℓ b1 b2, chances_of a1.pos a4 he a1.inj hℓ (fun j => hP1 (φ j)) b1 b2 b3⟩

/-- **`P1830.Gap3`**, from the law of CLE₄ on the sphere and the cut identity. -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1830.Gap3 := by
  intro hw κ Ω _ x hx hn
  obtain ⟨ℓ, hℓ, hp⟩ := P1758.exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
  have hg := good_facts hC h9 hx hℓ hp
  refine ⟨chanceOf ℓ, chanceOf_measurable hℓ.borel, fun _ => ENNReal.toReal_nonneg, ?_, fun r hr => ?_⟩
  · obtain ⟨s, -, h⟩ := along_of hx hn hw hℓ.borel hg strictMono_id
    exact h.mono fun _ h => h.1
  · obtain ⟨s, hs, h⟩ := along_of hx hn hw hℓ.borel hg hr
    exact ⟨s, hs, h.mono fun _ h => h.2⟩

end CriticalFK.P1836

#print axioms CriticalFK.P1836.Gap3_of
