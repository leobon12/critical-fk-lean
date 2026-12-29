import CriticalFK.P1704Main

/-! P534: **the weight which takes the central loop away**, and its way through the choice of the charts and of the marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 P1637 P1704

/-- The finite sample without its central loop. -/
def dropFlag (z : PalmSample) : Σ k : ℕ, FiniteSample k := ⟨z.1, z.2.1⟩

theorem dropFlag_measurable : Measurable dropFlag :=
  P191.measurable_sigma_out _ fun k => (P191.measurable_sigma_in (E := fun k => FiniteSample k) k).comp measurable_fst

/-- With the density `g`, a function of the marked sphere which reads the sphere and one bit only (the colour of the marked side) and not the three marks, the sphere without its central loop has its own law, and
every finite map without its central loop has nearly its own law. `op` says which tests are allowed: `meanMarks` for the maps without area marks, `id` for all. -/
structure Freed (op : (PalmSample → ℝ≥0∞) → PalmSample → ℝ≥0∞) {Ω : Type} [MeasurableSpace Ω] (n : ℕ → ℕ) (y : RawSurfaceData Ω)
    (g : S09.SphereMarked → ℝ≥0∞) : Prop where
  measurable : Measurable g
  free : ∀ (z : S09.SphereMarked) (m : Fin 3 → ST3.Sphere), g ((z.1.1, m), z.2) = g z
  colour : ∃ (c : S09.SphereMarked → Bool) (w : S09.SphereSample × Bool → ℝ≥0∞), Measurable c ∧ Measurable w ∧ ∀ z, g z = w (z.1, c z)
  proper : ∀ᵐ z ∂y.primary.law.map y.sphere, g z ≠ 0 ∧ g z ≠ ⊤
  sphere : ((y.primary.law.map y.sphere).withDensity g).map Prod.fst = S09.sphereSamplingLaw
  finite : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ f : (Σ k : ℕ, FiniteSample k) → ℝ≥0∞, Measurable f → (∀ s, f s ≤ 1) →
    ∫⁻ ω, g (y.sphere ω) * op (f ∘ dropFlag) (y.primary.finite j ω) ∂y.primary.law ≤
      ∫⁻ s, f ⟨n j, s⟩ ∂finiteLaw (n j) + ENNReal.ofReal ε

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ}

/-- **The marks may be drawn again**: the weight for maps without marks is one for maps with fresh marks. -/
theorem freed_fresh {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere} {g : S09.SphereMarked → ℝ≥0∞}
    [SFinite x.primary.law]
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
    (hf : ∀ j, Measurable (x.primary.finite j)) (hc : HasMeasurableCharts x.primary) (hs : Measurable (fresh x T).sphere)
    (hlaw : (fresh x T).primary.law.map (fresh x T).sphere = x.primary.law.map x.sphere) (h : Freed meanMarks n x g) :
    Freed id n (fresh x T) g := by
  refine ⟨h.measurable, h.free, h.colour, by rw [hlaw]; exact h.proper, by rw [hlaw]; exact h.sphere, fun ε hε => ?_⟩
  filter_upwards [h.finite ε hε] with j hj f hf1 hf2
  refine le_trans (le_of_eq ?_) (hj f hf1 hf2)
  have hF : Measurable (f ∘ dropFlag) := hf1.comp dropFlag_measurable
  have hm := finite_measurable hT hf hc j
  have hgm : Measurable fun s => g ((fresh x T).sphere s) * (f ∘ dropFlag) ((fresh x T).primary.finite j s) :=
    (h.measurable.comp hs).mul (hF.comp hm)
  change ∫⁻ s, g ((fresh x T).sphere s) * (f ∘ dropFlag) ((fresh x T).primary.finite j s) ∂x.primary.law.prod cube = _
  rw [lintegral_prod _ hgm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have e1 : ∀ u : Fin 3 → ℝ, g ((fresh x T).sphere (ω, u)) = g (x.sphere ω) := fun u => h.free (x.sphere ω) _
  simp only [e1]
  have h2 : Measurable fun u : Fin 3 → ℝ => (f ∘ dropFlag) ((fresh x T).primary.finite j (ω, u)) := (hF.comp hm).comp measurable_prodMk_left
  rw [lintegral_const_mul _ h2]
  congr 1
  unfold meanMarks
  rw [← (stage_law hT hl j ω).1]
  have h1 : Measurable fun m : Marks (x.primary.finite j ω) => (f ∘ dropFlag) (remark (x.primary.finite j ω) m) :=
    hF.comp ((embed_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  have h3 : Measurable fun u : Fin 3 → ℝ => newMarks (x.primary.finite j ω) (points x.primary T j (ω,u)) :=
    (newAt_measurable _).comp (measurable_const.prodMk ((points_meas hT hf hc j).comp measurable_prodMk_left))
  exact (lintegral_map h1 h3).symm

end CriticalFK.P534
