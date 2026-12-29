import CriticalFK.P1911Lower
import CriticalFK.P1911Bound
import CriticalFK.P1911Weight
import CriticalFK.P1911Load
import CriticalFK.P1911Frames
import CriticalFK.P1911Const
import CriticalFK.P1911Nested
import CriticalFK.P1911Mean

/-! P1911: **`H23.Gap6b`, the weight which takes the central loop away.** The weight is g = total / mass(colour of the marked loop) (`P1911.g`). Clauses `measurable`, `free`,
`colour`: P1911Defs. Clauses `proper`, `sphere`: P1911Half with `both_colours` (P1911Nested). Clause `finite`: from a lower bound at almost every point (P1911Bound), which is the
quotient of two limits in units: the mass of the finite weights (`normal_lower`, P1911Mean) and the load at a point near ∞ (`load_limit`, P1911Load), in almost
every frame (`frames`, P1911Frames).
The one named hypothesis is `S09.C5_19` (the coupling of the finite spheres with their limit, an earlier statement of Section 5). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539 P1704 P534

theorem sideOf_measurable (b : Bool) : Measurable fun z : SphereMarked => sideOf z b := by
  have h1 : Measurable fun z : SphereMarked => (z.1.1.1.2 : Measure ST3.Sphere) :=
    (P48.measurable_probability_coe.comp (show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable)).comp measurable_fst.fst.fst
  let κ : Kernel SphereMarked ST3.Sphere := ⟨fun z => (z.1.1.1.2 : Measure ST3.Sphere), h1⟩
  have : IsMarkovKernel κ := ⟨fun z => inferInstanceAs (IsProbabilityMeasure (z.1.1.1.2 : Measure ST3.Sphere))⟩
  have m2 : MeasurableSet {q : SphereMarked × ST3.Sphere | q.2 ∈ sideDomain q.1.2.1 b} :=
    (by fun_prop : Measurable fun q : SphereMarked × ST3.Sphere => ((q.1.2.1, b), q.2)) P170.measurableSet_side
  have m : Measurable fun z => κ z (Prod.mk z ⁻¹' {q : SphereMarked × ST3.Sphere | q.2 ∈ sideDomain q.1.2.1 b}) :=
    Kernel.measurable_kernel_prodMk_left m2
  exact m

/-- The quotient of the two limits. -/
theorem quotient_le {a b u : ℕ → ℝ≥0∞} (hu : ∀ j, u j ≠ 0 ∧ u j ≠ ⊤) {t m : ℝ≥0∞} (ha : t ≤ liminf (fun j => a j / u j) atTop)
    (hb : limsup (fun j => b j / u j) atTop ≤ m) : t / m ≤ liminf (fun j => a j * (b j)⁻¹) atTop := by
  calc t / m = t * m⁻¹ := div_eq_mul_inv _ _
    _ ≤ liminf (fun j => a j / u j) atTop * liminf (fun j => (b j / u j)⁻¹) atTop := by
        refine mul_le_mul' ha ?_
        rw [show (fun j => (b j / u j)⁻¹) = (fun j => b j / u j)⁻¹ from rfl]
        have e := ENNReal.inv_limsup (x := fun j => b j / u j) (l := atTop)
        exact (ENNReal.inv_le_inv.2 hb).trans e.le
    _ ≤ liminf (fun j => a j / u j * (b j / u j)⁻¹) atTop := ENNReal.le_liminf_mul
    _ = _ := by
        congr 1
        funext j
        obtain ⟨h0, h1⟩ := hu j
        rw [ENNReal.inv_div (Or.inl h1) (Or.inl h0), div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (u j)⁻¹, ENNReal.inv_mul_cancel h0 h1, one_mul]

/-- **The weight which takes the central loop away.** -/
theorem Gap6b_of (h19 : CriticalFK.S09.C5_19) : CriticalFK.H23.Gap6b := by
  intro h9 hL hC Ω _ _ n x hn hx hE hF
  obtain ⟨ℓ, hℓ, hpos⟩ := P1758.exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
  have mℓ : Measurable ℓ := hℓ.1
  have pn := hx.primary
  obtain ⟨-, hscale, hfin, -⟩ := id pn
  have pl : IsProbabilityMeasure x.primary.law := hx.primary.2.2.2.1.1
  have pμ : IsProbabilityMeasure (x.primary.law.map x.sphere) := (Measure.isProbabilityMeasure_map_iff hx.sphere.aemeasurable).2 inferInstance
  have hμ : x.primary.law.map x.sphere = normalizedFinite (P1919.exactMeasure ℓ) := hE ℓ hℓ
  have hs : x.primary.law.map x.sphere ≪ sphereMarkedLaw := hx.small.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hb : BothColours ℓ := both_colours h9 hC hℓ hpos
  have mg := g_measurable mℓ
  have e1 : ∫⁻ ω, g ℓ (x.sphere ω) ∂x.primary.law = 1 := by
    have e2 := congrArg (fun ν : Measure SphereSample => ν univ) (g_sphere mℓ hμ hb)
    have e3 : sphereSamplingLaw univ = 1 := by
      have : IsProbabilityMeasure sphereSamplingLaw := P191.sampling_probability _ _
      exact measure_univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, e3,
      lintegral_map mg hx.sphere] at e2
    exact e2
  have hside : ∀ᵐ ω ∂x.primary.law, ∀ b, sideOf (x.sphere ω) b ≠ 0 := by
    refine (ae_of_ae_map hx.sphere.aemeasurable (hs.ae_le (P705.good_marked hC h9))).mono fun ω h b => ?_
    obtain ⟨-, ⟨i, hi⟩, h6⟩ := h
    have := (h6 i).2.1 b
    unfold sideOf
    rw [← hi]; exact this.ne'
  have hms : ∀ b, Measurable fun z => sideOf z b := sideOf_measurable
  have hblue : ∀ᵐ ω ∂x.primary.law, (x.sphere ω).2.2 = false := by
    have h6 : ∀ᵐ z ∂x.primary.law.map x.sphere, z.2.2 = false :=
      hx.small.ae_le (ae_restrict_mem ((by fun_prop : Measurable fun z : SphereMarked => z.2.2) (measurableSet_singleton false)))
    exact ae_of_ae_map hx.sphere.aemeasurable h6
  -- one variable for all points
  have mρ : Measurable fun ω => ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) :=
    (P48.measurable_probability_coe.comp (show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable)).comp hx.sphere.fst.fst.fst
  obtain ⟨T, mT, hT1, hT2⟩ := transport x.primary.law mρ fun ω => (x.sphere ω).1.1.1.2.2
  have mT' : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → Measurable (T ρ) := fun ρ hρ =>
    (mT Unit (fun _ => ρ) measurable_const fun _ => hρ).comp (measurable_prodMk_left (x := ()))
  have hnorm := (total_loops h9 hL hC hℓ).le.trans (normal_lower h19 hC hℓ hpos)
  have hlow : ∀ᵐ ω ∂x.primary.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → (∀ b, δ < sideOf (x.sphere ω) b) →
      H23.reframed (g ℓ) (x.sphere ω) ≤ liminf (fun j => normal (n j) (x.primary.scale j) * reply (x.primary.scale j) δ (x.primary.finite j ω)) atTop := by
    filter_upwards [frames h9 hL hC hn hx hℓ hpos, hblue, hT2] with ω ⟨a1, a2, a3⟩ a4 a5 δ hδ hδ'
    have es : ∀ j, x.primary.scale j = unitScale (x.primary.finite j ω).1 := fun j => by rw [a1 j, hscale]; rfl
    refine lower_at mℓ a2 a4 mT' hT1 (a5 _ (fun j => P191.placed_probability _ _) a2.area) hδ' ?_
    filter_upwards [a3] with p ⟨b1, b2⟩ v hv
    have hv' : Tendsto (fun j => movedPlace (x.primary.placement ω j) p (v j)) atTop (𝓝 (OnePoint.infty : ST3.Sphere)) := by
      have e2 : (ST2.normalizingMap p).symm (p 2) = (OnePoint.infty : ST3.Sphere) := by
        have := (ST2.normalizingMap_spec b1).2 2
        rw [← this, Homeomorph.symm_apply_apply]; rfl
      rw [← e2]
      exact ((ST2.normalizingMap p).symm.continuous.tendsto _).comp hv
    have h6 := load_limit mℓ b2 hv' hδ
    have h7 : total ℓ ≤ liminf (fun j => normal (n j) (x.primary.scale j) / unitWeight (x.primary.finite j ω).1) atTop := by
      have h8 := hnorm.trans (Tendsto.liminf_le_liminf_comp hn.tendsto_atTop)
      refine h8.trans (le_of_eq ?_)
      congr 1; funext j
      rw [a1 j, hscale]; rfl
    have h9 := quotient_le (fun j => unit_pos (x.primary.finite j ω).1) h7 h6
    refine h9.trans (le_of_eq ?_)
    congr 1; funext j
    rw [es j]
  exact ⟨g ℓ, ⟨mg, g_free, ⟨markColour, part ℓ, markColour_measurable, part_measurable mℓ, fun z => rfl⟩, g_proper mℓ hμ hs hb, g_sphere mℓ hμ hb,
    bound_of hx.sphere hfin hF mg (by rw [e1]; exact ENNReal.one_ne_top) hside hms hlow⟩⟩

end CriticalFK.P1911
#print axioms CriticalFK.P1911.Gap6b_of
