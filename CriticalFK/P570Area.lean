import CriticalFK.P570Subwalk
import CriticalFK.P352
import CriticalFK.P186Arrays
import CriticalFK.P519Versions
import CriticalFK.P49Sampling
import CriticalFK.I01DefsOrdinary

/-! P570: along an ordinary extraction the drawn edges shrink on the whole sphere and the areas of the uniformized
maps converge to the area of the limit state. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P570
open I01

variable {k : ℕ}

/-- The area of the uniformized map of a sample. -/
def areaRead (z : PalmSample) : ST2.SphereProbability :=
  ST4.embeddedArea (ST1.representative z.2.1.1.1).1 z.2.1.1.2

theorem areaRead_measurable : Measurable areaRead := by
  refine P519.palm_measurable (f := fun y : (Σ k : ℕ, FiniteSample k) =>
    (ST4.embeddedArea (ST1.representative y.2.1.1).1 y.2.1.2 : ST2.SphereProbability)) fun k => ?_
  have h : Measurable fun s : ST1.Sample (ST4.size k) =>
      (ST4.embeddedArea (ST1.representative s.1).1 s.2 : ST2.SphereProbability) :=
    P418.sigma_measurable fun c => (P266.area_continuous _).measurable
  exact h.comp measurable_fst

/-- Each point of a lifted edge lies in one flag with its middle point. -/
theorem edge_flag (c : ST1.F (ST4.size k)) (d : DartCode) (s : ℝ) :
    ∃ (g : ST1.Flag (ST4.size k)) (p q : ST1.Triangle),
      P502.liftEdge c d s = ST1.flagInclusion (ST1.representative c).1.val g p ∧
      P502.liftEdge c d (1/2) = ST1.flagInclusion (ST1.representative c).1.val g q := by
  have h2 : P502.liftEdge c d (1/2) =
      ST1.flagInclusion (ST1.representative c).1.val (dartOf k d, false) (ST1.triangleCorner 1) := by
    simp [P502.liftEdge]
  by_cases h : s ≤ 1/2
  · exact ⟨_, _, _, by simp only [P502.liftEdge, h, ite_true]; rfl, h2⟩
  · refine ⟨_, _, ST1.triangleCorner 1, by simp only [P502.liftEdge, h, ite_false]; rfl, h2.trans ?_⟩
    exact (P368.side _ 0 _ _ (by simp [ST1.barycentric, ST1.triangleCorner])).symm

variable {Ω : Type} [MeasurableSpace Ω]

/-- The sphere of flags of the j-th map. -/
abbrev Flags (x : OrdinaryData Ω) (i : ℤ) (j : ℕ) (ω : Ω) : Type :=
  ST1.FlagSphere (ST1.representative (x.finite i j ω).2.1.1.1).1.val

/-- The comparison of the placements with the uniformizations, as homeomorphisms of the sphere. -/
theorem comparison_maps {x : OrdinaryData Ω} {i : ℤ} {ω : Ω} (h : x.NormalizedComparison i ω) :
    ∃ (H : ∀ j, Flags x i j ω ≃ₜ ST1.Sphere) (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere),
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ (g : ST1.Flag (ST4.size (x.finite i j ω).1)) (p q : ST1.Triangle),
        dist (H j (ST1.flagInclusion (ST1.representative (x.finite i j ω).2.1.1.1).1.val g p))
          (H j (ST1.flagInclusion (ST1.representative (x.finite i j ω).2.1.1.1).1.val g q)) < ε) ∧
      S09.FiniteWeakly (fun j => (ST1.area (ST1.representative (x.finite i j ω).2.1.1.1).1.val).map (H j))
        ((x.limit ω).1.1.1.2 : Measure ST1.Sphere) ∧
      TendstoUniformly (fun j => f j) (S16.prescribedNormalization (x.limit ω).1.2) atTop ∧
      ∀ j z, f j (H j z) = ST4.uniformization (ST1.representative (x.finite i j ω).2.1.1.1).1
        (x.finite i j ω).2.1.1.2 z := by
  obtain ⟨H, -, h1, h2, -, -, h3⟩ := h
  choose e he using fun j => P502.uniformization_homeomorph
    (ST1.representative (x.finite i j ω).2.1.1.1).1 (x.finite i j ω).2.1.1.2
  let H' : ∀ j, Flags x i j ω ≃ₜ ST1.Sphere := H
  refine ⟨H', fun j => (H' j).symm.trans (e j), h1, h2, ?_, fun j z => ?_⟩
  · refine fun u hu => (h3 u hu).mono fun j hj z => ?_
    have q := hj z
    try simp only [P418.uniformization_eq] at q
    have q2 := he j ((H' j).symm z)
    change (_, e j ((H' j).symm z)) ∈ u
    rw [← q2]
    exact q
  · exact (congrArg (e j) ((H' j).symm_apply_apply z)).trans (he j z).symm

/-- All drawn edges are eventually short, uniformly on the sphere. -/
theorem fine_eventually {x : OrdinaryData Ω} {i : ℤ} {ω : Ω} (h : x.NormalizedComparison i ω) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, Fine (x.finite i j ω).2.1 ε := by
  obtain ⟨H, f, h1, -, h3, h4⟩ := comparison_maps h
  obtain ⟨δ, hδ, hm⟩ := P352.modulus h3 (half_pos hε)
  filter_upwards [hm, h1 δ hδ] with j hj hf d s t
  have key (r : ℝ) : dist (edgePoint (x.finite i j ω).2.1 d r) (edgePoint (x.finite i j ω).2.1 d (1/2)) < ε / 2 := by
    have hE (r : ℝ) : edgePoint (x.finite i j ω).2.1 d r =
        f j (H j (P502.liftEdge (x.finite i j ω).2.1.1.1 d r)) := by
      rw [h4]
      simp only [edgePoint, P502.liftEdge, P418.uniformization_eq]
    obtain ⟨g, p, q, e1, e2⟩ := edge_flag (x.finite i j ω).2.1.1.1 d r
    rw [hE, hE, e1, e2]
    exact (hj _ _ (hf g p q)).2.1
  calc _ ≤ _ := dist_triangle_right _ _ (edgePoint (x.finite i j ω).2.1 d (1/2))
    _ < ε / 2 + ε / 2 := add_lt_add (key s) (key t)
    _ = ε := add_halves ε

theorem area_limit {x : OrdinaryData Ω} {i : ℤ} {ω : Ω} (h : x.NormalizedComparison i ω) :
    Tendsto (fun j => areaRead (x.finite i j ω)) atTop (𝓝 (x.state ω).2) := by
  obtain ⟨H, f, -, h2, h3, h4⟩ := comparison_maps h
  have h5 := P352.area_transfer h3 h2
  refine (P186.finiteWeakly_iff _ _).1 ?_
  have e1 : ((x.state ω).2 : Measure ST2.Sphere) = ((x.limit ω).1.1.1.2 : Measure ST1.Sphere).map
      (S16.prescribedNormalization (x.limit ω).1.2) := P49.reembeddedArea_exact _ _
  have e2 (j : ℕ) : (areaRead (x.finite i j ω) : Measure ST2.Sphere) =
      ((ST1.area (ST1.representative (x.finite i j ω).2.1.1.1).1.val).map (H j)).map (f j) := by
    refine (ST4.embeddedArea_exact_of P266.FiniteMeasureFacts_holds _ _).trans ?_
    rw [Measure.map_map (f j).continuous.measurable (H j).continuous.measurable]
    exact congrArg (fun g => Measure.map g _) (funext fun z => (h4 j z).symm)
  simp only [e1, e2]
  exact h5

end CriticalFK.P570

#print axioms CriticalFK.P570.fine_eventually
#print axioms CriticalFK.P570.area_limit
