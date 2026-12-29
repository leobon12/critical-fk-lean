import CriticalFK.P1637Weld
import CriticalFK.P660FanGood

/-! P1637: `TreeDetermines` cut in two: the cells of the two glued spheres correspond under a homeomorphism; and the cells with the
tree determine area, loops and lengths. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01 S48

/-- Homeomorphism of the sphere which keeps the orientation. -/
def Direct (g : ST1.Sphere ≃ₜ ST1.Sphere) : Prop := ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id _)

/-- Two pairs of fans with the same tree: their cells correspond under a homeomorphism of the sphere. -/
def CellsAgree : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) (q q' : Y → Core Z), Measurable q → Measurable q' →
      μ.map q = coreLaw Φ → μ.map q' = coreLaw Φ → (∀ᵐ y ∂μ, coreTree Φ (q y) = coreTree Φ (q' y)) →
      ∀ᵐ y ∂μ, ∀ e e', Welded Φ (q y).2 e → Upright e → Welded Φ (q' y).2 e' → Upright e' →
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, Direct g ∧ ∀ A, g '' gluedCell Φ (q y).2 e A = gluedCell Φ (q' y).2 e' A

/-- Two pairs of fans with the same tree AND the same cells on the sphere: a marked sphere which fits to one fits to the other. -/
def CellsFit : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) (q q' : Y → Core Z), Measurable q → Measurable q' →
      μ.map q = coreLaw Φ → μ.map q' = coreLaw Φ → (∀ᵐ y ∂μ, coreTree Φ (q y) = coreTree Φ (q' y)) →
      ∀ᵐ y ∂μ, ∀ e e' E, Welded Φ (q y).2 e → Upright e → Welded Φ (q' y).2 e' → Upright e' →
        (∀ A, gluedCell Φ (q y).2 e A = gluedCell Φ (q' y).2 e' A) → Fits Φ (q' y).2 e' E → Fits Φ (q y).2 e E

section move
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The weld e followed by g. -/
def after (g : ST1.Sphere ≃ₜ ST1.Sphere) (e : Bool → S08.SphereClosureMap) : Bool → S08.SphereClosureMap := fun side =>
  (⟨g, g.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp (e side)

theorem after_ext (g : ST1.Sphere ≃ₜ ST1.Sphere) (e : Bool → S08.SphereClosureMap) (side : Bool) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : S08.closureExtension (after g e side) w = g (S08.closureExtension (e side) w) := by
  rw [ext_apply _ hw, ext_apply _ hw]; rfl

theorem after_image (g : ST1.Sphere ≃ₜ ST1.Sphere) (e : Bool → S08.SphereClosureMap) (side : Bool) {S : Set ℂ}
    (hS : S ⊆ Metric.closedBall (0 : ℂ) 1) :
    S08.closureExtension (after g e side) '' S = g '' (S08.closureExtension (e side) '' S) := by
  rw [image_image]; exact image_congr fun w hw => after_ext g e side (hS hw)

theorem after_range (g : ST1.Sphere ≃ₜ ST1.Sphere) (e : Bool → S08.SphereClosureMap) (side : Bool) :
    range (after g e side) = g '' range (e side) := range_comp g (e side)

theorem after_welded (h0 : Φ.start = none) {q : ℝ × (Bool → Z)} (hd : ∀ side, RegularDisk (rootDisk Φ q side))
    {e : Bool → S08.SphereClosureMap} (h : Welded Φ q e) (g : ST1.Sphere ≃ₜ ST1.Sphere) : Welded Φ q (after g e) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have hl : ∀ side t, (Φ.rooted (q.2 side) []).label t ∈ Metric.closedBall (0 : ℂ) 1 := fun side t =>
    mem_closedBall_zero_iff.2 (P660.label_norm (rooted_regular h0 (hd side)) t).le
  refine ⟨g.injective.comp a1, g.injective.comp a2, ?_, ?_, fun t => ?_⟩
  · rw [after_range, after_range, ← image_union, a3, image_univ, g.surjective.range_eq]
  · rw [after_range, after_range, ← image_inter g.injective, a4, after_image g e false Metric.sphere_subset_closedBall]
  · rw [after_ext g e false (hl false t), after_ext g e true (hl true (-t)), a5]

theorem after_upright {e : Bool → S08.SphereClosureMap} (h : Upright e) {g : ST1.Sphere ≃ₜ ST1.Sphere} (hg : Direct g) :
    Upright (after g e) := by
  obtain ⟨k, hk, hw⟩ := h
  refine ⟨k.trans g, ?_, fun w => congrArg g (hw w)⟩
  exact hg.comp hk

end move

theorem fans_both {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ)
    {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) : ∀ᵐ q ∂coreLaw Φ, ∀ s, p (q.2.2 s) := by
  have hΦ := h.2.2.2.1
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  refine ae_all_iff.2 fun s => ?_
  change ∀ᵐ q ∂(fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law))), p (q.2.2 s)
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hp))

/-- **The tree determines the glued spheres**, from the two pieces. -/
theorem treeDetermines_of (hE : EmbeddingExists) (h1 : CellsAgree) (h2 : CellsFit) : TreeDetermines := by
  intro Ω Z _ _ _ _ T Φ h h0 Y _ _ μ q q' hq hq' hl hl' ht
  obtain ⟨K, hK, -⟩ := hE Ω Z T Φ h h0
  have iK := hK.markov
  have s1 : SFinite (coreLaw Φ) := by
    have := h.2.2.2.1
    have a1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have a2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    have a3 : SFinite fairBit := by unfold fairBit; infer_instance
    unfold coreLaw; infer_instance
  have hweld : ∀ᵐ p ∂coreLaw Φ, ∃ e, Welded Φ p.2 e ∧ Upright e := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hK.glued] with p hp
    obtain ⟨E, e, a1, a2, -⟩ := hp.exists
    exact ⟨e, a1, a2⟩
  have hgood := fans_both h (P660.goodFan_ae h)
  rw [← hl] at hweld hgood
  filter_upwards [h1 Ω Z T Φ h h0 Y μ q q' hq hq' hl hl' ht, h2 Ω Z T Φ h h0 Y μ q q' hq hq' hl hl' ht,
    ae_of_ae_map hq.aemeasurable hweld, ae_of_ae_map hq.aemeasurable hgood] with y a1 a2 ⟨e, b1, b2⟩ a4 E ⟨e', c1, c2, c3⟩
  obtain ⟨g, d1, d2⟩ := a1 e e' b1 b2 c1 c2
  have k1 := after_welded h0 (fun side => (a4 side).1) b1 g
  have k2 := after_upright b2 d1
  refine ⟨after g e, k1, k2, a2 _ e' E k1 k2 c1 c2 (fun A => ?_) c3⟩
  rw [← d2 A]
  exact after_image g e _ ((a4 _).2.2 _).image_subset

end CriticalFK.P1637
#print axioms CriticalFK.P1637.treeDetermines_of
