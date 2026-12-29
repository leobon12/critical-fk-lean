import CriticalFK.P567Labels

/-! Specializing the finite safe-cap refinement to the dense labels. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal

namespace CriticalFK.P567

/-- Data of one finite cap refinement. Its choices do not depend on the
integer offset used subsequently in the shortcut certificate. -/
structure CapData where
  radius : ℝ
  corridor : ℝ
  probability : ℝ
  bins : ℕ
  cap : Fin bins → Fin 2 → Set I01.prototypeChart.1
  safe : Fin bins → Fin 2 → Set I01.prototypeChart.1
  V : Fin bins → Set I01.prototypeChart.1
  S : Fin bins → Set I01.prototypeChart.1

def CapData.ball (r : CapData) : Window :=
  ⟨Metric.ball 0 r.radius, Metric.isOpen_ball⟩

def CapData.determined (r : CapData) : Set (PlaneField × S10.AuxiliaryField) :=
  {F | ∃ wall side, S16.WholeWallAround F
    (Subtype.val '' S17.buffer (O := I01.prototypeChart.1)
      I01.shellGeometry I01.prototypeShell) r.ball wall side}

def CapData.Geometry (r : CapData) : Prop :=
  0 < r.corridor ∧ 0 < r.probability ∧
  ∀ b, IsOpen (r.V b) ∧ IsOpen (r.S b) ∧ IsCompact (closure (r.V b)) ∧
    closure (r.V b) ⊆ r.S b ∧ IsCompact (closure (r.S b)) ∧
    closure (r.S b) ⊆ S17.buffer I01.shellGeometry I01.prototypeShell ∧
    Disjoint (closure (r.cap b 0)) (closure (r.cap b 1)) ∧
    ∀ j, IsOpen (r.cap b j) ∧ IsOpen (r.safe b j) ∧
      IsCompact (closure (r.safe b j)) ∧ closure (r.safe b j) ⊆ r.cap b j ∧
      closure (r.cap b j) ⊆ r.V b

def CapData.Realizes {Ω : Type} [MeasurableSpace Ω] (r : CapData)
    (x : I01.OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (a A e : ℝ) (i : ℤ) : Prop :=
  ∃ (f : I01.OrdinaryFieldSample Ω → I01.OrdinaryShortcutDatum)
    (event : Fin r.bins → Set (I01.OrdinaryFieldSample Ω)),
    Measurable f ∧ ENNReal.ofReal r.probability ≤ I01.ordinaryFieldLaw x (⋃ b, event b) ∧
    ∀ b, MeasurableSet (event b) ∧
      (∃ chance : S15.LocalPair r.ball → ℝ≥0∞, Measurable chance ∧
        ∀ᵐ F ∂(I01.ordinaryFieldLaw x).map (I01.ordinaryFields x),
          F ∈ r.determined →
          I01.ordinaryGivenFields x F (event b) = chance (S16.localFields r.ball F)) ∧
      ∀ ω ∈ event b, I01.ordinaryFields x ω ∈ r.determined ∧
        (f ω).Valid x ξ D d δ c₁ i ω.1 ∧
        Subtype.val ⁻¹' (f ω).rectangle.carrier ⊆ r.V b ∧
        (f ω).source ∈ r.safe b 0 ∧ (f ω).target ∈ r.safe b 1 ∧
        (let q : Fin 2 → I01.prototypeChart.1 := ![(f ω).source, (f ω).target]
         let metric := x.metric ξ D ω.1
         let buffer := S17.buffer (O := I01.prototypeChart.1)
           I01.shellGeometry I01.prototypeShell
         ENNReal.ofReal a ≤ P02.internalDistance metric buffer (q 0) (q 1) ∧
         P02.internalDistance metric buffer (q 0) (q 1) ≤ ENNReal.ofReal A ∧
         P02.internalDistance metric (r.V b) (q 0) (q 1) ≤ ENNReal.ofReal r.corridor ∧
         ∀ j, ∀ z ∈ r.safe b j,
           P02.internalDistance metric (r.cap b j) z (q j) ≤ ENNReal.ofReal e)

/-- The refinement keeps all the locality, geometry, probability and
certificate clauses, with `a,A` chosen before the cap error and the offset. -/
theorem shortcut_caps_of (hdensity : I01.L9_5_density_actual)
    (hcap : I01.U9_4a_actual) :
    I01.ForGapExtractions (fun _ _ _ x ξ D =>
      ∃ (c₁ : ℝ≥0) (d δ p a A : ℝ),
        (x.comparison ξ D).c 0 < c₁ ∧ (c₁ : ℝ≥0∞) < (x.comparison ξ D).C 0 ∧
        0 < d ∧ 0 < δ ∧
        d + δ < (I01.shellGeometry.outer - I01.shellGeometry.inner) / 100 ∧
        0 < p ∧ p < 1 ∧ 0 < a ∧ a < A ∧
        ∀ e : ℝ, 0 < e → ∃ r : CapData, r.Geometry ∧
          ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ,
            S15.GoodLabels (1 / 4) N G ∧ ∀ i ∈ G,
              ENNReal.ofReal p ≤ x.law (I01.ordinaryShortcutEvent x ξ D d δ c₁ (i + m)) ∧
              r.Realizes x ξ D d δ c₁ a A e (i + m)) := by
  intro ξ D hD Ω _ _ x hu hCpos hCfin hgap
  obtain ⟨c₁, d, δ, p, hc₁, hc₁', hd, hδ, hsize, hp, hp', hlabels⟩ :=
    shortcut_labels_of hdensity ξ D hD Ω x hu hCpos hCfin hgap
  obtain ⟨a, A, ha, haA, hcaps⟩ := hcap ξ D hD Ω x d δ hd hδ hsize c₁ p hp hp'
  refine ⟨c₁, d, δ, p, a, A, hc₁, hc₁', hd, hδ, hsize, hp, hp', ha, haA, ?_⟩
  intro e he
  obtain ⟨R, K, p', bins, cap, safe, V, S, hK, hp', hgeo, hevents⟩ := hcaps e he
  let r : CapData := ⟨R, K, p', bins, cap, safe, V, S⟩
  refine ⟨r, ⟨hK, hp', hgeo⟩, ?_⟩
  intro m
  filter_upwards [hlabels m] with N hN
  obtain ⟨G, hG, hprob⟩ := hN
  exact ⟨G, hG, fun i hi => ⟨hprob i hi, hevents (i + m) (hprob i hi)⟩⟩

end CriticalFK.P567
