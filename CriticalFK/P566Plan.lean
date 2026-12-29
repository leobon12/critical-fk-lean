import CriticalFK.P566Core

/-! P566: independent finite-geometry, local-reading, local-kernel and selection
obligations, with a proved probability and quantifier-order assembly. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P566
open I01

/-- Finite safe-cap geometry, independent of the shortcut profiles and the label.
Use P02.internalDistance_locally_eq, P521.uniform_topology/uniform_small and the
compact family of permitted rectangles (P530.uniform_upper/uniform_lower in P530Select). First
choose deterministic Euclidean cap scales on a high-probability metric event;
cover centers, widths and opposite faces finitely, then bound the finitely many
connected corridors. The positive clearance is essential. No endpoint selection
or conditional law occurs here. -/
def Gap1 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
  ∀ d δ : ℝ, 0 < d → 0 < δ →
    d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
  ∀ η e : ℝ, 0 < η → 0 < e →
  ∃ r : CapLibrary, r.Geometry ∧ ∃ H : Set Ω,
    MeasurableSet H ∧ ENNReal.ofReal (1 - η) < x.val.law H ∧
    ∀ ω ∈ H, ∀ v, admissible d δ v → ∃ b, r.Fits (x.val.metric ξ D ω) e b v

/-- A local analytic graph for all witnesses, not for the old global selector.
Use the countable protected tests of P373 and P546's profile-reading interface;
P373.internal_eq_chains reads internal metrics from a countable dense set on the
common local-length-metric event. Auxiliary Baire codes permit analytic, rather
than incorrectly Borel, witness relations. All witnesses share one conull set.
Only the fields on the containing ball and profiles supported in the buffer
are read. No probability estimate or kernel assertion. -/
def Gap2 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
  ∀ d δ : ℝ, 0 < d → 0 < δ →
    d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
  ∀ (c₁ : ℝ≥0) (a A e : ℝ) (r : CapLibrary), r.Geometry →
  ∀ R : ℝ, Subtype.val '' closure buffer ⊆ points (ball R) → ∀ i : ℤ,
  ∃ Q : Set (LocalInput R × ((Fin r.bins × OrdinaryShortcutDatum) × (ℕ → ℕ))),
    MeasurableSet Q ∧ ∀ᵐ ω ∂ordinaryFieldLaw x.val, ∀ b v,
      candidate x.val ξ D d δ c₁ a A e r i ω b v ↔
        ∃ t, (localRead x.val ξ.val i R ω, ((b, v), t)) ∈ Q

/-- Buffer profiles have a local conditional law on the whole-wall event.
Use L8_8_ordinary_actual and disintegration uniqueness to replace its canonical
kernel by ordinaryGivenFields. Pass from protected balls to the fixed annular
buffer using the bounded Jordan side, a countable choice of enclosing rational
balls and a locally measurable wall. The radius is chosen at label zero; its
wall event is independent of the label. Prove null measurability, not Borelness,
of the wall event. P545Walls/P545Kernel contain the corresponding techniques;
OrdinaryFieldExtension_repaired supplies normalization. -/
def Gap3 : Prop :=
  OrdinaryGivenFields → L8_8_ordinary_actual → OrdinaryFieldExtension_repaired →
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
  ∀ ξ η : ℝ, 0 < η →
  ∃ R : ℝ, Subtype.val '' closure buffer ⊆ points (ball R) ∧
    NullMeasurableSet (determined R) ((ordinaryFieldLaw x.val).map (ordinaryFields x.val)) ∧
    ENNReal.ofReal (1 - η) < (ordinaryFieldLaw x.val).map (ordinaryFields x.val) (determined R) ∧
    ∀ i : ℤ, ∃ J : Kernel (S15.LocalPair (ball R)) (LocalInput R),
      IsMarkovKernel J ∧ ∀ᵐ F ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val),
        F ∈ determined R →
          (ordinaryGivenFields x.val F).map (localRead x.val ξ i R) = J (S16.localFields (ball R) F)

/-- Pure measure theory, independent of the geometry and the ordinary experiment.
Apply IGBlueprint.Lib.N79_1Select.exists_select to Q under μ.map read, selecting
the bin, endpoint datum AND auxiliary code. The graph-membership test is Borel.
Intersect with a Borel conull correctness set and a measurable core of the wall
event to get pointwise correctness. Transfer these null deletions to K using
Measure.ae_ae_of_ae_compProd; on determined fields they do not change J(local F)
of the selected-bin test. This also proves the mass inequality. -/
def Gap4 : Prop :=
  ∀ (X F L Z Y W : Type) [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace F] [StandardBorelSpace F] [MeasurableSpace L]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (fields : X → F) (loc : F → L) (read : X → Z),
    Measurable fields → Measurable loc → Measurable read →
  ∀ (K : Kernel F X), IsMarkovKernel K →
    μ.map (fun ω => (fields ω, ω)) = (μ.map fields).compProd K →
  ∀ (D : Set F), NullMeasurableSet D (μ.map fields) →
  ∀ (J : Kernel L Z), IsMarkovKernel J →
    (∀ᵐ F ∂μ.map fields, F ∈ D → (K F).map read = J (loc F)) →
  ∀ n : ℕ, 0 < n → ∀ (C : X → Fin n → Y → Prop)
    (Q : Set (Z × ((Fin n × Y) × W))), MeasurableSet Q →
    (∀ᵐ ω ∂μ, ∀ b v, C ω b v ↔ ∃ t, (read ω, ((b, v), t)) ∈ Q) →
  ∀ T : Set X, (∀ ω ∈ T, fields ω ∈ D ∧ ∃ b v, C ω b v) →
  ∃ (f : X → Y) (event : Fin n → Set X),
    Measurable f ∧ μ T ≤ μ (⋃ b, event b) ∧
    ∀ b, MeasurableSet (event b) ∧
      (∃ chance : L → ℝ≥0∞, Measurable chance ∧
        ∀ᵐ F ∂μ.map fields, F ∈ D → K F (event b) = chance (loc F)) ∧
      ∀ ω ∈ event b, fields ω ∈ D ∧ C ω b (f ω)

/-- The cutoffs precede e; the finite library and radius precede every label. -/
theorem U9_4a_actual_plan (h1 : CriticalFK.P566.Gap1) (h2 : CriticalFK.P566.Gap2)
    (h3 : CriticalFK.P566.Gap3) (h4 : CriticalFK.P566.Gap4)
    (hcut : CriticalFK.I01.OrdinaryShortcutCutoffs)
    (hgiven : CriticalFK.I01.OrdinaryGivenFields)
    (hlocal : CriticalFK.I01.L8_8_ordinary_actual)
    (hext : CriticalFK.I01.OrdinaryFieldExtension_repaired) : CriticalFK.I01.U9_4a_actual := by
  intro ξ D hD Ω _ _ x d δ hd hδ hsize c₁ p hp hp1
  obtain ⟨a, A, ha, haA, hcut⟩ := hcut ξ D hD Ω x d δ hd hδ hsize c₁ p hp hp1
  refine ⟨a, A, ha, haA, ?_⟩
  intro e he
  obtain ⟨r, hr, H, hH, hHprob, hfit⟩ := h1 ξ D hD Ω x d δ hd hδ hsize (p / 4) e (by positivity) he
  obtain ⟨R, hR, hdet, hdetprob, hJ⟩ := h3 hgiven hlocal hext Ω x ξ.val (p / 8) (by positivity)
  refine ⟨R, r.K, p / 8, r.bins, r.cap, r.safe, r.V, r.S, hr.1, by positivity, hr.2.2, ?_⟩
  intro i hi
  have hx := x.property.1
  letI : IsProbabilityMeasure x.val.law := hx.2.1
  have hext' := hext Ω x.val hx
  let μ := ordinaryFieldLaw x.val
  letI : IsProbabilityMeasure μ := hext'.2.2.1.2.1
  have hfields := P545.ordinaryFields_measurable hx
  have hread := localRead_measurable hx ξ.val i R
  obtain ⟨J, hJmarkov, hJlocal⟩ := hJ i
  obtain ⟨Q, hQ, hgraph⟩ := h2 ξ D hD Ω x d δ hd hδ hsize c₁ a A e r hr R hR i
  let B := robustPrototypeShortcut x.val ξ D d δ c₁ a A i
  have hB : MeasurableSet B := robustPrototypeShortcut_measurable ..
  have hBprob := (hcut i hi).2
  have hHB : ENNReal.ofReal (p / 4) ≤ x.val.law (H ∩ B) := by
    have h := P530.half_left x.val.law (C := H) hB.nullMeasurableSet
      (p := p / 2) (by positivity) (by linarith) hBprob
    have heq : (p / 2) / 2 = p / 4 := by ring
    simpa only [heq] using h (by simpa only [heq] using hHprob)
  let E : Set (OrdinaryFieldSample Ω) := Prod.fst ⁻¹' (H ∩ B)
  have hE : MeasurableSet E := (hH.inter hB).preimage measurable_fst
  have hEprob : ENNReal.ofReal (p / 4) ≤ μ E := by
    rw [← Measure.map_apply measurable_fst (hH.inter hB), hext'.2.1]
    exact hHB
  let C : Set (OrdinaryFieldSample Ω) := ordinaryFields x.val ⁻¹' determined R
  have hCprob : ENNReal.ofReal (1 - p / 8) < μ C := by
    rw [← Measure.map_apply₀ hfields.aemeasurable hdet]
    exact hdetprob
  have hTprob : ENNReal.ofReal (p / 8) ≤ μ (C ∩ E) := by
    have h := P530.half_left μ (C := C) hE.nullMeasurableSet
      (p := p / 4) (by positivity) (by linarith) hEprob
    have heq : (p / 4) / 2 = p / 8 := by ring
    simpa only [heq] using h (by simpa only [heq] using hCprob)
  have hgiven' := hgiven Ω x.val hx
  obtain ⟨f, event, hf, hmass, hevents⟩ :=
    h4 (OrdinaryFieldSample Ω) (PlaneField × S10.AuxiliaryField)
      (S15.LocalPair (ball R)) (LocalInput R) OrdinaryShortcutDatum (ℕ → ℕ)
      μ (ordinaryFields x.val) (S16.localFields (ball R)) (localRead x.val ξ.val i R)
      hfields (P589.localFields_measurable _) hread (ordinaryGivenFields x.val)
      hgiven'.1 hgiven'.2 (determined R) hdet J hJmarkov hJlocal r.bins hr.2.1
      (candidate x.val ξ D d δ c₁ a A e r i) Q hQ hgraph (C ∩ E)
      (fun ω hω => ⟨hω.1, robust_candidate x.val ξ D d δ c₁ a A e r i H hfit ω hω.2⟩)
  refine ⟨f, event, hf, hTprob.trans hmass, ?_⟩
  intro b
  obtain ⟨hb, hchance, hgood⟩ := hevents b
  refine ⟨hb, hchance, ?_⟩
  intro ω hω
  obtain ⟨hdetω, hv, hlo, hup, hV, hs, ht, hK, hcap⟩ := hgood ω hω
  exact ⟨hdetω, hv, hV, hs, ht, hlo, hup, hK, hcap⟩

end CriticalFK.P566

#print axioms CriticalFK.P566.U9_4a_actual_plan
