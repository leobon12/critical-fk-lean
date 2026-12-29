import CriticalFK.P534Freed
import CriticalFK.P1703Tail
import CriticalFK.P1640Spatial
import CriticalFK.P517Finite

/-! P1912: **stages of the map without central loop**: the finite sample with a chart. The clauses of the spatial comparison read late stages only,
if every stage is positive; every stage with a chart which belongs to a positive placement has all the curves which the comparison asks for. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1912
open I01 P534

abbrev Fin1 := Σ k : ℕ, FiniteSample k

/-- The marked map of a sample. -/
def smp (s : Fin1) : S09.FiniteSample := ⟨ST4.size s.1, s.2.1⟩

theorem unif_exists (s : Fin1) : ∃ f : S09.Source (smp s) ≃ₜ ST3.Sphere,
    ∀ p, f p = ST4.uniformization (ST1.representative s.2.1.1).1 s.2.1.2 p := by
  obtain ⟨f, hf⟩ := P266.uniformization_eq (ST1.representative s.2.1.1).1
  exact ⟨P266.normed f s.2.1.2, fun p => (hf _ p).symm⟩

/-- The uniformization as a homeomorphism. -/
def unif (s : Fin1) : S09.Source (smp s) ≃ₜ ST3.Sphere := (unif_exists s).choose

theorem unif_eq (s : Fin1) (p) : unif s p = ST4.uniformization (ST1.representative s.2.1.1).1 s.2.1.2 p := (unif_exists s).choose_spec p

/-- The placement with the chart f. -/
def put (s : Fin1) (f : ST1.Sphere ≃ₜ ST1.Sphere) : S09.Source (smp s) ≃ₜ ST3.Sphere := (unif s).trans f.symm

/-- The placement of an extraction, read without the central loop. -/
theorem put_drop {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (j : ℕ) :
    put (dropFlag (p.finite j ω)) (primaryCoordinate p ω j) = p.placement ω j := by
  ext q
  refine (Homeomorph.symm_apply_eq _).2 ?_
  rw [P539.coordinate_eq]
  exact (unif_eq (dropFlag (p.finite j ω)) q).trans (congrArg _ (Homeomorph.symm_apply_apply _ q).symm)

/-- The uniformization is a positive placement. -/
theorem put_refl_positive (s : Fin1) : S09.PositivePlacement (smp s) (put s (Homeomorph.refl _)) := by
  refine ⟨unif s, ?_, .refl _⟩
  have h := (P418.uniformization_spec (ST1.representative s.2.1.1).1 s.2.1.2).1
  have e : (unif s : _ → ST3.Sphere) = ST4.uniformization (ST1.representative s.2.1.1).1 s.2.1.2 := funext (unif_eq s)
  rw [← e] at h
  exact h

/-- Every interface has a simple tour in every placement `put s f`. -/
theorem tours_exist (s : Fin1) (f : ST1.Sphere ≃ₜ ST1.Sphere) : ∃ η : S09.SourceLoop (smp s) → ST3.ParametrizedLoop, ∀ i,
    Function.Injective (η i) ∧ range (η i) = put s f '' ST1.interfaceTrace (ST1.representative (smp s).2.1).1.val
      (ST1.representative (smp s).2.1).2 i := by
  have key : ∀ i : S09.SourceLoop (smp s), ∃ γ : ST3.ParametrizedLoop, Function.Injective γ ∧
      range γ = put s f '' ST1.interfaceTrace (ST1.representative (smp s).2.1).1.val (ST1.representative (smp s).2.1).2 i := by
    intro i
    obtain ⟨d, rfl⟩ := i.exists_rep
    let t : P1641.Stage := ((⟨s.1, (s.2, d)⟩ : PalmSample), P1641.pairOf f)
    refine ⟨P1673.tour t, P1673.tour_injective t, (P1673.tour_range t).trans ?_⟩
    have e : ∀ q, P1641.place t q = put s f q := fun q => by
      change (P1641.homeo (P1641.pairOf f)).symm (P539.unif t.1 q) = f.symm (unif s q)
      rw [P1641.homeo_pairOf, unif_eq s q]
      exact congrArg f.symm (P539.unif_eq t.1 q)
    exact image_congr fun q _ => e q
  choose η h using key
  exact ⟨η, h⟩

/-- A stage: a sample and a chart. -/
abbrev Stg := Fin1 × (ST1.Sphere ≃ₜ ST1.Sphere)

/-- The five clauses of the spatial comparison. -/
structure Compares (a : ℕ → Stg) (L : S09.SphereSample) : Prop where
  positive : ∀ j, S09.PositivePlacement (smp (a j).1) (put (a j).1 (a j).2)
  mesh : S09.placedFlagMesh (fun j => smp (a j).1) (fun j => put (a j).1 (a j).2)
  area : S09.FiniteWeakly (fun j => S09.placedArea (smp (a j).1) (put (a j).1 (a j).2)) (L.1.1.2 : Measure ST3.Sphere)
  loops : S09.FullLoopComparison (fun j => smp (a j).1) L (fun j => put (a j).1 (a j).2)
  marks : ∀ i, Tendsto (fun j => put (a j).1 (a j).2 ((a j).1.2.1.2.val i)) atTop (𝓝 (L.2 i))

/-- **Finitely many stages do not matter.** -/
theorem Compares.change {a b : ℕ → Stg} {L : S09.SphereSample} (h : Compares a L) (hb : ∀ᶠ j in atTop, b j = a j)
    (hp : ∀ j, S09.PositivePlacement (smp (b j).1) (put (b j).1 (b j).2)) : Compares b L := by
  obtain ⟨η, h4, h4'⟩ := h.loops
  obtain ⟨u, u1, u2⟩ := P1640.lift (A := Stg) (B := fun s => S09.SourceLoop (smp s.1) → ST3.ParametrizedLoop)
    (fun s c => ∀ i, Function.Injective (c i) ∧ range (c i) = put s.1 s.2 '' ST1.interfaceTrace (ST1.representative (smp s.1).2.1).1.val
      (ST1.representative (smp s.1).2.1).2 i) (s := b) (s' := a) η h4 (fun j => tours_exist _ _) hb
  refine ⟨hp, fun ε hε => ?_, ⟨fun j => ?_, h.area.2.1, fun f hf hf' => ?_⟩, ⟨u, u1, fun ε hε => ?_⟩, fun i => ?_⟩
  · let C : Stg → Prop := fun s => ∀ (t : ST1.Flag (smp s.1).1) (p q : ST1.triangleSet),
      dist (put s.1 s.2 (ST1.flagInclusion (ST1.representative (smp s.1).2.1).1.val t p))
        (put s.1 s.2 (ST1.flagInclusion (ST1.representative (smp s.1).2.1).1.val t q)) < ε
    have h1 : ∀ᶠ j in atTop, C (a j) := h.mesh ε hε
    have h2 : ∀ᶠ j in atTop, C (b j) := by
      filter_upwards [h1, hb] with j h1 e
      rw [e]; exact h1
    exact h2
  · have := P192.placedArea_prob (smp (b j).1) (put (b j).1 (b j).2)
    infer_instance
  · refine (h.area.2.2 f hf hf').congr' ?_
    filter_upwards [hb] with j h2
    rw [h2]
  · let C : (Σ s : Stg, S09.SourceLoop (smp s.1) → ST3.ParametrizedLoop) → Prop := fun s =>
      ∃ (A : Set (S09.SourceLoop (smp s.1.1))) (B : Set (ST3.Occurrence L.1.2)) (e : A ≃ B),
        (∀ i : A,
          ST3.dLoop (ST3.loopOf (s.2 i.val)) (ST3.occurrenceLoop (e i).val) < ε ∧
          |(S03.bluePerimeter (ST1.representative (smp s.1.1).2.1) i.val : ℝ) /
            S03.B (smp s.1.1).1 - S09.intrinsicLength L.1.1 (ST3.occurrenceLoop (e i).val)| < ε ∧
          |(S03.redPerimeter (ST1.representative (smp s.1.1).2.1) i.val : ℝ) /
            S03.B (smp s.1.1).1 - S09.intrinsicLength L.1.1 (ST3.occurrenceLoop (e i).val)| < ε) ∧
        (∀ i, i ∉ A → (ST3.loopOf (s.2 i)).diameter ≤ ε) ∧
        (∀ j, j ∉ B → (ST3.occurrenceLoop j).diameter ≤ ε)
    have h1 : ∀ᶠ j in atTop, C ⟨a j, η j⟩ := h4' ε hε
    have h2 : ∀ᶠ j in atTop, C ⟨b j, u j⟩ := by
      filter_upwards [h1, u2] with j h1 e
      rw [e]; exact h1
    exact h2
  · refine (h.marks i).congr' ?_
    filter_upwards [hb] with j h2
    rw [h2]

/-- The stages of an extraction with a central loop. -/
def stagesOf {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : Stg :=
  (dropFlag (y.primary.finite j ω), primaryCoordinate y.primary ω j)

theorem compares_of {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} (h : y.SpatialComparison ω) :
    Compares (stagesOf y ω) (y.sphere ω).1 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have e : (fun j => put (stagesOf y ω j).1 (stagesOf y ω j).2) = y.primary.placement ω := funext fun j => put_drop y.primary ω j
  have e' : ∀ j, put (stagesOf y ω j).1 (stagesOf y ω j).2 = y.primary.placement ω j := fun j => put_drop y.primary ω j
  refine ⟨fun j => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · rw [e']; exact h1 j
  · rw [e]; exact h2
  · simp only [e']; exact h3
  · rw [e]; exact h4
  · simp only [e']; exact h5 i

/-- The chart of a placement `put s f` is f. -/
theorem coordinate_put {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (ω : Ω) (j : ℕ) (f : ST1.Sphere ≃ₜ ST1.Sphere)
    (h : x.placement ω j = put ⟨x.index j, x.finite j ω⟩ f) : x.coordinate ω j = f := by
  ext w
  rw [P517.coordinate_spec, h]
  refine (unif_eq ⟨x.index j, x.finite j ω⟩ _).symm.trans ?_
  change unif _ ((unif _).symm (f.symm.symm w)) = f w
  rw [Homeomorph.apply_symm_apply]; rfl

/-! ### The size as an index -/

theorem sample_nonempty (k : ℕ) : Nonempty (FiniteSample k) := by
  have := P517.seeds_probability
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  exact nonempty_of_isProbabilityMeasure (finiteLaw k)

theorem finiteLaw_prob (k : ℕ) : IsProbabilityMeasure (finiteLaw k) := by
  have := P517.seeds_probability
  unfold finiteLaw; infer_instance

/-- A sample of any size, read as one of size k. -/
def toSize (k : ℕ) (s : Fin1) : FiniteSample k := if h : s.1 = k then h ▸ s.2 else Classical.choice (sample_nonempty k)

theorem toSize_mk (k : ℕ) (z : FiniteSample k) : toSize k ⟨k, z⟩ = z := by simp [toSize]

theorem toSize_eq {k : ℕ} {s : Fin1} (h : s.1 = k) : (⟨k, toSize k s⟩ : Fin1) = s := by
  obtain ⟨i, z⟩ := s
  dsimp only at h
  subst h
  rw [toSize_mk]

theorem toSize_measurable (k : ℕ) : Measurable (toSize k) := by
  refine P191.measurable_sigma_out _ fun i => ?_
  by_cases h : i = k
  · subst h
    have e : (fun z : FiniteSample i => toSize i ⟨i, z⟩) = id := funext fun z => toSize_mk i z
    exact e ▸ measurable_id
  · have e : (fun z : FiniteSample i => toSize k ⟨i, z⟩) = fun _ => Classical.choice (sample_nonempty k) := funext fun z => by simp [toSize, h]
    exact e ▸ measurable_const

/-- The law of the maps of size k, on samples of all sizes. -/
def sizeLaw (k : ℕ) : Measure Fin1 := (finiteLaw k).map (Sigma.mk k)

theorem mk_measurable (k : ℕ) : Measurable (Sigma.mk (β := FiniteSample) k) := P191.measurable_sigma_in (E := fun k => FiniteSample k) k

theorem sizeLaw_prob (k : ℕ) : IsProbabilityMeasure (sizeLaw k) :=
  have := finiteLaw_prob k
  (Measure.isProbabilityMeasure_map_iff (mk_measurable k).aemeasurable).2 inferInstance

theorem sizeLaw_toSize (k : ℕ) : (sizeLaw k).map (toSize k) = finiteLaw k := by
  unfold sizeLaw
  rw [Measure.map_map (toSize_measurable k) (mk_measurable k)]
  exact (congrArg (fun F => (finiteLaw k).map F) (funext fun z => toSize_mk k z)).trans Measure.map_id

theorem size_measurable (k : ℕ) : MeasurableSet {s : Fin1 | s.1 = k} :=
  P191.measurable_sigma_out (fun s : Fin1 => s.1) (fun _ => measurable_const) (measurableSet_singleton k)

theorem sizeLaw_size (k : ℕ) : ∀ᵐ s ∂sizeLaw k, s.1 = k :=
  (ae_map_iff (mk_measurable k).aemeasurable (size_measurable k)).2 (ae_of_all _ fun _ => rfl)

end CriticalFK.P1912
