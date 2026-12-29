import CriticalFK.P266Sphere
import CriticalFK.P266Uniform
import CriticalFK.P266Interfaces
import CriticalFK.ST4Finite

/-! P266: the geometric half of the finite setup. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P266
open ST1

variable {n : ℕ+}

instance flag_t2 (σ : Rotation n) : T2Space (FlagSphere σ) := P70.flagSphere_t2 σ

theorem exists_normed (M : PlanarMap n) : ∃ f : (pairing M.val).Space ≃ₜ IGBlueprint.Sph,
    ∀ x : MarkTriple M.val, IsNormalized M.val x (normed f x) ∧
      ∀ φ, IsNormalized M.val x φ → φ = normed f x := by
  obtain ⟨S⟩ := flagSphere_sphere M
  let S' : (pairing M.val).Space ≃ₜ IGBlueprint.Sph := (flagIso M.val).symm.trans S
  obtain ⟨f, hf⟩ := exists_atlas_uniformization S'
  exact ⟨f, fun x => ⟨normed_spec S' hf x, fun φ hφ => normalized_unique S' x hφ (normed_spec S' hf x)⟩⟩

theorem uniformizationExists : ST4.UniformizationExists := by
  intro n M x
  obtain ⟨f, hf⟩ := exists_normed M
  refine ⟨⟨normed f x, (normed f x).continuous⟩, (hf x).1, fun g hg => ?_⟩
  exact ContinuousMap.ext fun p => congrFun ((hf x).2 g hg) p

theorem uniformization_eq (M : PlanarMap n) : ∃ f : (pairing M.val).Space ≃ₜ IGBlueprint.Sph,
    ∀ x p, ST4.uniformization M x p = normed f x p := by
  obtain ⟨f, hf⟩ := exists_normed M
  exact ⟨f, fun x p => congrFun ((hf x).2 _ (ST4.uniformization_spec_of uniformizationExists M x)) p⟩

theorem uniformization_injective (M : PlanarMap n) (x : MarkTriple M.val) :
    Function.Injective (ST4.uniformization M x) := by
  obtain ⟨f, hf⟩ := uniformization_eq M
  intro p q h
  rw [hf, hf] at h
  exact (normed f x).injective h

theorem uniformization_jointly_continuous (M : PlanarMap n) :
    Continuous fun p : MarkTriple M.val × FlagSphere M.val => ST4.uniformization M p.1 p.2 := by
  obtain ⟨f, hf⟩ := uniformization_eq M
  simp only [hf]
  exact normed_continuous f

theorem uniformizationMeasurable : ST4.UniformizationMeasurable := fun _ M =>
  (uniformization_jointly_continuous M).measurable

/-- The embedded interface, with its circle parameter. -/
def ring (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) (c : Interface M.val A) :
    ST3.ParametrizedLoop :=
  (ST4.uniformization M x).comp
    ⟨fun t => (P70.interfaceCircle (M, A) c t).val,
      continuous_subtype_val.comp (P70.interfaceCircle (M, A) c).continuous⟩

theorem ring_injective (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) (c : Interface M.val A) :
    Function.Injective (ring M A x c) := fun _ _ h =>
  (P70.interfaceCircle (M, A) c).injective (Subtype.ext (uniformization_injective M x h))

theorem ring_range (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) (c : Interface M.val A) :
    range (ring M A x c) = ST4.uniformization M x '' interfaceTrace M.val A c := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, (P70.interfaceCircle (M, A) c t).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := (P70.interfaceCircle (M, A) c).surjective ⟨y, hy⟩
    exact ⟨t, congrArg (fun q => ST4.uniformization M x (Subtype.val q)) ht⟩

theorem simple_diameter {η : ST3.ParametrizedLoop} (h : Function.Injective η) :
    0 < (ST3.loopOf η).diameter := by
  rw [ST3.Loop.diameter, ST3.trace_loopOf]
  have : Nontrivial ST3.LoopCircle := by
    refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1/2 : ℝ) : AddCircle (1 : ℝ)), fun h => ?_⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by norm_num) (by norm_num)).mp h
    norm_num at this
  obtain ⟨a, b, hab⟩ := this
  exact Metric.diam_pos ⟨η a, mem_range_self a, η b, mem_range_self b, h.ne hab⟩ (isCompact_range η.continuous).isBounded

/-- The loop of an interface. -/
def ringLoop (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) (c : Interface M.val A) :
    ST3.NonconstantLoop := ⟨ST3.loopOf (ring M A x c), simple_diameter (ring_injective M A x c)⟩

theorem ringLoop_is (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) (c : Interface M.val A) :
    ST4.IsInterfaceLoop M A x c (ringLoop M A x c) :=
  ⟨ring M A x c, ring_injective M A x c, rfl, ring_range M A x c⟩

/-- Two simple loops with one trace are one loop. -/
theorem loop_of_trace {η ζ : ST3.ParametrizedLoop} (h : Function.Injective η) (h' : Function.Injective ζ)
    (hr : range η = range ζ) : ST3.loopOf η = ST3.loopOf ζ := by
  let e : ST3.LoopCircle ≃ₜ ST3.LoopCircle :=
    ((η.continuous.isClosedEmbedding h).isEmbedding.toHomeomorph).trans
      ((Homeomorph.setCongr hr).trans (ζ.continuous.isClosedEmbedding h').isEmbedding.toHomeomorph.symm)
  have he : η = ζ.comp ⟨e, e.continuous⟩ := by
    ext1 t
    change η t = ζ (e t)
    have := congrArg Subtype.val ((ζ.continuous.isClosedEmbedding h').isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr ((η.continuous.isClosedEmbedding h).isEmbedding.toHomeomorph t)))
    exact this.symm
  apply Quot.sound
  have hd : dist η (ζ.comp ⟨e, e.continuous⟩) = 0 := by rw [← he, dist_self]
  exact le_antisymm ((P12.frechet_le η ζ e).trans hd.le) (P12.frechet_nonneg η ζ)

theorem interfaceLoopsExist : ST4.InterfaceLoopsExist := fun _ M A x =>
  ⟨ringLoop M A x, ringLoop_is M A x⟩

theorem interfaceLoopsUnique : ST4.InterfaceLoopsUnique := by
  rintro n M A x c l k ⟨η, h1, h2, h3⟩ ⟨ζ, h1', h2', h3'⟩
  apply Subtype.ext
  rw [← h2, ← h2']
  exact loop_of_trace h1 h1' (h3.trans h3'.symm)

theorem finiteGeometryFacts : ST4.FiniteGeometryFacts :=
  ⟨uniformizationExists, uniformizationMeasurable, interfaceLoopsExist, interfaceLoopsUnique,
    fun _ M => primal_connected M, fun _ M A => ⟨traces_boundary (M, A), P70.interfaceCount_ell (M, A)⟩⟩

theorem finiteLoops_eq (M : PlanarMap n) (A : Finset (Edge n)) (x : MarkTriple M.val) :
    ST4.finiteLoops M A x = (Finset.univ : Finset (Interface M.val A)).val.map (ringLoop M A x) := by
  obtain ⟨f, hf, he⟩ := ST4.finiteLoops_representation_of interfaceLoopsExist M A x
  rw [he, funext fun c => interfaceLoopsUnique n M A x c _ _ (hf c) (ringLoop_is M A x c)]

#print axioms finiteGeometryFacts
end CriticalFK.P266
