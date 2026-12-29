import CriticalFK.P703Surface
import CriticalFK.P703Transfer
import CriticalFK.P703Profiles
import CriticalFK.P1600Env

/-! P703: Proposition 8.5 for every surface from four facts: recoupling, density budgets, rotation
symmetry of the germs and the orientation of homeomorphisms in the class of the identity. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P703
open CriticalFK.S15 CriticalFK.I01

/-- Complex conjugation on the sphere. -/
def conjSphere : ST1.Sphere ≃ₜ ST1.Sphere := Complex.conjLIE.toHomeomorph.onePointCongr

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- If one length unit is one, the extremal lengths themselves converge. -/
theorem raw_limits_of {x : RawSurfaceData Ω} {T : CostUnits} (h : HasSurfaceLimits x T) {a : ℕ}
    (ha : ∀ j, T.length a j = 1) : HasRawELLimits x (fun _ => 1) := by
  have e : ∀ j ω q k, (surfaceValues .sphere x T j ω a q k).2 =
      (rawVariationalArray x ω).value j q k / ENNReal.ofReal 1 := by
    intro j ω q k
    have hm : surfaceMap .sphere x ω j = ⟨(primaryCoordinate x.primary ω j).symm,
        (primaryCoordinate x.primary ω j).symm.continuous⟩ := by
      ext z; simp [surfaceMap, stageMap, gaugeMap]
    change extremalLength (ENNReal.ofReal (T.length a j) • roundArea)
      {γ | (tests q k).Accepts (S12.curveRead ((surfaceMap .sphere x ω j).comp γ))} = _
    rw [ha, hm, ENNReal.ofReal_one, one_smul, div_one]
    rfl
  refine ⟨fun j q k => ?_, ?_⟩
  · have h1 : Measurable fun ω => (surfaceValues .sphere x T j ω a q k).2 :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply a).comp
        ((h .sphere).1 j)))).snd
    have h2 : (fun ω => (surfaceValues .sphere x T j ω a q k).2) =
        fun ω => (rawVariationalArray x ω).value j q k := funext fun ω => by
      rw [e, ENNReal.ofReal_one, div_one]
    exact h2 ▸ h1
  · filter_upwards [(h .sphere).2.2.1 (by decide)] with ω ⟨v, hv⟩ q k
    have h1 : Tendsto (fun j => (surfaceValues .sphere x T j ω a q k).2) atTop (𝓝 (v a q k).2) :=
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv a) q) k).snd_nhds
    simp only [e] at h1
    exact h1.liminf_eq.symm ▸ h1

/-- The readings of the finite chart are those of the chart with the marks at 0, 1, ∞. -/
theorem profiles_of_gap {x : RawSurfaceData Ω} {T : CostUnits} (h : HasSurfaceLimits x T)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hg : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => gap (rawStage x (φ j) ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂x.primary.law, surfaceProfiles .finite x T ω = surfaceProfiles .marks x T ω := by
  filter_upwards [(h .finite).2.2.1 (by decide), (h .finite).2.2.2, (h .marks).2.2.2, hg] with ω ⟨v, hv⟩ e1 e2 hω
  -- at this sample all values in the chart `marks` converge along a subsequence of φ, and no profile changes
  obtain ⟨t, ht, w, hw⟩ := P1600.exists_values (fun j => surfaceStage x ω (φ j))
    (fun j => surfaceMap .marks x ω (φ j)) (T.restrict φ)
  have hs : StrictMono fun j => φ (t j) := hφ.comp ht
  rw [← P1600.surfaceProfiles_restrict e1 hs, ← P1600.surfaceProfiles_restrict e2 hs]
  refine profiles_eq (T.restrict fun j => φ (t j)) (φ := id)
    (fun j => ⟨Homeomorph.refl _, fun z => by simp [surfaceMap, stageMap]⟩)
    (fun j => ⟨(primaryCoordinate x.primary ω (φ (t j))).symm.trans (gaugeMap .marks (x.sphere ω).1), fun z => by
      simp [surfaceMap, stageMap, RawSurfaceData.restrict]; rfl⟩) (hv.comp hs.tendsto_atTop) hw tendsto_id fun ε hε => ?_
  refine (ht.tendsto_atTop.eventually (p := fun j => ∀ z, dist (surfaceMap .finite x ω (φ j) z)
    (surfaceMap .marks x ω (φ j) z) ≤ ε) ?_)
  filter_upwards [(ENNReal.tendsto_atTop_zero.1 hω (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)).elim
    fun N hN => eventually_atTop.2 ⟨N, hN⟩] with j hj z
  have h1 := (ENNReal.ofReal_le_ofReal_iff hε.le).1
    ((off_le_gap (rawStage x (φ j) ω) z).trans hj)
  have e1 : surfaceMap .finite x ω (φ j) z = z := by simp [surfaceMap, stageMap]
  have e2 : surfaceMap .marks x ω (φ j) z = S16.prescribedNormalization (x.sphere ω).1.2
      ((primaryCoordinate x.primary ω (φ j)).symm z) := by simp [surfaceMap, stageMap, gaugeMap]
  rw [e1, e2, dist_comm]
  exact h1
end

/-- A homeomorphism in the homotopy class of the identity is isotopic to the identity. -/
theorem isotopic_of_homotopic
    (h1 : ∀ F : ST1.Sphere ≃ₜ ST1.Sphere,
      S16.PositiveOrientation F ∨ S16.PositiveOrientation (F.trans conjSphere))
    (h2 : ¬ ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨conjSphere, conjSphere.continuous⟩)
    (F : ST1.Sphere ≃ₜ ST1.Sphere)
    (hF : ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere) ⟨F, F.continuous⟩) :
    S16.PositiveOrientation F := by
  refine (h1 F).resolve_right fun h => h2 ?_
  obtain ⟨H, h0, h1, -⟩ := h
  have a : ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨F.trans conjSphere, (F.trans conjSphere).continuous⟩ := ⟨⟨H, h0, h1⟩⟩
  have b : ContinuousMap.Homotopic
      ((⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp (ContinuousMap.id _))
      ((⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp ⟨F, F.continuous⟩) :=
    (ContinuousMap.Homotopic.refl _).comp hF
  exact a.trans b.symm

/-- **Proposition 8.5** for surfaces of kind κ, from its inputs. -/
theorem surface_of_inputs (κ : SurfaceKind)
    (hrec : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∃ (κ' : SurfaceKind) (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
        StrictMono r ∧ IsSurface κ' y ∧ SameRawStages x y r ∧ HasRawELLimits y (fun _ => 1))
    (hd : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      HasRawELLimits x (fun _ => 1) →
        ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω))
    (hr : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      HasRawELLimits x (fun _ => 1) → ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
          S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z)
            (S16.quarterAxis i))
    (ho : ∀ F : ST1.Sphere ≃ₜ ST1.Sphere, ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨F, F.continuous⟩ → S16.PositiveOrientation F)
    (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (hx : IsSurface κ x) (hT : HasSurfaceLimits x T) :
    (∀ᵐ ω ∂x.primary.law, surfaceProfiles .finite x T ω = surfaceProfiles .marks x T ω) ∧
    ((∃ a, ∀ j, T.length a j = 1) → ∀ᵐ ω ∂x.primary.law,
      TendstoUniformly (fun j z => primaryCoordinate x.primary ω j z)
        (S16.prescribedNormalization (x.sphere ω).1.2) atTop ∧
      TendstoUniformly (fun j z => (primaryCoordinate x.primary ω j).symm z)
        (S16.prescribedNormalization (x.sphere ω).1.2).symm atTop) := by
  constructor
  · obtain ⟨κ', Ω', m, y, r, hrm, hy, hs, hl⟩ := hrec Ω x hx
    have := (surface_basic hx).1
    have := (surface_basic hy).1
    obtain ⟨φ, hφ, h⟩ := transfer hrm hs
      ((charts_converge hy hl (hd κ' Ω' y hy hl) (hr κ' Ω' y hy hl) ho).mono fun ω h => h.2)
    exact profiles_of_gap hT hφ h
  · rintro ⟨a, ha⟩
    have hl := raw_limits_of hT ha
    exact charts_converge hx hl (hd κ Ω x hx hl) (hr κ Ω x hx hl) ho

end CriticalFK.P703
