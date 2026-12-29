import CriticalFK.P1979Read
import CriticalFK.P1758Count
import CriticalFK.P192Limit

/-! P1979: **the scene of area one**: law of the scene with the density, all clauses of `IsSeen` and `IsFrame`, and the reading by the pair of area one (`reading_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S48 P1637 P1854

/-! ### The signed field does not see the height -/

/-- The marked sphere with its height as an input (without tree and places). -/
def inputOf (e : K13.Sphered) : K13.Input := (fun _ => .inl (),(e,fun _ _ => false))

theorem fieldOf_eq (e : K13.Sphered) : fieldOf e = (K13.signedKernel (inputOf e)).map (Prod.mk e) := by
  have : IsSFiniteKernel K13.signedKernel := by unfold K13.signedKernel; infer_instance
  have h := K13.fieldPair_eq (inputOf e)
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod] at h
  exact h

/-- The height set to zero. -/
def flat (e : K13.Sphered) : K13.Sphered := (e.1,0)
theorem flat_meas : Measurable flat := measurable_fst.prodMk measurable_const

theorem signed_flat (e : K13.Sphered) : K13.signedKernel (inputOf (flat e)) = K13.signedKernel (inputOf e) := by
  unfold K13.signedKernel
  rw [Kernel.map_apply _ measurable_fst, Kernel.map_apply _ measurable_fst, Kernel.comap_apply, Kernel.comap_apply]
  rfl

theorem fieldOf_flat (e : K13.Sphered) {f : K13.Sphered × S10.AuxiliaryField → ℝ≥0∞} (hf : Measurable f) (g : K13.Sphered → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p, g p.1 * f (flat p.1,p.2) ∂fieldOf e = g e * ∫⁻ p, f p ∂fieldOf (flat e) := by
  have m : Measurable fun p : K13.Sphered × S10.AuxiliaryField => g p.1 * f (flat p.1,p.2) :=
    (hg.comp measurable_fst).mul (hf.comp ((flat_meas.comp measurable_fst).prodMk measurable_snd))
  have k : Measurable fun J : S10.AuxiliaryField => f (flat e,J) := hf.comp measurable_prodMk_left
  rw [fieldOf_eq, fieldOf_eq, signed_flat, lintegral_map m measurable_prodMk_left, lintegral_map hf measurable_prodMk_left]
  show ∫⁻ J, g e * f (flat e,J) ∂K13.signedKernel (inputOf e) = _
  exact lintegral_const_mul _ k

variable {Λ : Measure Scene}

/-- **The clause `field`** for a density and a new height which are functions of the marked sphere. -/
theorem field_unit (hf : Λ.map (fun S => (S.face,S.field)) = (Λ.map Scene.face).bind fieldOf) {g : K13.Sphered → ℝ≥0∞} (hg : Measurable g)
    (h1 : ∀ᵐ S ∂Λ, weight S = g S.face) (h2 : ∀ᵐ S ∂Λ, (unit S).face = flat S.face) :
    ((S09.normalizedFinite (Λ.withDensity weight)).map unit).map (fun S => (S.face,S.field)) =
      (((S09.normalizedFinite (Λ.withDensity weight)).map unit).map Scene.face).bind fieldOf := by
  have mF : Measurable Scene.face := P1945.face_meas
  have mP : Measurable fun S : Scene => (S.face,S.field) := mF.prodMk P1945.field_meas
  have mk := P1854.fieldOf_meas
  have mw := weight_meas
  refine Measure.ext_of_lintegral _ fun f hm => ?_
  rw [Measure.lintegral_bind mk.aemeasurable hm.aemeasurable]
  have k0 : Measurable fun e => ∫⁻ p, f p ∂fieldOf e := (Measure.measurable_lintegral hm).comp mk
  have a1 : ∀ N : Measure Scene, ∫⁻ p, f p ∂((N.map unit).map fun S => (S.face,S.field)) = ∫⁻ S, f ((unit S).face,(unit S).field) ∂N := fun N => by
    rw [Measure.map_map mP unit_meas]; exact lintegral_map hm (mP.comp unit_meas)
  have a2 : ∀ N : Measure Scene, ∫⁻ e, ∫⁻ p, f p ∂fieldOf e ∂((N.map unit).map Scene.face) = ∫⁻ S, ∫⁻ p, f p ∂fieldOf (unit S).face ∂N := fun N => by
    rw [Measure.map_map mF unit_meas]; exact lintegral_map k0 (mF.comp unit_meas)
  rw [a1, a2]
  unfold S09.normalizedFinite
  rw [lintegral_smul_measure, lintegral_smul_measure]
  refine congrArg _ ?_
  refine (lintegral_withDensity_eq_lintegral_mul Λ mw ((hm.comp mP).comp unit_meas)).trans (Eq.trans ?_
    (lintegral_withDensity_eq_lintegral_mul Λ mw ((k0.comp mF).comp unit_meas)).symm)
  have m1 : Measurable fun p : K13.Sphered × S10.AuxiliaryField => g p.1 * f (flat p.1,p.2) :=
    (hg.comp measurable_fst).mul (hm.comp ((flat_meas.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun e : K13.Sphered => g e * ∫⁻ p, f p ∂fieldOf (flat e) := hg.mul (k0.comp flat_meas)
  calc _ = ∫⁻ S, (fun p : K13.Sphered × S10.AuxiliaryField => g p.1 * f (flat p.1,p.2)) (S.face,S.field) ∂Λ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, h2] with S a b
        show weight S * f ((unit S).face,S.field) = g S.face * f (flat S.face,S.field)
        rw [a, b]
    _ = ∫⁻ e, ∫⁻ p, g p.1 * f (flat p.1,p.2) ∂fieldOf e ∂Λ.map Scene.face := by
        rw [← lintegral_map m1 mP, hf, Measure.lintegral_bind mk.aemeasurable m1.aemeasurable]
    _ = ∫⁻ e, g e * ∫⁻ p, f p ∂fieldOf (flat e) ∂Λ.map Scene.face := lintegral_congr fun e => fieldOf_flat e hm g hg
    _ = ∫⁻ S, g S.face * ∫⁻ p, f p ∂fieldOf (flat S.face) ∂Λ := lintegral_map m2 mF
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, h2] with S a b
        show _ = weight S * ∫⁻ p, f p ∂fieldOf (unit S).face
        rw [a, b]

/-! ### The clause `turned` -/

theorem density_prod {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] [SFinite Λ] :
    (S09.normalizedFinite (Λ.withDensity weight)).prod ν = S09.normalizedFinite ((Λ.prod ν).withDensity fun p => weight p.1) := by
  have e : (Λ.withDensity weight).prod ν = (Λ.prod ν).withDensity fun p => weight p.1 := prod_withDensity_left weight_meas
  have mass : ((Λ.withDensity weight).prod ν) univ = (Λ.withDensity weight) univ := by rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
  unfold S09.normalizedFinite
  rw [← e, mass, Measure.prod_smul_left]

theorem turned_unit [IsProbabilityMeasure Λ] [IsProbabilityMeasure (S09.normalizedFinite (Λ.withDensity weight))]
    (h : (Λ.prod unif).map (fun p => (p.1.turn p.2,p.2)) = Λ.prod unif) :
    (((S09.normalizedFinite (Λ.withDensity weight)).map unit).prod unif).map (fun p => (p.1.turn p.2,p.2)) =
      ((S09.normalizedFinite (Λ.withDensity weight)).map unit).prod unif := by
  have mT := turn_meas
  have mw : Measurable fun p : Scene × ℝ => weight p.1 := weight_meas.comp measurable_fst
  have mU : Measurable (Prod.map unit id : Scene × ℝ → Scene × ℝ) := unit_meas.prodMap measurable_id
  have e1 : ((S09.normalizedFinite (Λ.withDensity weight)).prod unif).map (fun p : Scene × ℝ => (p.1.turn p.2,p.2)) =
      (S09.normalizedFinite (Λ.withDensity weight)).prod unif := by
    rw [density_prod unif, P1908.normalized_map _ mT]
    refine congrArg _ ?_
    exact (P1908.density_map (Λ.prod unif) mT mw).trans (congrArg (fun m => Measure.withDensity m _) h)
  have e2 : ((S09.normalizedFinite (Λ.withDensity weight)).map unit).prod unif = ((S09.normalizedFinite (Λ.withDensity weight)).prod unif).map (Prod.map unit id) := by
    rw [← Measure.map_prod_map _ _ unit_meas measurable_id, Measure.map_id]
  rw [e2, Measure.map_map mT mU]
  conv_rhs => rw [← e1, Measure.map_map mU mT]
  rfl

/-! ### A Borel version of the length -/

theorem length_ae (hL : S09.IntrinsicLengthCorrect) (hc : Λ.map Scene.face ≪ pairContinuumClass) :
    ∃ ℓ : ST2.State × ST3.Loop → ℝ, Measurable ℓ ∧ ∀ᵐ S ∂Λ, ∀ i : ST3.Occurrence S.face.1.1.1.2,
      ℓ (S.face.1.1.1.1,ST3.occurrenceLoop i) = S09.intrinsicLength S.face.1.1.1.1 (ST3.occurrenceLoop i) := by
  obtain ⟨ℓ, hℓ, -⟩ := P1758.exists_length hL
  refine ⟨ℓ, hℓ.borel, ?_⟩
  have h1 := hℓ.eq
  rw [← P1758.sampling_fst] at h1
  have h2 := P192.marked_of_sample (P := fun y => ∀ i : ST3.Occurrence y.1.2, ℓ (y.1.1,ST3.occurrenceLoop i) = S09.intrinsicLength y.1.1 (ST3.occurrenceLoop i))
    (ae_of_ae_map measurable_fst.aemeasurable h1)
  have h3 := ae_of_ae_map measurable_fst.aemeasurable (P1945.class_sphere.ae_le h2)
  exact ae_of_ae_map P1945.face_meas.aemeasurable (hc.ae_le h3)

end CriticalFK.P1979
