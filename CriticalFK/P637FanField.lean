import CriticalFK.P637MobiusSob
import CriticalFK.P266Remark
import CriticalFK.P635Loops
import CriticalFK.P189Length

/-! P637: regularity of every field in the actual fan sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P637
open ST2 S01

theorem tame_recoordinate {x : State} (hx : S50.Tame x)
    {N : Sphere ≃ₜ Sphere} (hN : IsMobius N) (ν : SphereProbability) :
    S50.Tame (recoordinate 2 x.1 N, ν) := by
  intro M hM
  change NegSobolev (1 / 8) (localField 2 (recoordinate 2 (recoordinate 2 x.1 N) M))
  rw [P46.recoordinate_comp x.1 N M hN hM]
  exact hx (M.trans N) (P46.isMobius_trans N M hN hM)

theorem ae_triple_tame :
    ∀ᵐ x ∂tripleSampleLaw, S50.Tame (criticalCylinderState x.1) := by
  have hnorm : S01.E2_5 := P47.E2_5_of (P47.L2_5_of P35.critical_measure)
  obtain ⟨N, hN, hmN, hzN⟩ := exists_measurable_superset_of_null
    (ae_iff.1 criticalCylinder_tame)
  apply P189.ae_bind (P49.tripleSampleKernel_measurable_of hnorm).aemeasurable
    (N := Prod.fst ⁻¹' N) (measurable_fst hmN)
    (fun x hx => by by_contra hn; exact hx (hN hn))
  filter_upwards [compl_mem_ae_iff.2 hzN] with ω hω
  rw [Measure.map_apply measurable_prodMk_left (measurable_fst hmN)]
  have he : (fun p : Fin 3 → Sphere => (ω, p)) ⁻¹' (Prod.fst ⁻¹' N) = ∅ := by
    ext p
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact hω
  rw [he, measure_empty]

theorem ae_critical_tame : ∀ᵐ x ∂(Pcrit : Measure State), S50.Tame x := by
  have h26 := P266.limit_law.1.2
  have : IsProbabilityMeasure tripleSampleLaw := h26.1
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace State := P189.state_standard
  let : MetricSpace Sphere := Lib.CurveBorel.sphMetric
  let : SecondCountableTopology Sphere := Lib.CurveBorel.sph_secondCountable
  let : PolishSpace MoT.HalfPath := LQGMetric.polishSpace_continuousMap _ _
  rw [← h26.2.2.2.1]
  apply S15O3.ae_map_law h26.2.1
  filter_upwards [ae_triple_tame] with x hx
  exact tame_recoordinate hx (P46.normalizingMap_mobius x.2) _

theorem ae_record_tame {J : Measure S08.CutRecord} (hJ : S50.IsCut J) :
    ∀ᵐ r ∂J, S50.Tame (S50.Rec.state r) := by
  apply ae_of_ae_map hJ.2.2.2.1 (p := fun x : S08.DecoratedPalmPoint => S50.Tame x.1)
  rw [hJ.1]
  obtain ⟨N, hN, hmN, hzN⟩ := exists_measurable_superset_of_null
    (ae_iff.1 ae_critical_tame)
  apply P189.ae_bind P170.decorated_measurable.aemeasurable
    (N := Prod.fst ⁻¹' N) (measurable_fst hmN)
    (fun x hx => by by_contra hn; exact hx (hN hn))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 hzN)] with x hx
  rw [Measure.map_apply (by fun_prop) (measurable_fst hmN)]
  have he : (fun y : ST3.Loop × Bool =>
      ((x.1, x.2, y.1, y.2) : S08.DecoratedPalmPoint)) ⁻¹' (Prod.fst ⁻¹' N) = ∅ := by
    ext y
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact hx
  rw [he, measure_empty]

theorem surfaceIn_sobolev {x : State} (hx : S50.Tame x)
    {f : SphereMap} {u : HField} (hu : S50.SurfaceIn x f u) : NegSobolev (1 / 8) u := by
  obtain ⟨N, φ, hN, hd, hi, _, rfl⟩ := hu
  exact S15O3.chg_neg 2 ⟨hd, hi, fun _ _ => mem_univ _⟩
    (by norm_num) (by norm_num) (hx N hN)

theorem ae_fan_tame {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hJ : S50.IsCut J) (hP : S50.IsFan J P) :
    ∀ᵐ y ∂P, S50.Tame y.sphere.1 := by
  filter_upwards [P635.ae_fan_record hP (ae_record_tame hJ), hP.valid] with y hy hv
  simpa only [hv.1] using hy

theorem ae_slit_sobolev {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hJ : S50.IsCut J) (hP : S50.IsFan J P) :
    ∀ᵐ y ∂P, NegSobolev (1 / 8) y.slit := by
  filter_upwards [ae_fan_tame hJ hP, hP.valid] with y hy hv
  obtain ⟨ξ, η, hv⟩ := hv.2
  obtain ⟨U, f, _, hf, _⟩ := hv.2.2.1
  exact surfaceIn_sobolev hy hf

theorem view_sobolev {x : State} (hx : S50.Tame x)
    {l r k : Curve} {p : S41.Cut} (hp : S50.View x l r k p) :
    NegSobolev (1 / 8) p.1 := by
  obtain ⟨U, f, _, hf, _⟩ := hp
  exact surfaceIn_sobolev hx hf

theorem ae_fan_fields {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hJ : S50.IsCut J) (hP : S50.IsFan J P) :
    ∀ᵐ y ∂P, NegSobolev (1 / 8) y.one.1 ∧ NegSobolev (1 / 8) y.two.1 ∧
      NegSobolev (1 / 8) y.left.1 ∧ NegSobolev (1 / 8) y.right.1 ∧
      NegSobolev (1 / 8) y.mid.1 := by
  filter_upwards [ae_fan_tame hJ hP, hP.valid] with y hy hv
  obtain ⟨ξ, η, h1, h2, _, _, _, hV, hW, hM⟩ := hv.2
  exact ⟨view_sobolev hy h1, view_sobolev hy h2,
    view_sobolev hy hV, view_sobolev hy hW, view_sobolev hy hM⟩

end CriticalFK.P637
