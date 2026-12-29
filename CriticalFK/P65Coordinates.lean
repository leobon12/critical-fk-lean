import CriticalFK.P65Sampling

/-! Coordinate cocycles at arbitrary subcritical charge. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P65
open ST2
open P46 (Coefficients coefficientPole coefficient_denominator isMobius_trans scalar_eq_off_pair)

theorem recoordinate_chg (γ : ℝ) (H : HMinusOne)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {U V : Window} {ψ : ℂ → ℂ} (hψ : MoT.Conf ψ V U)
    (he : ∀ z ∈ points V, f (pt z) = pt (ψ z)) :
    restrictField V (localField (QGamma γ) (recoordinate (QGamma γ) H f)) =
      MoT.chg γ V ψ (restrictField U (localField (QGamma γ) H)) := by
  exact P11.pullAdd_of_relation hψ (hψ.corr_cont γ)
    (recoordinate_spec (QGamma γ) H f hf U V ψ hψ he)

theorem recoordinate_comp (γ : ℝ) (H : HMinusOne) (f g : Sphere ≃ₜ Sphere)
    (hf : IsMobius f) (hg : IsMobius g) :
    recoordinate (QGamma γ) (recoordinate (QGamma γ) H f) g = recoordinate (QGamma γ) H (g.trans f) := by
  obtain ⟨a, b, c, d, hdet, hvalues⟩ := hf
  obtain ⟨e, j, k, l, hdet', hvalues'⟩ := hg
  let A : Coefficients := ⟨((a, b), (c, d)), hdet⟩
  let B : Coefficients := ⟨((e, j), (k, l)), hdet'⟩
  have hfg := isMobius_trans f g ⟨a, b, c, d, hdet, hvalues⟩
    ⟨e, j, k, l, hdet', hvalues'⟩
  obtain ⟨s, t, u, v, hdet'', hvalues''⟩ := hfg
  let C : Coefficients := ⟨((s, t), (u, v)), hdet''⟩
  let W : Window := P10.mobiusWindow k l ⊓ P10.mobiusWindow u v
  let F := P10.mobiusLocal a b c d
  let G := P10.mobiusLocal e j k l
  let J := P10.mobiusLocal s t u v
  have hGpt (z : ℂ) (hz : z ∈ points W) : g (pt z) = pt (G z) := by
    rw [hvalues']
    change P10.frac e j k l (pt z) = _
    rw [P10.frac_pt, if_neg hz.1]
    rfl
  have hJpt (z : ℂ) (hz : z ∈ points W) : (g.trans f) (pt z) = pt (J z) := by
    rw [hvalues'']
    change P10.frac s t u v (pt z) = _
    rw [P10.frac_pt, if_neg hz.2]
    rfl
  have hFG (z : ℂ) (hz : z ∈ points W) : c * G z + d ≠ 0 ∧ F (G z) = J z := by
    apply P10.frac_finite
    change fractional a b c d (pt (G z)) = _
    rw [← hvalues, ← hGpt z hz]
    exact hJpt z hz
  have hGc : MoT.Conf G W (P10.mobiusWindow c d) :=
    ⟨(P10.mobiusLocal_conf e j k l hdet').diff.mono inf_le_left,
      (P10.mobiusLocal_conf e j k l hdet').inj.mono inf_le_left,
      fun z hz => (hFG z hz).1⟩
  have hFc := P10.mobiusLocal_conf a b c d hdet
  have hJc : MoT.Conf J W ⊤ :=
    ⟨(P10.mobiusLocal_conf s t u v hdet'').diff.mono inf_le_right,
      (P10.mobiusLocal_conf s t u v hdet'').inj.mono inf_le_right,
      fun _ _ => trivial⟩
  have hFpt (z : ℂ) (hz : z ∈ points (P10.mobiusWindow c d)) :
      f (pt z) = pt (F z) := by
    rw [hvalues]
    change P10.frac a b c d (pt z) = _
    rw [P10.frac_pt, if_neg hz]
    rfl
  have he : restrictField W (localField (QGamma γ) (recoordinate (QGamma γ) (recoordinate (QGamma γ) H f) g)) =
      restrictField W (localField (QGamma γ) (recoordinate (QGamma γ) H (g.trans f))) := by
    rw [recoordinate_chg γ _ g ⟨e, j, k, l, hdet', hvalues'⟩ hGc hGpt,
      recoordinate_chg γ _ f ⟨a, b, c, d, hdet, hvalues⟩ hFc hFpt,
      MoT.chg_comp γ hFc hGc,
      recoordinate_chg γ _ (g.trans f) ⟨s, t, u, v, hdet'', hvalues''⟩ hJc hJpt]
    exact MoT.S03S2.chg_congr' γ (fun z hz => (hFG z hz).2) _
  apply scalar_eq_off_pair _ _ (coefficientPole B) (coefficientPole C)
  intro φ hp hq
  apply P10.scalar_pair_of_restrict_eq (QGamma γ) _ _ W he φ
  intro z hz
  exact ⟨coefficient_denominator B (fun h => hp (h ▸ hz)),
    coefficient_denominator C (fun h => hq (h ▸ hz))⟩

theorem recoordinate_id (γ : ℝ) (H : HMinusOne) :
    recoordinate (QGamma γ) H (Homeomorph.refl Sphere) = H := by
  apply P11.localField_injective (QGamma γ)
  have he := recoordinate_chg γ H (Homeomorph.refl Sphere) P46.isMobius_id
    (MoT.S03S2.conf_incl (U := (⊤ : Window)) le_rfl) (fun _ _ => rfl)
  simpa only [MoT.chg_id, Lib.N21_2.restrictField_self] using he

theorem scalarize_localField (q : ℝ) (H : HMinusOne) :
    scalarize q (localField q H) = H :=
  P11.localField_injective q (scalarize_spec q _ ⟨H, rfl⟩)

theorem hGamma_recoordinate (γ : ℝ) (H : HMinusOne)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    hGamma γ (localField (QGamma γ) (recoordinate (QGamma γ) H f), p) =
      hGamma γ (localField (QGamma γ) H, fun i => f (p i)) := by
  simp only [hGamma, scalarize_localField]
  rw [recoordinate_comp γ _ _ _ hf (P46.normalizingMap_mobius p),
    P46.normalizingMap_comp f hf hp]

theorem state_recoordinate (γ : ℝ) (H : HMinusOne)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    subcriticalState γ (localField (QGamma γ) (recoordinate (QGamma γ) H f), p) =
      subcriticalState γ (localField (QGamma γ) H, fun i => f (p i)) := by
  simp only [subcriticalState, HGamma, nuGamma, shiftedField,
    hGamma_recoordinate γ H f hf hp]

end CriticalFK.P65
