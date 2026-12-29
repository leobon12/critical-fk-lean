import CriticalFK.P46Triples
import CriticalFK.P48MobiusAlgebra
import CriticalFK.P11LocalRemoval
import CriticalFK.P02Restriction
import MoT.S03S2A

/-! The exact coordinate cocycle, including charts whose poles differ. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2

theorem fractional_comp (a b c d e f g h : ℂ)
    (h2 : e * h - f * g ≠ 0) (z : Sphere) :
    fractional a b c d (fractional e f g h z) =
      fractional (a * e + b * g) (a * f + b * h)
        (c * e + d * g) (c * f + d * h) z := by
  have hh (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
      fractional a b c d (fractional e f g h (P10.homogeneous u v)) =
        fractional (a * e + b * g) (a * f + b * h)
          (c * e + d * g) (c * f + d * h) (P10.homogeneous u v) := by
    rw [P48.fractional_homogeneous _ _ _ _ _ _ huv,
      P48.fractional_homogeneous _ _ _ _ _ _ (P48.matrix_pair_ne _ _ _ _ _ _ h2 huv),
      P48.fractional_homogeneous _ _ _ _ _ _ huv]
    congr 1 <;> ring
  induction z using OnePoint.rec with
  | infty => simpa [P10.homogeneous, pole] using hh 1 0 (Or.inl one_ne_zero)
  | coe z => simpa [P10.homogeneous, pt] using hh z 1 (Or.inr one_ne_zero)

theorem isMobius_trans (f g : Sphere ≃ₜ Sphere) (hf : IsMobius f) (hg : IsMobius g) :
    IsMobius (g.trans f) := by
  obtain ⟨a, b, c, d, h1, he⟩ := hf
  obtain ⟨e, j, k, l, h2, hg⟩ := hg
  refine ⟨a * e + b * k, a * j + b * l, c * e + d * k, c * j + d * l, ?_, ?_⟩
  · convert mul_ne_zero h1 h2 using 1 <;> ring
  · intro z
    change f (g z) = _
    rw [he, hg, fractional_comp _ _ _ _ _ _ _ _ h2]

theorem scalar_eq_off_pair (H K : HMinusOne) (p q : ℂ)
    (he : ∀ φ : PlaneTest, p ∉ tsupport φ → q ∉ tsupport φ →
      scalarPlane H φ = scalarPlane K φ) : H = K := by
  apply P10.scalar_eq_off_point H K p
  intro φ hp
  have ht := (P11.scalar_cut_tendsto H q φ).sub (P11.scalar_cut_tendsto K q φ)
  have heq : (fun r => scalarPlane H (P10.cutTest q r φ) -
      scalarPlane K (P10.cutTest q r φ)) =ᶠ[𝓝[>] 0]
        fun _ => scalarPlane H φ - scalarPlane K φ := by
    filter_upwards [Lib.N25_1Fin.small_radii] with r hr
    have hp' : p ∉ tsupport (φ - P10.cutTest q r φ : PlaneTest) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp,
        notMem_tsupport_iff_eventuallyEq.mp
          (show p ∉ tsupport (P10.cutTest q r φ) from fun h =>
            hp (P11.cutTest_support q r φ h))] with z hz hz'
      change φ z - P10.cutTest q r φ z = 0
      rw [hz, hz', sub_self]
    have hh := he (φ - P10.cutTest q r φ) hp' (P10.cutTest_away q hr φ)
    rw [map_sub, map_sub] at hh
    linarith
  have hz : scalarPlane H φ - scalarPlane K φ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [sub_zero] using ht.congr' heq)
  exact sub_eq_zero.mp hz

theorem recoordinate_chg (H : HMinusOne) (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    {U V : Window} {ψ : ℂ → ℂ} (hψ : MoT.Conf ψ V U)
    (he : ∀ z ∈ points V, f (pt z) = pt (ψ z)) :
    restrictField V (localField 2 (recoordinate 2 H f)) =
      MoT.chg 2 V ψ (restrictField U (localField 2 H)) := by
  have ht := recoordinate_spec 2 H f hf U V ψ hψ he
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have hc := hψ.corr_cont 2
  have ht' : PullAdd ψ (MoT.corr 2 ψ) (restrictField U (localField 2 H))
      (restrictField V (localField 2 (recoordinate 2 H f))) := by
    change PullAdd ψ (fun z => MoT.Q 2 * Real.log ‖deriv ψ z‖) _ _
    rw [hq]
    exact ht
  have hh := P11.pullAdd_of_relation hψ hc ht'
  exact hh

theorem recoordinate_comp (H : HMinusOne) (f g : Sphere ≃ₜ Sphere)
    (hf : IsMobius f) (hg : IsMobius g) :
    recoordinate 2 (recoordinate 2 H f) g = recoordinate 2 H (g.trans f) := by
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
  have he : restrictField W (localField 2 (recoordinate 2 (recoordinate 2 H f) g)) =
      restrictField W (localField 2 (recoordinate 2 H (g.trans f))) := by
    rw [recoordinate_chg _ g ⟨e, j, k, l, hdet', hvalues'⟩ hGc hGpt,
      recoordinate_chg _ f ⟨a, b, c, d, hdet, hvalues⟩ hFc hFpt,
      MoT.chg_comp 2 hFc hGc,
      recoordinate_chg _ (g.trans f) ⟨s, t, u, v, hdet'', hvalues''⟩ hJc hJpt]
    exact MoT.S03S2.chg_congr' 2 (fun z hz => (hFG z hz).2) _
  apply scalar_eq_off_pair _ _ (coefficientPole B) (coefficientPole C)
  intro φ hp hq
  apply P10.scalar_pair_of_restrict_eq 2 _ _ W he φ
  intro z hz
  exact ⟨coefficient_denominator B (fun h => hp (h ▸ hz)),
    coefficient_denominator C (fun h => hq (h ▸ hz))⟩

end CriticalFK.P46
