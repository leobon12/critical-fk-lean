import CriticalFK.P990Data
import CriticalFK.P609Dil

/-! P1039, part 1: continuous self-maps of the closed half-plane: the code of a sphere map, a continuous retraction, dilations, composition. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1039
open P990 (K Chart DiskCode chartMap chartMap_coe chartMap_cont chartMap_maps)

theorem K_cases {z : Sph} (hz : z ∈ K) : z = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ z = pt w := by
  induction z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe w => exact Or.inr ⟨w, Lib.N6_3Fin.closure_half_coe hz, rfl⟩

theorem pole_K : pole ∈ K := Lib.N17_2Chart.pole_mem

/-- The code of a sphere map which keeps the closed half-plane. -/
def ch (F : SphereMap) : Chart :=
  if h : ContinuousOn F K ∧ MapsTo F K K then ⟨fun z => ⟨F z, h.2 z.2⟩, (h.1.domRestrict).subtype_mk _⟩ else ContinuousMap.id K

theorem ch_apply {F : SphereMap} (h : ContinuousOn F K ∧ MapsTo F K K) (z : K) : (ch F z : Sph) = F z := by
  unfold ch; rw [dite_eq_left h]; rfl

theorem chartMap_ch {F : SphereMap} (h : ContinuousOn F K ∧ MapsTo F K K) : EqOn (chartMap (ch F)) F K := fun z hz => by
  rw [show chartMap (ch F) z = ch F ⟨z, hz⟩ from chartMap_coe _ ⟨z, hz⟩, ch_apply h]

theorem chartMap_comp (F G : Chart) : EqOn (chartMap (F.comp G)) (chartMap F ∘ chartMap G) K := fun z hz => by
  rw [show chartMap (F.comp G) z = (F.comp G) ⟨z, hz⟩ from chartMap_coe _ ⟨z, hz⟩]
  show _ = chartMap F (chartMap G z)
  rw [show chartMap G z = G ⟨z, hz⟩ from chartMap_coe _ ⟨z, hz⟩, chartMap_coe]; rfl

theorem chartMap_id : EqOn (chartMap (ContinuousMap.id K)) id K := fun z hz => chartMap_coe _ ⟨z, hz⟩

/-! ## A retraction of the sphere -/

def up (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩
theorem up_cont : Continuous up := by
  have : up = fun z => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := by funext z; apply Complex.ext <;> simp [up]
  rw [this]; fun_prop
theorem up_norm (z : ℂ) : ‖up z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]; simp [Complex.normSq_apply, up]

theorem fold_cont : Continuous (OnePoint.map up) := OnePoint.continuous_map up_cont (by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simp only [up_norm]
  exact tendsto_norm_cobounded_atTop)

theorem fold_mem (z : Sph) : OnePoint.map up z ∈ K := by
  induction z using OnePoint.rec with
  | infty => exact pole_K
  | coe w => exact Lib.N4_5.pt_mem_closure_half (abs_nonneg w.im)

theorem fold_eq {z : Sph} (hz : z ∈ K) : OnePoint.map up z = z := by
  rcases K_cases hz with rfl | ⟨w, hw, rfl⟩
  · rfl
  · show pt (up w) = pt w
    congr 1; exact Complex.ext rfl (abs_of_nonneg hw)

/-- The retraction. -/
def fold : C(Sph, K) := ⟨fun z => ⟨OnePoint.map up z, fold_mem z⟩, fold_cont.subtype_mk _⟩

/-- A map into the sphere, made a map into the half-plane. -/
def toK (F : C(K, Sph)) : Chart := fold.comp F

theorem measurable_toK : Measurable toK := (ContinuousMap.continuous_postcomp fold).measurable

theorem ch_toK {F : SphereMap} (h : ContinuousOn F K ∧ MapsTo F K K) (G : C(K, Sph)) (e : ∀ z : K, F z = G z) : ch F = toK G := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  rw [ch_apply h]
  show _ = OnePoint.map up (G z)
  rw [← e, fold_eq (h.2 z.2)]

/-! ## Composition and dilations -/

section
attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

theorem measurable_comp : Measurable fun p : Chart × Chart => p.1.comp p.2 :=
  (continuous_fst.compCM continuous_snd).measurable

theorem dil_ok (t : ℝ) : ContinuousOn (dilation (Real.exp t)) K ∧ MapsTo (dilation (Real.exp t)) K K := by
  refine ⟨(P609.dil_cont (Real.exp_pos t)).continuousOn, fun z hz => ?_⟩
  rcases K_cases hz with rfl | ⟨w, hw, rfl⟩
  · exact pole_K
  · rw [P609.dil_pt]
    exact Lib.N4_5.pt_mem_closure_half (by rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos t).le hw)

/-- The dilation by `exp t`. -/
def dilE (t : ℝ) : Chart := ch (dilation (Real.exp t))

theorem measurable_dilE : Measurable dilE := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => Measurable.subtype_mk ?_
  have e : (fun t => (dilE t z : Sph)) = fun t => dilation (Real.exp t) z := funext fun t => ch_apply (dil_ok t) z
  show Measurable fun t => (dilE t z : Sph)
  rw [e]
  rcases K_cases z.2 with h | ⟨w, -, h⟩
  · rw [h]; exact measurable_const
  · rw [h]
    show Measurable fun t : ℝ => pt ((Real.exp t : ℝ) * w)
    exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * w)).measurable

end

end CriticalFK.P1039
