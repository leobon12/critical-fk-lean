import CriticalFK.P990Plan
import CriticalFK.P170Count
import CriticalFK.P611Loop

/-! P1041: the image of a loop under a coded chart, jointly continuous in the chart and the loop.
The code is extended to the whole sphere by folding the lower half-plane up. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1041
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf Sphere LoopCircle)
open P990 (K Chart chartMap)

/-- Fold the lower half-plane up. -/
def fold (z : ℂ) : ℂ := z.re + (|z.im| : ℝ) * Complex.I

theorem fold_im (z : ℂ) : (fold z).im = |z.im| := by simp [fold]
theorem fold_re (z : ℂ) : (fold z).re = z.re := by simp [fold]

theorem fold_of {z : ℂ} (hz : 0 ≤ z.im) : fold z = z :=
  Complex.ext (fold_re z) (by rw [fold_im, abs_of_nonneg hz])

theorem fold_norm (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply, fold_im, fold_re, abs_mul_abs_self]

theorem fold_cont : Continuous fold := by unfold fold; fun_prop

theorem fold_proper : Tendsto fold (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_norm_cobounded_atTop.congr fun z => (fold_norm z).symm

/-- The retraction of the sphere onto the closed half-plane. -/
def ret0 : Sph → Sph := OnePoint.map fold

theorem ret0_cont : Continuous ret0 := OnePoint.continuous_map fold_cont (by
  rw [coclosedCompact_eq_cocompact]; exact fold_proper)

theorem ret0_mem (z : Sph) : ret0 z ∈ K := by
  induction z using OnePoint.rec with
  | infty => exact Lib.N17_2Chart.pole_mem
  | coe z => exact P25.mem_closure_half (z := fold z) (by rw [fold_im]; exact abs_nonneg _)

theorem ret0_of {z : Sph} (hz : z ∈ K) : ret0 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (fold_of (P25.im_of_mem hz))

def ret : C(Sphere, K) := ⟨fun z => ⟨ret0 z, ret0_mem z⟩, ret0_cont.subtype_mk _⟩

def incl : C(K, Sphere) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The extension of a code to a continuous self-map of the sphere. -/
def ext (F : Chart) : C(Sphere, Sphere) := (incl.comp F).comp ret

theorem ext_eq (F : Chart) : EqOn (ext F) (chartMap F) K := fun z hz => by
  have h1 : ret z = ⟨z, hz⟩ := Subtype.ext (ret0_of hz)
  show ((F (ret z) : K) : Sph) = _
  rw [h1, ← P990.chartMap_coe F ⟨z, hz⟩]

theorem ext_cont : Continuous ext :=
  (ContinuousMap.continuous_precomp ret).comp (ContinuousMap.continuous_postcomp incl)

/-! ## Images of loops -/

/-- The image of a loop under a continuous map of the sphere. -/
def im (G : C(Sphere, Sphere)) (a : Loop) : Loop := loopOf (G.comp (Quot.out a))

theorem im_of (G : C(Sphere, Sphere)) (η : ParametrizedLoop) : im G (loopOf η) = loopOf (G.comp η) :=
  Quot.sound (P12.frechet_comp_zero G (CompactSpace.uniformContinuous_of_continuous G.continuous) (P12.frechet_out η))

theorem im_trace (G : C(Sphere, Sphere)) (a : Loop) : (im G a).trace = G '' a.trace := by
  unfold im
  rw [ST3.trace_loopOf]
  exact range_comp G _

theorem im_simple {G : C(Sphere, Sphere)} {a : Loop} (ha : a.IsSimple) (hG : InjOn G a.trace) : (im G a).IsSimple := by
  obtain ⟨η, rfl, hη⟩ := ha
  rw [ST3.trace_loopOf] at hG
  exact ⟨G.comp η, (im_of G η).symm, fun x y h => hη (hG (mem_range_self x) (mem_range_self y) h)⟩

theorem loopOf_open : IsOpenMap loopOf := by
  refine IsOpenMap.of_nhds_le fun η s hs => ?_
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
  refine Metric.mem_nhds_iff.2 ⟨r, hr, fun b hb => ?_⟩
  obtain ⟨ζ, rfl⟩ := Quot.exists_rep b
  have h1 : ST3.dLoop (loopOf ζ) (loopOf η) < r := hb
  rw [ST3.dLoop_loopOf] at h1
  obtain ⟨e, he⟩ := P12.frechet_exists_lt (f := η) (g := ζ) (r := r) (by rw [P12.frechet_comm]; exact h1)
  have h2 := h (show P12.reparam ζ e ∈ Metric.ball η r by rw [Metric.mem_ball, dist_comm]; exact he)
  have h3 : loopOf (P12.reparam ζ e) = loopOf ζ := by
    refine Quot.sound (le_antisymm ?_ (P12.frechet_nonneg _ _))
    exact (P12.frechet_le (P12.reparam ζ e) ζ e).trans_eq (dist_self _)
  have h4 : loopOf (P12.reparam ζ e) ∈ s := h2
  rw [h3] at h4
  exact h4

/-- **The image is jointly continuous in the map and the loop.** -/
theorem im_cont : Continuous fun p : C(Sphere, Sphere) × Loop => im p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map id loopOf : C(Sphere, Sphere) × ParametrizedLoop → _) :=
    IsOpenQuotientMap.id.prodMap ⟨Quot.mk_surjective, ST3.loopOf_continuous, loopOf_open⟩
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h1 : (fun p : C(Sphere, Sphere) × Loop => im p.1 p.2) ∘ Prod.map id loopOf =
      fun p : C(Sphere, Sphere) × ParametrizedLoop => loopOf (p.1.comp p.2) := funext fun p => im_of p.1 p.2
  rw [h1]
  exact ST3.loopOf_continuous.comp (continuous_fst.compCM continuous_snd)

end CriticalFK.P1041
