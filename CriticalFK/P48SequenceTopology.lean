import CriticalFK.P48ChartBasics
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
open Set Filter Topology
open scoped Classical OnePoint
namespace CriticalFK.P48

theorem eventually_onePoint_nat {P : OnePoint ℕ → Prop}
    (hinfty : P ∞) (hn : ∀ᶠ n : ℕ in atTop, P n) : ∀ᶠ a in 𝓝 (∞ : OnePoint ℕ), P a := by
  simpa [OnePoint.nhds_infty_eq, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using And.intro hn hinfty

theorem seqExtension_continuousAt_infty
    {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F]
    {u : ℕ → E → F} {v : E → F} {x : E} {K : Set E}
    (hK : K ∈ 𝓝 x) (hv : ContinuousAt v x)
    (hu : TendstoUniformlyOn u v atTop K) :
    ContinuousAt (fun p : OnePoint ℕ × E => p.1.elim v u p.2) (∞, x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn := (Metric.tendstoUniformlyOn_iff.mp hu) (ε / 2) (half_pos hε)
  have ha : ∀ᶠ a : OnePoint ℕ in 𝓝 ∞, ∀ y ∈ K, dist (a.elim v u y) (v y) < ε / 2 := by
    apply eventually_onePoint_nat
    · intro y _; simpa using half_pos hε
    · change ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, dist (u n y) (v y) < ε / 2
      exact hn.mono fun n hn y hy => by simpa only [dist_comm] using hn y hy
  have hy : ∀ᶠ y in 𝓝 x, y ∈ K ∧ dist (v y) (v x) < ε / 2 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ K from hK).and ((Metric.tendsto_nhds.mp hv) _ (half_pos hε))
  filter_upwards [continuousAt_fst.tendsto ha, continuousAt_snd.tendsto hy] with p hp hpy
  exact (dist_triangle _ _ _).trans_lt (add_lt_add (hp p.2 hpy.1) hpy.2) |>.trans_eq (add_halves ε)

theorem seqExtension_continuousAt_coe
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {u : ℕ → E → F} {v : E → F} {x : E} {n : ℕ} (hu : ContinuousAt (u n) x) :
    ContinuousAt (fun p : OnePoint ℕ × E => p.1.elim v u p.2) (n, x) := by
  have he : (fun p : OnePoint ℕ × E => p.1.elim v u p.2) =ᶠ[𝓝 ((n : OnePoint ℕ), x)] fun p => u n p.2 := by
    have hn : { (n : OnePoint ℕ) } ∈ 𝓝 (n : OnePoint ℕ) := by
      rw [OnePoint.nhds_coe_eq]
      simp
    filter_upwards [continuousAt_fst.tendsto hn] with p hp
    have hp' : p.1 = (n : OnePoint ℕ) := hp
    rw [hp']; rfl
  exact (hu.comp continuousAt_snd).congr_of_eventuallyEq he

end CriticalFK.P48
