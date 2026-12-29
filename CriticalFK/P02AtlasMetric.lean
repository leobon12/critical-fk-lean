import CriticalFK.P02AtlasLocal

/-! The finite-chain axioms on a compatible open atlas yield one continuous
local length metric, with the original topology. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem internalEDist_map_le_of_nonexpanding {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y)
    (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) (x y : X) :
    LQGMetric.MetricGeometry.internalEDist univ (f x) (f y) ≤
      LQGMetric.MetricGeometry.internalEDist univ x y := by
  open LQGMetric.MetricGeometry in
  have hfc : LipschitzWith 1 f := fun x y => by simpa using hf x y
  refine le_iInf fun p => (internalEDist_le_pathLength
    (p.1.map hfc.continuous) (fun _ => mem_univ _)).trans ?_
  unfold pathLength LQGMetric.MetricGeometry.curveLength eVariationOn
  apply iSup_mono
  intro q
  apply Finset.sum_le_sum
  intro i hi
  exact hf _ _

namespace Atlas.Data
variable {U : Window} (A : Atlas.Data U)

/-- Existence from the algebraic characterization shared by finite-chain
metrics. All endpoints and all charts are covered by the same deterministic result. -/
theorem metric_of_potentials (k : U → U → ℝ≥0∞)
    (h0 : ∀ x, k x x = 0) (htri : ∀ x y z, k x z ≤ k x y + k y z)
    (hk : A.DominatesPotentials k)
    (hup : ∀ i (x y : A.window i), k (A.inclusion i x) (A.inclusion i y) ≤
      A.distance i (x, y))
    (hcover : ∀ x : U, ∃ i, (x : ℂ) ∈ (A.window i : Set ℂ)) :
    ∃ d : Distance U, (∀ x y, d (x, y) = k x y) ∧ IsLocalLengthMetric d := by
  have hsymle (x y : U) : k y x ≤ k x y := by
    have hh : ∀ i (u v : A.window i), k (A.inclusion i v) x ≤
        k (A.inclusion i u) x + A.distance i (u, v) := by
      intro i u v
      apply (htri _ _ _).trans
      rw [add_comm]
      exact add_le_add le_rfl ((hup i v u).trans_eq ((A.regular i).metric.2.2.1 v u))
    simpa only [h0, zero_add] using hk (fun z => k z x) hh x y
  have hsym (x y : U) : k x y = k y x := le_antisymm (hsymle y x) (hsymle x y)
  let E : PositiveQMetric.ExtMetric U :=
    ⟨fun p => k p.1 p.2, h0, A.separates k hk hcover, hsym, htri⟩
  have hp : Continuous E.pt := EMetric.continuous_iff.mpr (by
    intro x ε hε
    obtain ⟨i, hx⟩ := hcover x
    let x' : A.window i := ⟨x, hx⟩
    let N : Set (A.window i) := {y | A.distance i (y, x') < ε}
    have hN : IsOpen N := isOpen_lt
      ((A.distance i).continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    let O : Set U := Subtype.val ⁻¹' (Subtype.val '' N : Set ℂ)
    have hO : IsOpen O :=
      ((A.window i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hN).preimage continuous_subtype_val
    have hxO : x ∈ O := ⟨x', by simpa [N, (A.regular i).metric.1] using hε, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := EMetric.mem_nhds_iff.mp (hO.mem_nhds hxO)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, he⟩ := hball hy
    have he' : A.inclusion i z = y := Subtype.ext he
    change k y x < ε
    rw [← he']
    exact (hup i z x').trans_lt hz)
  have hv : Continuous E.val := continuous_def.mpr (by
    intro O hO
    apply EMetric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hb⟩ := A.ball_subset k hk hcover O hO (E.val x) hx
    refine ⟨r, hr, fun y hy => hb (E.val y) ?_⟩
    change k (E.val y) (E.val x) < r at hy
    rwa [hsym])
  let e : U ≃ₜ E.Space :=
    { toEquiv := ⟨E.pt, E.val, fun _ => rfl, fun _ => rfl⟩
      continuous_toFun := hp
      continuous_invFun := hv }
  have hc : Continuous (fun p : U × U => k p.1 p.2) :=
    (hp.comp continuous_fst).edist (hp.comp continuous_snd)
  let d : Distance U := ⟨_, hc⟩
  refine ⟨d, fun _ _ => rfl, isLocalLengthMetric_of_homeomorph d e (fun _ _ => rfl) ?_⟩
  open LQGMetric.MetricGeometry in
  have hstep (i : A.Index) (x y : A.window i) :
      internalEDist univ (E.pt (A.inclusion i x)) (E.pt (A.inclusion i y)) ≤ A.distance i (x, y) := by
    letI : PseudoEMetricSpace (A.window i) :=
      (metricSpace (A.distance i) (A.regular i)).toPseudoEMetricSpace
    have hh := internalEDist_map_le_of_nonexpanding
      (E.pt ∘ A.inclusion i) (fun u v => by
        change k (A.inclusion i u) (A.inclusion i v) ≤ A.distance i (u, v)
        exact hup i u v) x y
    have hl := internalDistance_eq_library (A.distance i) (A.regular i) univ x y
    rw [(A.regular i).length] at hl
    exact hh.trans_eq hl.symm
  intro x y
  apply le_antisymm _ (edist_le_internalEDist univ x y)
  let φ : U → ℝ≥0∞ := fun z => internalEDist univ x (E.pt z)
  have hs : ∀ i (u v : A.window i), φ (A.inclusion i v) ≤
      φ (A.inclusion i u) + A.distance i (u, v) := by
    intro i u v
    exact (internalEDist_triangle univ x _ _).trans (add_le_add le_rfl (hstep i u v))
  have hh := hk φ hs (E.val x) (E.val y)
  have hz : φ (E.val x) = 0 := internalEDist_self (mem_univ x)
  rw [hz, zero_add] at hh
  exact hh

end Atlas.Data
end CriticalFK.P02
