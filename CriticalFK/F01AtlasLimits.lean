import CriticalFK.F01AtlasExterior
import CriticalFK.F01NormalFamily
import CriticalFK.F01Diagonal

/-! Normalized univalent limits on a disk exhaustion of a complex atlas. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)
namespace CriticalFK.F01.ComplexAtlas.DiskExhaustion
variable {X : Type*} [TopologicalSpace X] {A : ComplexAtlas X}
  {q : X} {U : Set X} (E : A.DiskExhaustion q U)
def transition (k m : ℕ) (z : ℂ) : ℂ := E.chart m ((E.chart k).symm z)

theorem target_mem (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ∈ (E.chart k).target := by
  rwa [E.target]

theorem symm_zero (k : ℕ) : (E.chart k).symm 0 = q := by
  rw [← E.base_zero k, (E.chart k).left_inv (E.base_mem k)]

theorem transition_zero (k m : ℕ) : E.transition k m 0 = 0 := by
  rw [transition, E.symm_zero, E.base_zero]

theorem transition_differentiable (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    DifferentiableOn ℂ (E.transition k m) (ball 0 1) := by
  apply (A.holomorphicChart_compatible S (E.chart k) (E.chart m) (E.holomorphic k) (E.holomorphic m)).mono
  intro z hz
  have hzt := E.target_mem k hz
  exact ⟨hzt, E.source_mono hkm ((E.chart k).map_target hzt)⟩

theorem transition_injOn {k m : ℕ} (hkm : k ≤ m) : InjOn (E.transition k m) (ball 0 1) := by
  intro z hz w hw he
  have hzt := E.target_mem k hz
  have hwt := E.target_mem k hw
  exact (E.chart k).symm.injOn hzt hwt ((E.chart m).injOn
    (E.source_mono hkm ((E.chart k).map_target hzt))
    (E.source_mono hkm ((E.chart k).map_target hwt)) he)

theorem transition_mapsTo {k m : ℕ} (hkm : k ≤ m) :
    MapsTo (E.transition k m) (ball 0 1) (ball 0 1) := by
  intro z hz
  have hx := (E.chart m).map_source (E.source_mono hkm ((E.chart k).map_target (E.target_mem k hz)))
  rwa [E.target m] at hx

theorem transition_deriv_ne_zero (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    deriv (E.transition k m) 0 ≠ 0 :=
  IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_ball
    (E.transition_differentiable S hkm) (E.transition_injOn hkm) (mem_ball_self one_pos)

theorem transition_comp {i j k : ℕ} (hij : i ≤ j) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    E.transition i k z = E.transition j k (E.transition i j z) := by
  simp only [transition]
  rw [(E.chart j).left_inv (E.source_mono hij ((E.chart i).map_target (E.target_mem i hz)))]

def coefficient (m : ℕ) : ℂ := deriv (E.transition 0 m) 0

theorem coefficient_ne_zero (S : X ≃ₜ Sph) (m : ℕ) : E.coefficient m ≠ 0 :=
  E.transition_deriv_ne_zero S (Nat.zero_le m)

theorem coefficient_chain (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    E.coefficient m = deriv (E.transition k m) 0 * E.coefficient k := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have h₁ := (E.transition_differentiable S (Nat.zero_le k)).differentiableAt (isOpen_ball.mem_nhds h0)
  have h₂ := (E.transition_differentiable S hkm).differentiableAt (isOpen_ball.mem_nhds h0)
  have h₂' : HasDerivAt (E.transition k m) (deriv (E.transition k m) 0) (E.transition 0 k 0) := by
    rw [E.transition_zero]
    exact h₂.hasDerivAt
  have hcomp := h₂'.comp 0 h₁.hasDerivAt
  have he : E.transition 0 m =ᶠ[𝓝 0] fun z => E.transition k m (E.transition 0 k z) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact E.transition_comp (Nat.zero_le k) hz
  exact (hcomp.congr_of_eventuallyEq he).deriv

def normalized (m : ℕ) (x : X) : ℂ := E.chart m x / E.coefficient m

def normalizedTransition (k m : ℕ) (z : ℂ) : ℂ := E.normalized m ((E.chart k).symm z)

theorem normalizedTransition_eq (k m : ℕ) (z : ℂ) :
    E.normalizedTransition k m z = E.transition k m z / E.coefficient m := rfl

theorem normalizedTransition_zero (k m : ℕ) : E.normalizedTransition k m 0 = 0 := by
  rw [E.normalizedTransition_eq, E.transition_zero, zero_div]

theorem normalizedTransition_differentiable (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    DifferentiableOn ℂ (E.normalizedTransition k m) (ball 0 1) :=
  (E.transition_differentiable S hkm).div_const _

theorem normalizedTransition_injOn (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    InjOn (E.normalizedTransition k m) (ball 0 1) := by
  intro z hz w hw he
  exact E.transition_injOn hkm hz hw ((div_left_injective₀ (E.coefficient_ne_zero S m)) he)

theorem normalizedTransition_hasDerivAt (S : X ≃ₜ Sph) {k m : ℕ} (hkm : k ≤ m) :
    HasDerivAt (E.normalizedTransition k m) (E.coefficient k)⁻¹ 0 := by
  have hd := ((E.transition_differentiable S hkm).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.div_const (E.coefficient m)
  have he : deriv (E.transition k m) 0 / E.coefficient m = (E.coefficient k)⁻¹ := by
    rw [E.coefficient_chain S hkm]
    field_simp [E.transition_deriv_ne_zero S hkm, E.coefficient_ne_zero S k]
  rw [he] at hd
  exact hd
theorem exists_normalized_limits (S : X ≃ₜ Sph) :
    ∃ (t : ℕ → ℕ) (f : ℕ → ℂ → ℂ), StrictMono t ∧ ∀ k,
      DifferentiableOn ℂ (f k) (ball 0 1) ∧ InjOn (f k) (ball 0 1) ∧
      f k 0 = 0 ∧ deriv (f k) 0 = (E.coefficient k)⁻¹ ∧
      TendstoLocallyUniformlyOn
        (fun m => E.normalizedTransition k (max k (t m))) (f k) atTop (ball 0 1) := by
  let Q (k : ℕ) (t : ℕ → ℕ) : Prop := ∃ f : ℂ → ℂ,
    TendstoLocallyUniformlyOn
      (fun m => E.normalizedTransition k (max k (t m))) f atTop (ball 0 1)
  have hsub : ∀ k t, Q k t → ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Q k (fun m => t (u m)) := by
    rintro k t ⟨f, hf⟩ u hu
    exact ⟨f, locallyUniform_subsequence hf hu⟩
  have heq : ∀ k t t' N, Q k t → (∀ m, N ≤ m → t' m = t m) → Q k t' := by
    rintro k t t' N ⟨f, hf⟩ he
    refine ⟨f, hf.congr_inseparable ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm z hz
    exact Inseparable.of_eq (by rw [he m hm])
  have hex : ∀ k, ∀ t : ℕ → ℕ, StrictMono t →
      ∃ t' : ℕ → ℕ, StrictMono t' ∧ Q k (fun m => t (t' m)) := by
    intro k t _
    obtain ⟨t', f, ht', _, hf⟩ := normalized_univalent_montel
      (fun m => E.normalizedTransition_differentiable S (Nat.le_max_left k (t m)))
      (fun m => E.normalizedTransition_injOn S (Nat.le_max_left k (t m)))
      (fun m => E.normalizedTransition_zero k (max k (t m)))
      (fun m => (E.normalizedTransition_hasDerivAt S (Nat.le_max_left k (t m))).deriv)
    exact ⟨t', ht', f, hf⟩
  obtain ⟨t, ht, hlim⟩ := diagonal_subsequence hsub heq hex
  choose f hf using hlim
  refine ⟨t, f, ht, fun k => ?_⟩
  have h := normalized_univalent_limit
    (fun m => E.normalizedTransition_differentiable S (Nat.le_max_left k (t m)))
    (fun m => E.normalizedTransition_injOn S (Nat.le_max_left k (t m)))
    (fun m => E.normalizedTransition_zero k (max k (t m)))
    (fun m => (E.normalizedTransition_hasDerivAt S (Nat.le_max_left k (t m))).deriv)
    (inv_ne_zero (E.coefficient_ne_zero S k)) (hf k)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf k⟩

theorem normalized_tendsto_on_source {t : ℕ → ℕ} (ht : StrictMono t)
    {k : ℕ} {f : ℂ → ℂ}
    (hf : TendstoLocallyUniformlyOn
      (fun m => E.normalizedTransition k (max k (t m))) f atTop (ball 0 1))
    {x : X} (hx : x ∈ (E.chart k).source) :
    Tendsto (fun m => E.normalized (t m) x) atTop (𝓝 (f (E.chart k x))) := by
  have hz : E.chart k x ∈ ball (0 : ℂ) 1 := by
    simpa only [E.target] using (E.chart k).map_source hx
  apply (hf.tendsto_at hz).congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  have hkm : k ≤ t m := hm.trans ht.le_apply
  simp only [max_eq_right hkm, normalizedTransition, (E.chart k).left_inv hx]

include E
theorem exists_global_chart (S : X ≃ₜ Sph) :
    ∃ c : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart c ∧ c.source = U := by
  obtain ⟨t, f, ht, hf⟩ := E.exists_normalized_limits S
  let F : X → ℂ := fun x => limUnder atTop (fun m => E.normalized (t m) x)
  have he (k : ℕ) {x : X} (hx : x ∈ (E.chart k).source) :
      F x = f k (E.chart k x) :=
    (E.normalized_tendsto_on_source ht (hf k).2.2.2.2 hx).limUnder_eq
  have hlocal (k : ℕ) : A.IsHolomorphicOn F (E.chart k).source := by
    have hh := IsHolomorphicOn.comp A ((E.holomorphic k).isHolomorphicOn A S)
      isOpen_ball (hf k).1 (fun x hx => by simpa only [E.target] using (E.chart k).map_source hx)
    exact IsHolomorphicOn.congr A hh (E.chart k).open_source (fun x hx => he k hx)
  have hF : A.IsHolomorphicOn F U := by
    apply A.isHolomorphicOn_of_local
    intro x hx
    rw [← E.cover] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ⟨(E.chart k).source, (E.chart k).open_source, hk, hlocal k⟩
  have hi : InjOn F U := by
    intro x hx y hy hxy
    rw [← E.cover] at hx hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := mem_iUnion.mp hy
    have hxm := E.source_mono (Nat.le_max_left k l) hk
    have hym := E.source_mono (Nat.le_max_right k l) hl
    rw [he (max k l) hxm, he (max k l) hym] at hxy
    have hxz : E.chart (max k l) x ∈ ball (0 : ℂ) 1 := by
      simpa only [E.target] using (E.chart (max k l)).map_source hxm
    have hyz : E.chart (max k l) y ∈ ball (0 : ℂ) 1 := by
      simpa only [E.target] using (E.chart (max k l)).map_source hym
    exact (E.chart (max k l)).injOn hxm hym ((hf (max k l)).2.1 hxz hyz hxy)
  have hU : IsOpen U := E.cover ▸ isOpen_iUnion (fun k => (E.chart k).open_source)
  exact ⟨A.chartFromInjection S hU hF.1 hi,
    A.chartFromInjection_holomorphic S hU hF hi, rfl⟩

end CriticalFK.F01.ComplexAtlas.DiskExhaustion
