import CriticalFK.P335RingCollar
import CriticalFK.P30RingTop2

/-! P335: uniqueness of the annulus chart normalized at an interior point. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

variable {L M : ℝ} {h k : ℂ → ℂ} {D Γa Γb : Set ℂ}

theorem ring_modulus_unique (H : RingPar L h D Γa Γb) (K : RingPar M k D Γa Γb) : L = M := by
  have he := congrArg ENNReal.toReal (H.through_eq.symm.trans K.through_eq)
  rw [ENNReal.toReal_ofReal (by have := H.pos; positivity),
    ENNReal.toReal_ofReal (by have := K.pos; positivity)] at he
  exact (div_left_inj' (by positivity : 2 * Real.pi ≠ 0)).1 he

theorem ring_rotation (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ann (Real.exp (-L)), h z = k (c * z) := by
  let A := ann (Real.exp (-L))
  let f := fun z => Function.invFunOn k A (h z)
  let g := fun z => Function.invFunOn h A (k z)
  have hf : ∀ z ∈ A, f z ∈ A ∧ h z = k (f z) := by
    intro z hz
    have hm : h z ∈ k '' A := K.bij.image_eq.symm ▸ H.bij.mapsTo hz
    exact ⟨Function.invFunOn_mem hm, (Function.invFunOn_eq hm).symm⟩
  have hg : ∀ z ∈ A, g z ∈ A ∧ k z = h (g z) := by
    intro z hz
    have hm : k z ∈ h '' A := H.bij.image_eq.symm ▸ K.bij.mapsTo hz
    exact ⟨Function.invFunOn_mem hm, (Function.invFunOn_eq hm).symm⟩
  have hfd : DifferentiableOn ℂ f A :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn (isOpen_ann _) K.diff K.bij.injOn).comp
      H.diff (fun z hz => K.bij.image_eq.symm ▸ H.bij.mapsTo hz)
  have hgd : DifferentiableOn ℂ g A :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn (isOpen_ann _) H.diff H.bij.injOn).comp
      K.diff (fun z hz => H.bij.image_eq.symm ▸ K.bij.mapsTo hz)
  have hgf : ∀ z ∈ A, g (f z) = z := fun z hz =>
    H.bij.injOn (hg _ (hf z hz).1).1 hz
      ((hg _ (hf z hz).1).2.symm.trans (hf z hz).2.symm)
  have he : ∀ z ∈ A, ‖f z‖ = ‖z‖ := by
    intro z hz
    apply le_antisymm (ring_change_norm_le H K hf hfd hz)
    have hn := ring_change_norm_le K H hg hgd (hf z hz).1
    rwa [hgf z hz] at hn
  have hn : ∀ z ∈ A, z ≠ 0 := fun z hz => ann_ne_zero (Real.exp_pos _) hz
  have hqd : DifferentiableOn ℂ (fun z => f z / z) A := hfd.div differentiableOn_id hn
  have hqn : ∀ z ∈ A, ‖f z / z‖ = 1 := fun z hz => by
    rw [norm_div, he z hz, div_self (norm_ne_zero_iff.2 (hn z hz))]
  let z₀ : ℂ := (((Real.exp (-L) + 1) / 2 : ℝ) : ℂ)
  have hr : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith [H.pos])
  have hz₀ : z₀ ∈ A := by
    have hz : ‖z₀‖ = (Real.exp (-L) + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor <;> rw [hz] <;> linarith
  have hc : EqOn (fun z => f z / z) (Function.const ℂ (f z₀ / z₀)) A :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (IGBlueprint.Lib.N79_1Ring.isPreconnected_ring (Real.exp_pos _).le)
      (isOpen_ann _) hqd hz₀ (fun z hz => by
        simp only [Function.comp_def, mem_setOf_eq, hqn z hz, hqn z₀ hz₀, le_refl])
  refine ⟨f z₀ / z₀, hqn z₀ hz₀, fun z hz => ?_⟩
  have heq : f z = (f z₀ / z₀) * z := (div_eq_iff (hn z hz)).1 (hc hz)
  rw [← heq]
  exact (hf z hz).2

theorem ring_normalized_unique (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb)
    {s t : ℝ} (hs : s ∈ Ioo (Real.exp (-L)) 1) (ht : t ∈ Ioo (Real.exp (-L)) 1)
    (he : h (s : ℂ) = k (t : ℂ)) : EqOn h k (ann (Real.exp (-L))) := by
  have hs0 : 0 < s := (Real.exp_pos _).trans hs.1
  have ht0 : 0 < t := (Real.exp_pos _).trans ht.1
  have hsA : (s : ℂ) ∈ ann (Real.exp (-L)) := by
    simpa only [ann, mem_setOf_eq, mem_Ioo, Complex.norm_real, Real.norm_of_nonneg hs0.le] using hs
  have htA : (t : ℂ) ∈ ann (Real.exp (-L)) := by
    simpa only [ann, mem_setOf_eq, mem_Ioo, Complex.norm_real, Real.norm_of_nonneg ht0.le] using ht
  obtain ⟨c, hc, hrot⟩ := ring_rotation H K
  have hcs : c * (s : ℂ) = t := by
    apply K.bij.injOn _ htA ((hrot _ hsA).symm.trans he)
    simpa only [ann, mem_setOf_eq, norm_mul, hc, one_mul] using hsA
  have hst : s = t := by
    have hn := congrArg norm hcs
    simpa only [norm_mul, hc, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ht0.le] using hn
  have hc1 : c = 1 := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne')
    rw [one_mul, hcs, hst]
  intro z hz
  simpa only [hc1, one_mul] using hrot z hz

theorem ring_closed_unique (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb)
    (he : EqOn h k (ann (Real.exp (-L)))) : EqOn h k (cann (Real.exp (-L))) := by
  have hr : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith [H.pos])
  exact he.of_subset_closure H.cont K.cont
    (fun z hz => ⟨hz.1.le, hz.2.le⟩) (subset_closure_ann hr (Real.exp_pos _))

end CriticalFK.P335
