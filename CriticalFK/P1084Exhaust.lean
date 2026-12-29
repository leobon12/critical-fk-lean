import CriticalFK.P1084Data
import CriticalFK.P206SideKernel
import CriticalFK.P208Campbell
import CriticalFK.P209Single

/-! Finite counting windows suffice for the full two-side prescription. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1084
open S10 P203

theorem DiskWindow.mono {p : Bool} {A B : Set S10.Wall}
    (hB : DiskWindow p B) (hA : MeasurableSet A) (hab : A ⊆ B) : DiskWindow p A := by
  refine ⟨hA, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hB.bounded
    exact ⟨n, fun W hW => hn W (hab hW)⟩
  · obtain ⟨C, hC, hm⟩ := hB.moment
    refine ⟨C, hC, fun R => le_trans (lintegral_mono fun x => ?_) (hm R)⟩
    exact pow_le_pow_left₀ (by positivity) (measure_mono hab) 2

theorem measurable_jointCharacter (φ ψ : PlaneTest) :
    Measurable (jointCharacter φ ψ) := by
  have hc : Continuous fun x : ℝ × ℝ => charGaussian x.1 x.2 := by
    unfold charGaussian
    fun_prop
  exact hc.measurable.comp
    ((((P206.measurable_datum .left).mul_const (mass φ)).add
      ((P206.measurable_datum .right).mul_const (mass ψ))).prodMk
      ((P206.measurable_green_side .left φ φ).add
        (P206.measurable_green_side .right ψ ψ)))

theorem norm_jointCharacter_le {W : S10.Wall} (hW : W.Valid)
    {φ ψ : PlaneTest}
    (hφ : tsupport φ ⊆ points (sideWindow W .left))
    (hψ : tsupport ψ ⊆ points (sideWindow W .right)) :
    ‖jointCharacter φ ψ W‖ ≤ 1 :=
  P202.norm_charGaussian_le _ (add_nonneg (P209.var_nonneg hW hφ)
    (P209.var_nonneg hW hψ))

/-- Assemble bounded complex integral identities over a countable partition.
Measurability is required on the pieces, not assumed for a total selector. -/
theorem integral_eq_of_partition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {B : Set X} (hfin : μ B < ∞)
    (E : ℕ → Set X) (hm : ∀ n, MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) (hsub : ∀ n, E n ⊆ B)
    (hcover : B =ᵐ[μ] ⋃ n, E n) {f g : X → ℂ}
    (hf : ∀ n, AEStronglyMeasurable f (μ.restrict (E n)))
    (hg : AEStronglyMeasurable g (μ.restrict B))
    (hfb : ∀ᵐ x ∂μ.restrict B, ‖f x‖ ≤ 1)
    (hgb : ∀ᵐ x ∂μ.restrict B, ‖g x‖ ≤ 1)
    (heq : ∀ n, (∫ x in E n, f x ∂μ) = ∫ x in E n, g x ∂μ) :
    (∫ x in B, f x ∂μ) = ∫ x in B, g x ∂μ := by
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hfin⟩
  have hfm : AEStronglyMeasurable f (μ.restrict B) := by
    rw [Measure.restrict_congr_set hcover]
    exact AEStronglyMeasurable.iUnion hf
  have hfi : IntegrableOn f B μ :=
    (integrable_const (1 : ℝ)).mono' hfm hfb
  have hgi : IntegrableOn g B μ :=
    (integrable_const (1 : ℝ)).mono' hg hgb
  have hUB : (⋃ n, E n) ⊆ B := iUnion_subset hsub
  calc
    (∫ x in B, f x ∂μ) = ∫ x in ⋃ n, E n, f x ∂μ :=
      setIntegral_congr_set hcover
    _ = ∑' n, ∫ x in E n, f x ∂μ := integral_iUnion hm hd (hfi.mono_set hUB)
    _ = ∑' n, ∫ x in E n, g x ∂μ := tsum_congr heq
    _ = ∫ x in ⋃ n, E n, g x ∂μ := (integral_iUnion hm hd (hgi.mono_set hUB)).symm
    _ = ∫ x in B, g x ∂μ := setIntegral_congr_set hcover.symm

theorem sideGaussian_of_windows {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hc : CountingControl p Q)
    (hlocal : ∀ B : Set S10.Wall, DiskWindow p B → ∀ φ ψ : PlaneTest,
      Supports B φ ψ →
      AEStronglyMeasurable (sphereJoint φ ψ)
        ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) ∧ sphereDefect Q B φ ψ = 0) :
    SideGaussian (wallCampbell Q) := by
  intro B hB hfin φ ψ hs
  obtain ⟨C, hC, hcoverage⟩ := hc.2
  have hCW (n : ℕ) : DiskWindow p (C n) :=
    ⟨(hC n).1, (hC n).2.1, by
      obtain ⟨K, hK, hb, _⟩ := (hC n).2.2
      exact ⟨K, hK, hb⟩⟩
  let D : ℕ → Set S10.Wall := fun n => B ∩ disjointed C n
  have hD (n : ℕ) : MeasurableSet (D n) :=
    hB.inter (MeasurableSet.disjointed (fun n => (hC n).1) n)
  have hDW (n : ℕ) : DiskWindow p (D n) :=
    (hCW n).mono (hD n) (fun _ hx => disjointed_subset C n hx.2)
  have hds (n : ℕ) : Supports (D n) φ ψ := fun W hW => hs W hW.1
  let E : ℕ → Set PalmSample := fun n => Prod.snd ⁻¹' D n
  have hE (n : ℕ) : MeasurableSet (E n) := (hD n).preimage measurable_snd
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro x hi hj
    exact Set.disjoint_left.1 (disjoint_disjointed C hij) hi.2 hj.2
  have hcover : (Prod.snd ⁻¹' B : Set PalmSample) =ᵐ[wallCampbell Q] ⋃ n, E n := by
    have ha : ∀ᵐ x ∂wallCampbell Q, ∃ n, x.2 ∈ C n := by
      apply (P208.ae_wallCampbell_iff _ _).2
      filter_upwards [hg.valid, hg.avoids_pole] with x hv hp W hW
      exact hcoverage W (hv.1 W hW).1 (hp W hW)
    filter_upwards [ha] with x hx
    apply propext
    constructor
    · intro hxb
      have hxC : x.2 ∈ ⋃ n, disjointed C n := by
        rw [iUnion_disjointed]
        exact mem_iUnion.2 hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxC
      exact mem_iUnion.2 ⟨n, hxb, hn⟩
    · intro hxE
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxE
      exact hn.1
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
    apply (P208.ae_wallCampbell_iff _ _).2
    filter_upwards [hg.valid] with x hx W hW
    exact (hx.1 W hW).1
  apply integral_eq_of_partition (wallCampbell Q) hfin E hE hd
    (fun _ _ hx => hx.1) hcover (fun n => (hlocal _ (hDW n) φ ψ (hds n)).1)
    ((measurable_jointCharacter φ ψ).comp measurable_snd).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => (Lib.N27_1Fin.norm_cis_one _).le
  · filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (hB.preimage measurable_snd)]
      with x hx hxb
    exact norm_jointCharacter_le hx (hs x.2 hxb).1 (hs x.2 hxb).2
  · intro n
    exact sub_eq_zero.mp (hlocal _ (hDW n) φ ψ (hds n)).2

end CriticalFK.P1084
