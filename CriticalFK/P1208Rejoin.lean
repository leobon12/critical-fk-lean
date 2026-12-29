import CriticalFK.P1208Both
import CriticalFK.P1208Harm
import CriticalFK.P206SideDomains
import CriticalFK.P205Palm

/-! P1208: the joint record of the two sides: countably generated, contained in the record of the
fresh field on the success event, and known from the two records and the two lifts. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open QuantumZipper.LateralGerm (aeClosure)
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180 P801

theorem comap_le_clos {Ω β : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    [mβ : MeasurableSpace β] {f f' : Ω → β} (hf' : Measurable[m] f')
    (h : f =ᵐ[M] f') : MeasurableSpace.comap f mβ ≤ aeClosure m M := by
  rintro _ ⟨N, hN, rfl⟩
  refine ⟨f' ⁻¹' N, hf' hN, ?_⟩
  filter_upwards [h] with ω hω
  refine propext ?_
  show f ω ∈ N ↔ f' ω ∈ N
  rw [hω]

/-- Both records and the shift. -/
@[reducible] def two {Ω : Type} (base 𝒪 : MeasurableSpace Ω) (n : Ω → ℤ) : MeasurableSpace Ω :=
  (base ⊔ 𝒪) ⊔ MeasurableSpace.comap n inferInstance

open scoped Classical in
/-- The field where the second record fails. -/
def failed {Ω : Type} (G : Set Ω) (K : Ω → PlaneField) (ω : Ω) : PlaneField :=
  if ω ∈ G then 0 else K ω

@[reducible] def joint {Ω : Type} (base 𝒪 : MeasurableSpace Ω) (n : Ω → ℤ) (g : Ω → PlaneField)
    (G : Set Ω) (K : Ω → PlaneField) : MeasurableSpace Ω :=
  (two base 𝒪 n ⊔ MeasurableSpace.comap g inferInstance) ⊔
    MeasurableSpace.comap (failed G K) inferInstance

theorem measurable_failed {Ω : Type} [mΩ : MeasurableSpace Ω] {G : Set Ω} {K : Ω → PlaneField}
    (hG : MeasurableSet G) (hK : Measurable K) : Measurable (failed G K) := by
  classical
  exact Measurable.ite hG measurable_const hK

theorem joint_cg {Ω : Type} {base 𝒪 : MeasurableSpace Ω} {n : Ω → ℤ} {g : Ω → PlaneField}
    {G : Set Ω} {K : Ω → PlaneField} (hb : @MeasurableSpace.CountablyGenerated Ω base)
    (ho : @MeasurableSpace.CountablyGenerated Ω 𝒪) :
    @MeasurableSpace.CountablyGenerated Ω (joint base 𝒪 n g G K) := by
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  exact ((((hb.sup ho).sup (.comap n)).sup (.comap g)).sup (.comap (failed G K)))

theorem joint_loc {Ω : Type} {base 𝒪 ℱ : MeasurableSpace Ω} {n : Ω → ℤ} {g : Ω → PlaneField}
    {G : Set Ω} {K : Ω → PlaneField} (h : two base 𝒪 n ≤ ℱ) (hg : Measurable[ℱ] g)
    (hG : MeasurableSet[ℱ] G) : joint base 𝒪 n g G K ≤ P1155.loc ℱ G hG := by
  refine sup_le (sup_le (h.trans P1155.le_loc) (hg.comap_le.trans P1155.le_loc)) ?_
  have h0 : Measurable[P1155.loc ℱ G hG] fun _ : Ω => (0 : PlaneField) :=
    @measurable_const _ _ _ (P1155.loc ℱ G hG) _
  exact (P1155.loc_congr h0 fun ω hω => by simp [failed, hω]).comap_le

theorem joint_clos_aux {Ω : Type} {base 𝒪 𝒵 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {M : Measure Ω} {r : ℝ} (hr : 0 < r) {n : Ω → ℤ} {g K K' : Ω → PlaneField} {W : Ω → Window}
    {G : Set Ω} (hW : Measurable[two base 𝒪 n] W) (hg : Measurable[recd (two base 𝒪 n) K W] g)
    (hG : MeasurableSet[𝒪] G) (hlift : ∀ᵐ ω ∂M, K ω = shift (K' ω) ((n ω : ℝ) * r))
    (z1 : base ≤ 𝒵) (z2 : 𝒪 ≤ 𝒵) (z3 : MeasurableSpace.comap K inferInstance ≤ 𝒵)
    (z4 : MeasurableSpace.comap K' inferInstance ≤ 𝒵) : joint base 𝒪 n g G K ≤ aeClosure 𝒵 M := by
  obtain ⟨φ₀, hm0⟩ := P205.exists_unit
  have k1 : Measurable[𝒵] K := (comap_measurable K).mono z3 le_rfl
  have k2 : Measurable[𝒵] K' := (comap_measurable K').mono z4 le_rfl
  have e1 : MeasurableSpace.comap (fun ω => K ω φ₀) inferInstance ≤ 𝒵 :=
    Measurable.comap_le (m₁ := 𝒵) ((measurable_distOn_apply φ₀).comp k1)
  have e2 : MeasurableSpace.comap (fun ω => K' ω φ₀) inferInstance ≤ 𝒵 :=
    Measurable.comap_le (m₁ := 𝒵) ((measurable_distOn_apply φ₀).comp k2)
  have z5 : two base 𝒪 n ≤ aeClosure 𝒵 M := by
    refine sup_le ((sup_le z1 z2).trans (P1155.le_clos M)) (comap_le_clos
      (f' := sh r φ₀ K K') ((meas_sh r φ₀ K K').mono (sup_le e1 e2) le_rfl) ?_)
    filter_upwards [hlift] with ω hω
    exact (sh_eq hr hm0 hω).symm
  have z6 : recd (two base 𝒪 n) K W ≤ aeClosure 𝒵 M :=
    (recd_le hW).trans (sup_le z5 (z3.trans (P1155.le_clos M)))
  have z7 : Measurable[𝒵] (failed G K) := measurable_failed (mΩ := 𝒵) (z2 _ hG) k1
  exact sup_le (sup_le z5 (hg.comap_le.trans z6)) (z7.comap_le.trans (P1155.le_clos M))

theorem joint_clos {Ω : Type} {base 𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    {r : ℝ} (hr : 0 < r) {n : Ω → ℤ} {g K K' : Ω → PlaneField} {W : Ω → Window} {G : Set Ω}
    (hW : Measurable[two base 𝒪 n] W) (hg : Measurable[recd (two base 𝒪 n) K W] g)
    (hG : MeasurableSet[𝒪] G) (hlift : ∀ᵐ ω ∂M, K ω = shift (K' ω) ((n ω : ℝ) * r)) :
    joint base 𝒪 n g G K ≤ aeClosure ((𝒪 ⊔ MeasurableSpace.comap K' inferInstance) ⊔
      (MeasurableSpace.comap K inferInstance ⊔ base)) M :=
  joint_clos_aux hr hW hg hG hlift (le_sup_right.trans le_sup_right) (le_sup_left.trans le_sup_left)
    (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)

open scoped Classical in
/-- A density of a harmonic distribution. -/
def dens {Ω : Type} (g : Ω → PlaneField) (W : Ω → Window) (ω : Ω) : ℂ → ℝ :=
  if h : HarmonicDist (g ω) (points (W ω)) then h.choose else 0

theorem dens_spec {Ω : Type} {g : Ω → PlaneField} {W : Ω → Window} {ω : Ω}
    (h : HarmonicDist (g ω) (points (W ω))) : Harmonic (points (W ω)) (dens g W ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (W ω) → g ω φ = ∫ z, dens g W ω z * φ z := by
  have h2 : dens g W ω = h.choose := by unfold dens; exact dite_eq_left h
  rw [h2]; exact h.choose_spec

/-- The full record with the joint sigma algebra. -/
theorem joint_full {Ω : Type} {base 𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n : Ω → ℤ} {g K : Ω → PlaneField} {W : Ω → Window} {G : Set Ω}
    (F : FreshOn (two base 𝒪 n) P K G W) (hg : Measurable[recd (two base 𝒪 n) K W] g)
    (hc : ∀ E, MeasurableSet[recd (two base 𝒪 n) K W] E → E ⊆ G → ∀ (φ : PlaneTest) (a : ℝ),
        ∫ ω in E, cis (a * K ω φ) ∂P =
          ∫ ω in E, charGaussian (a * g ω φ) (a ^ 2 * greenCov (points (W ω)) φ φ) ∂P) :
    FullRecordOn (joint base 𝒪 n g G K) P ⊤ G K g W where
  le := sup_le (sup_le F.le (hg.mono F.recd_le' le_rfl).comap_le)
    (measurable_failed (F.le _ F.hG) F.hK).comap_le
  hm := F.hK
  gm := (comap_measurable g).mono (le_sup_right.trans le_sup_left) le_rfl
  om := F.hW.mono (le_sup_left.trans le_sup_left) le_rfl
  success := ((le_sup_left : two base 𝒪 n ≤ _).trans le_sup_left) _ F.hG
  sub := ae_of_all _ fun _ _ => le_top
  cond := fun E hE hEG φ => by
    have h0 : two base 𝒪 n ≤ recd (two base 𝒪 n) K W := le_sup_left
    have h1 := hc E (P1155.loc_sub (joint_loc h0 hg (h0 _ F.hG) _ hE) hEG) hEG φ 1
    simpa only [one_mul, one_pow] using h1

end CriticalFK.P1208
