import CriticalFK.P1156Plan
import CriticalFK.P1237Cell
import CriticalFK.P1237Glue

/-! P1237: crossing tests reduce to tests inside the intersection of the two cells. First cut
off in the left cell, which lies in the overlap; then read the field through the other one and
cut off in the right cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1237
open S10 P801 P1156

/-- A test read on another window, zero when its support does not fit. -/
def toT {W : Window} (V : Window) (φ : Test W) : Test V :=
  if tsupport φ ⊆ points V then asTest V φ else 0

theorem toT_eq {W V : Window} {φ : Test W} (h : tsupport φ ⊆ points V) :
    toT V φ = asTest V φ := ite_eq_left h

theorem coe_toT {W V : Window} {φ : Test W} (h : tsupport φ ⊆ points V) :
    ⇑(toT V φ) = ⇑φ := by rw [toT_eq h, Lib.N2_3.coe_asTest φ h]

theorem supp_toT {W : Window} (V : Window) (φ : Test W) : tsupport (toT V φ) ⊆ tsupport φ := by
  by_cases k : tsupport φ ⊆ points V
  · rw [coe_toT k]
  · have h0 : ⇑(toT V φ) = 0 := by rw [toT, ite_eq_right k]; rfl
    rw [h0, tsupport_zero]
    exact empty_subset _

theorem field_memLp (hF : S43.U6_1a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hp : HasFullGibbsLaw P U c h T) (φ : Test U) : MemLp (fun ω => h ω φ) 2 P := by
  have h1 := (P38.gff_second_moment hU.2 c φ).1
  rw [← P1019.fullGibbs_field_law hF hp] at h1
  exact h1.comp_measurePreserving ⟨hp.1, rfl⟩

theorem residual_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {X Y : Ω → ℝ}
    {Z : Fin N → Ω → ℝ} {C : Fin N → Set Ω} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hC : ∀ i, MeasurableSet (C i)) :
    MemLp (fun ω => X ω - ((∑ i, (C i).indicator (Z i) ω) + Y ω)) 2 P :=
  hX.sub ((memLp_finsetSum _ fun i _ => (hZ i).indicator (hC i)).add hY)

theorem Gap4_of : CriticalFK.P1156.Gap4 := by
  intro hF hK hS Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t φ ε hε
  have := hp.probability
  have hJ : jointCellRecord flags U V h k T R s t ≤ mΩ := P1072.jointRecord_le hp.flags_le hp.left.1 hp.right.1
    hp.left.2.1 hp.right.2.1 s t
  have hlJ : cellRecord U h T s ≤
      jointCellRecord flags U V h k T R s t := le_sup_of_le_left le_sup_right
  have hrJ : cellRecord V k R t ≤
      jointCellRecord flags U V h k T R s t := le_sup_right
  set E := cellEvent O G T R s t with hEd
  have hE : MeasurableSet[jointCellRecord flags U V h k T R s t] E := P1072.cellEvent_measurable U V O h k T R hp.success s t
  obtain ⟨S, hSm, hSa⟩ := hS Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  obtain ⟨g, hg, -⟩ := hK Ω P U hU c h T hp.left s
  obtain ⟨g', hg', -⟩ := hK Ω P V hV d k R hp.right t
  have h2 := field_memLp hF hU hp.left
  have k2 := field_memLp hF hV hp.right
  obtain ⟨N, ψ, C, Y₁, hC, hY₁, hY₁2, hb⟩ := one_cell hU.2 hg h2 φ (ε := ε / 4) (by positivity)
  set δ : ℝ := ε / (4 * (N : ℝ) ^ 2 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  choose M χ D Y₂ hD hY₂ hY₂2 hb₂ using fun i : Fin N =>
    one_cell hV.2 hg' k2 (toT V (ψ i)) (ε := δ) hδ0
  -- the relation between the two fields, for tests of the overlap
  have lift : ∀ (θ : Test U) (B : Set Ω),
      (∀ ω ∈ B, ω ∈ E → tsupport θ ⊆ points (nodeWindow (T ω) s)) →
      ∀ᵐ ω ∂P, ω ∈ E → ω ∈ B →
        k ω (toT V θ) = h ω θ + S ω * (commonPeriod * ∫ z, θ z) := fun θ B hB => by
    filter_upwards [hp.aligned, hSa] with ω ha hs hω hωB
    obtain ⟨a⟩ := ha hω.1
    have hO := (hB ω hωB hω).trans hω.2.2.2.1
    rw [toT_eq (hO.trans a.right_le), P1131.lift_apply a θ hO, hs hω a]
  have hχ : ∀ i j, tsupport (toT U (χ i j)) ⊆ tsupport (ψ i) := fun i j =>
    (supp_toT U _).trans ((hD i j).2.2.1.trans (supp_toT V _))
  have hback : ∀ i j, toT V (toT U (χ i j)) = χ i j := fun i j => by
    have h1 : tsupport (χ i j) ⊆ points U :=
      ((hD i j).2.2.1.trans (supp_toT V _)).trans (ψ i).tsupport_subset
    have e1 := coe_toT (V := U) h1
    have h3 : tsupport (toT U (χ i j)) ⊆ points V := by
      rw [e1]; exact (χ i j).tsupport_subset
    exact DFunLike.coe_injective ((coe_toT h3).trans e1)
  have hEl : E ⊆ {ω | (T ω).active s} := fun ω hω => hω.2.1
  have hEr : E ⊆ {ω | (R ω).active t} := fun ω hω => hω.2.2.1
  have hsm : Measurable[jointCellRecord flags U V h k T R s t] fun ω => (S ω : ℝ) := (measurable_of_countable _).comp hSm
  obtain ⟨Y, hY, hY2, hfin⟩ := two_step (P := P) hJ hE (X := fun ω => h ω φ)
    (S := fun ω => (S ω : ℝ)) (Y₁ := Y₁) (Z := fun i ω => h ω (ψ i))
    (Z' := fun i ω => k ω (toT V (ψ i))) (Y₂ := Y₂) (C := C) (D := D)
    (Q := fun i j ω => h ω (toT U (χ i j))) (Q' := fun i j ω => k ω (χ i j))
    (a := fun i => commonPeriod * ∫ z, ψ i z)
    (b := fun i j => commonPeriod * ∫ z, toT U (χ i j) z)
    (h2 φ) hsm (hY₁.mono hlJ le_rfl) hY₁2 (fun i => (hY₂ i).mono hrJ le_rfl) hY₂2
    (fun i => hlJ _ (hC i).1) (fun i j => hrJ _ (hD i j).1) (fun i => h2 _) (fun i => k2 _)
    (fun i j => h2 _) (fun i j => k2 _)
    (fun i => lift (ψ i) (C i) fun ω hω _ => (hC i).2.2.2 ω hω)
    (fun i j => by
      filter_upwards [lift (toT U (χ i j)) (C i) fun ω hω _ =>
        (hχ i j).trans ((hC i).2.2.2 ω hω)] with ω h1 hω hωC _
      rw [← h1 hω hωC, hback])
    (ε := ε)
    ((setIntegral_mono_set (residual_memLp (h2 φ) hY₁2 (fun i => h2 (ψ i))
      fun i => hJ _ (hlJ _ (hC i).1)).integrable_sq.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (HasSubset.Subset.eventuallyLE hEl)).trans hb)
    (fun i => by
      have h1 := (setIntegral_mono_set (residual_memLp (k2 (toT V (ψ i))) (hY₂2 i)
        (fun j => k2 (χ i j)) fun j => hJ _ (hrJ _ (hD i j).1)).integrable_sq.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) (HasSubset.Subset.eventuallyLE hEr)).trans (hb₂ i)
      rw [Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)
  let e := Fintype.equivFin ((i : Fin N) × Fin (M i))
  refine ⟨_, fun n => toT U (χ (e.symm n).1 (e.symm n).2),
    fun n => E ∩ C (e.symm n).1 ∩ D (e.symm n).1 (e.symm n).2, Y, fun n =>
      ⟨(hE.inter (hlJ _ (hC _).1)).inter (hrJ _ (hD _ _).1), fun ω hω => ⟨hω.1.1, ?_⟩⟩,
    hY, hY2, ?_⟩
  · exact subset_inter ((hχ _ _).trans ((hC _).2.2.2 ω hω.1.2))
      ((supp_toT U _).trans ((hD _ _).2.2.2 ω hω.2))
  · refine (le_of_eq ?_).trans hfin
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h3 := Equiv.sum_comp e.symm fun p : (i : Fin N) × Fin (M i) =>
      (E ∩ C p.1 ∩ D p.1 p.2).indicator (fun ω => h ω (toT U (χ p.1 p.2))) ω
    simp only [h3]

#print axioms Gap4_of

end CriticalFK.P1237
