import CriticalFK.P1949Fair

/-! P1949: the places of the labels in the limit law are independent uniform points; so there are no ties. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

/-- Independent uniform places. -/
def placeLaw : Measure Ring := (Measure.infinitePi fun _ : ℕ => seedLaw).map fun t k => wheel (t k)

theorem places_measurable : Measurable fun (t : ℕ → ℝ) (k : ℕ) => wheel (t k) :=
  measurable_pi_iff.2 fun k => wheel_continuous.measurable.comp (measurable_pi_apply k)

instance : IsProbabilityMeasure placeLaw := 
  (Measure.isProbabilityMeasure_map_iff places_measurable.aemeasurable).2 inferInstance

theorem key_law (key : List ℕ) : seedsLaw.map (fun s k => wheel (targetSeed s key k)) = placeLaw := by
  have h1 : seedsLaw.map (fun (s : Seeds) (k : ℕ) => s (2,key,k)) = Measure.infinitePi fun _ : ℕ => seedLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => seedLaw) (f := fun k : ℕ => ((2,key,k) : SeedKey)) fun k l h => (Prod.mk.inj (Prod.mk.inj h).2).2
  unfold placeLaw
  rw [← h1, Measure.map_map places_measurable (by fun_prop)]
  rfl

def placeTest (K : Ring →ᵇ ℝ) (ε : ℝ) (x : Read) : ℝ := (K (labN (x.2.1 [])) - ∫ L, K L ∂placeLaw) * cut ε (x.1.1 0)

theorem placeTest_continuous (K : Ring →ᵇ ℝ) (ε : ℝ) : Continuous (placeTest K ε) := by
  have h1 : Continuous fun x : Read => x.2.1 [] := by fun_prop
  have h3 : Continuous fun x : Read => x.1.1 0 := by fun_prop
  exact ((K.continuous.comp (labN_continuous.comp h1)).sub continuous_const).mul ((cut_continuous ε).comp h3)

theorem placeTest_le (K : Ring →ᵇ ℝ) (ε : ℝ) (x : Read) : |placeTest K ε x| ≤ 2 * ‖K‖ := by
  have h1 : |cut ε (x.1.1 0)| ≤ 1 := by rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le _ _
  have h2 : |∫ L, K L ∂placeLaw| ≤ ‖K‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := placeLaw) (ae_of_all _ fun L => K.norm_coe_le_norm L)
  have h3 := K.norm_coe_le_norm (labN (x.2.1 []))
  rw [Real.norm_eq_abs] at h3
  have := prod_le (A := 2 * ‖K‖) ((abs_sub (K (labN (x.2.1 []))) (∫ L, K L ∂placeLaw)).trans (by linarith)) h1
  rw [mul_one] at this; exact this

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])
variable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))

theorem place_disk (K : Ring →ᵇ ℝ) {η δ : ℝ}
    (hδ : ∀ L M : Ring, (∀ k, ‖L k‖ ≤ 1) → (∀ k, ‖M k‖ ≤ 1) → (∀ k, ‖L k - M k‖ ≤ δ) → |K L - K M| ≤ η)
    {p : ℕ} (hp : 0 < p) (hpd : 4 * Real.pi / p ≤ δ) (D : S03.Disk p) (P unit : ℝ) :
    |∫ s, (K (labN (diskFreshTree D s P unit [])) - ∫ L, K L ∂placeLaw) ∂seedsLaw| ≤ η := by
  obtain ⟨J,hJ,-⟩ := P1342.joined_exists p hp D
  have mt : Measurable fun (s : Seeds) (k : ℕ) => wheel (targetSeed s J.interior.key k) :=
    measurable_pi_iff.2 fun k => wheel_continuous.measurable.comp (measurable_pi_apply _)
  have m1 : Measurable fun s : Seeds => K (labN (diskFreshTree D s P unit [])) := K.continuous.measurable.comp
    (labN_continuous.measurable.comp ((measurable_pi_apply _).comp (P551.diskFreshTree_measurable P967.fan_borel D P unit)))
  have i1 : Integrable (fun s : Seeds => K (labN (diskFreshTree D s P unit []))) seedsLaw :=
    Integrable.of_bound m1.aestronglyMeasurable ‖K‖ (ae_of_all _ fun s => K.norm_coe_le_norm _)
  have i2 : Integrable (fun s : Seeds => K fun k => wheel (targetSeed s J.interior.key k)) seedsLaw :=
    Integrable.of_bound (K.continuous.measurable.comp mt).aestronglyMeasurable ‖K‖ (ae_of_all _ fun s => K.norm_coe_le_norm _)
  have e : ∫ L, K L ∂placeLaw = ∫ s, K (fun k => wheel (targetSeed s J.interior.key k)) ∂seedsLaw := by
    rw [← key_law J.interior.key, integral_map mt.aemeasurable K.continuous.measurable.aestronglyMeasurable]
  rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, e, ← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := seedsLaw) (C := η)
    (f := fun s => K (labN (diskFreshTree D s P unit [])) - K (fun k => wheel (targetSeed s J.interior.key k))) (by
      filter_upwards [seeds_fair] with s hs
      obtain ⟨-,-,-,-,e5⟩ := view_close hp hs (fun _ _ _ => 0) (0,0) P unit (D := D)
      exact hδ _ _ (labN_norm _) (fun k => (wheel_norm _).le) fun k => (e5 J hJ k).trans hpd)
  simpa using this

theorem place_small (K : Ring →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, ∀ Q ≥ N, ∀ u, |refMean h Ψ u Q (placeTest K ε)| ≤ η := by
  obtain ⟨δ,hδ,hF⟩ := uniform_test (K.compContinuous ⟨Prod.snd,continuous_snd⟩) hη
  have hK : ∀ L M : Ring, (∀ k, ‖L k‖ ≤ 1) → (∀ k, ‖M k‖ ≤ 1) → (∀ k, ‖L k - M k‖ ≤ δ) → |K L - K M| ≤ η := fun L M h1 h2 h3 =>
    hF 0 (by simp) 0 (by simp) L M h1 h2 (by simpa using hδ.le) h3
  refine ⟨4 * Real.pi / (δ * ε),fun Q hQ u => ?_⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have := P1298.blockLaw_probability c b Q
  have h1 := norm_integral_le_of_norm_le_const (μ := referenceBlockLaw c b Q) (C := η)
    (f := fun a => ∫ s, placeTest K ε (blockParameter a Q,diskFreshTree (a.2 (theDisk h)).2 s Q (pairAreaUnit Q),Ψ u (a.2 (theDisk h),s)) ∂seedsLaw) (by
      filter_upwards [size_ae h Q] with a ha
      by_cases hx : (blockParameter a Q).1 0 ≤ ε
      · simp only [placeTest, cut_zero hε hx, mul_zero, integral_zero, norm_zero]; exact hη.le
      · have h1 := size_large h ha hQ0 (not_le.1 hx)
        have h2 : 4 * Real.pi / δ ≤ ε * Q := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hQ hε.le)
          field_simp
        have h3 : (0:ℝ) < (a.2 (theDisk h)).1 := lt_of_lt_of_le (by positivity) h1
        have h4 : 4 * Real.pi / (a.2 (theDisk h)).1 ≤ δ := by
          rw [div_le_iff₀ h3, ← div_le_iff₀' hδ]; exact h2.trans h1
        have h5 := place_disk K hK (by exact_mod_cast h3) h4 (a.2 (theDisk h)).2 Q (pairAreaUnit Q)
        simp only [placeTest]
        rw [integral_mul_const, Real.norm_eq_abs]
        have h6 : |cut ε ((blockParameter a Q).1 0)| ≤ 1 := by rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le _ _
        simpa using prod_le h5 h6)
  rw [probReal_univ, mul_one] at h1; exact h1

section Limit
variable {ρ : Measure (BlockParameter × BlockPayload)} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)
include hm hP hw h

theorem places_limit (K : Ring →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) : ∫ x, placeTest K ε (reading x) ∂ρ = 0 :=
  limit_zero h hm hP hw (placeTest_continuous K ε) (placeTest_le K ε) fun _ hη => place_small h K hε hη
end Limit

end CriticalFK.P1949
