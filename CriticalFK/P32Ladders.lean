import CriticalFK.P32HeightScaling
import CriticalFK.P32HeightRange
import CriticalFK.P32PositiveStable

/-! Ascending and descending Cauchy ladders have half-stable time and height ranges. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32
namespace HeightClock
open MoT.Lev
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
  {ℓ : ℝ≥0 → Ω → ℝ≥0} {𝓕 : Filtration ℝ≥0 mΩ}

lemma height_mono (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    ∀ᵐ ω ∂P, Monotone (path (height X ℓ) ω) := by
  filter_upwards [RecordPath.ae_good hX hm hLaw, hℓ.clock, hℓ.range] with ω hx hc hr s t hst
  have ht : invR (path ℓ ω) t ∈ infSet (path X ω) := hr ▸ subset_closure (mem_range_self t)
  exact neg_le_neg ((hx.mem_iff _).1 ht _ ((MoT.Pf.S02_B6b.strictMono_invR hc).monotone hst))

lemma height_pos (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    ∀ᵐ ω ∂P, 0 < height X ℓ 1 ω := by
  filter_upwards [RecordPath.ae_good hX hm hLaw, hℓ.clock, hℓ.range,
    MoT.Pf.S02_B6b.ae_invR_zero hℓ, CauchyRegularity.ae_falls hX hm hLaw]
    with ω hx hc hr h0 hf
  have hpos : 0 < invR (path ℓ ω) 1 := h0 ▸ MoT.Pf.S02_B6b.strictMono_invR hc zero_lt_one
  obtain ⟨t, ht, hxt⟩ := hf _ hpos
  have hR : invR (path ℓ ω) 1 ∈ infSet (path X ω) := hr ▸ subset_closure (mem_range_self 1)
  exact neg_pos.2 (((hx.mem_iff _).1 hR t ht).trans_lt hxt)

lemma height_stableSub (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    ∃ c : ℝ, 0 < c ∧ IsStableSub (1 / 2) c (height X ℓ) P := by
  refine PositiveStable.exists_stableSub (by norm_num) (height_stable hX hm hLaw hℓ)
    (height_mono hX hm hLaw hℓ) ?_
  intro hz
  obtain ⟨ω, hp, hz⟩ := ((height_pos hX hm hLaw hℓ).and hz).exists
  exact hp.ne' hz

lemma normalize {β c : ℝ} {T : ℝ≥0 → Ω → ℝ} (hc : 0 < c)
    (hT : IsStableSub β c T P) :
    IsStableSub β 1 (fun t ω => T (c.toNNReal⁻¹ * t) ω) P := by
  have hc' : 0 < c.toNNReal := Real.toNNReal_pos.2 hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using CauchyRegularity.levy_rescale hT.toIsLevy 1 (inv_pos.2 hc')
  · filter_upwards [hT.mono] with ω h s t hst
    exact h (mul_le_mul_of_nonneg_left hst zero_le)
  · intro t q hq
    rw [hT.laplace _ q hq]
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hc.le, one_mul]
    field_simp

lemma normalized_range (c : ℝ) (hc : 0 < c) (x : ℝ≥0 → ℝ) :
    range (fun t => x (c.toNNReal⁻¹ * t)) = range x := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self _
  · rintro ⟨t, rfl⟩
    exact ⟨c.toNNReal * t, by dsimp only; rw [inv_mul_cancel_left₀ (Real.toNNReal_pos.2 hc).ne']⟩

end HeightClock
namespace CauchyRecords
open MoT.Lev
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma height_range_law (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a) :
    HasHalfStableRangeLaw P (fun ω => recordHeights (path X ω)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_half_localTime hX hm hLaw hpoint
  obtain ⟨c, hc, hH⟩ := HeightClock.height_stableSub hX hm hLaw hℓ
  have hN := HeightClock.normalize hc hH
  refine ⟨Ω, inferInstance, P, _, inferInstance, hN, ?_⟩
  apply IdentDistrib.symm
  apply IdentDistrib.of_ae_eq (RangeLaw.aemeasurable_rangeCode hN.toIsLevy)
  filter_upwards [RecordPath.ae_good hX hm hLaw, hℓ.range] with ω hx hr
  rw [HeightClock.normalized_range c hc (fun t => HeightClock.height X ℓ t ω), hx.height_range hr]
  rfl

end CauchyRecords

theorem cauchy_ladders {P : Measure PairPath} (hP : IsCauchyPairLaw P)
    (side up : Bool) :
    HasHalfStableRangeLaw P (fun w => recordHeights (oriented up (coordinate side w))) ∧
    HasHalfStableRangeLaw P (fun w =>
      NNReal.toReal '' recordTimes (oriented up (coordinate side w))) := by
  letI := hP.1
  exact ⟨CauchyRecords.height_range_law (CauchyCoordinates.levy_oriented hP side up)
    (CauchyCoordinates.measurable_oriented side up) (CauchyCoordinates.law_oriented hP side up)
    (fun a ha => CauchyCoordinates.oriented_avoids hP side up ha), cauchy_record_times hP side up⟩

#print axioms cauchy_ladders
end CriticalFK.P32
