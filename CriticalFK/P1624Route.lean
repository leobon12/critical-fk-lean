import CriticalFK.P1624Defs

/-! P1624: two routes with the same order, signs and sides and with perimeters in the ratio t differ by the change of
units `convertPath t`; their lifetimes have the ratio t. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1624
open I01 P701

theorem signed_div (P : Prop) (p t : ℝ) : signed P (p / t) = t⁻¹ * signed P p := by
  unfold signed; split_ifs <;> ring

theorem tendsto_scale {t : ℝ} (ht : 0 < t) : Tendsto (fun ε : ℝ => t * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ε : ℝ => t * ε) (𝓝 0) (𝓝 (t * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos ht hε

section
variable {C : ℝ} {own : Set ℕ} {pos pos' : ℕ → Prop} {p p' : ℕ → ℝ} {ζ ζ' : ℝ≥0} {γ γ' : S12.SidePath}
  {τ τ' : ℕ → ℝ≥0} {σ σ' : ℕ → Fin 2} {t : ℝ}

theorem time_convert (ht : 0 < t) (h : IsRoute C own pos p ζ γ τ σ) (h' : IsRoute C own pos' p' ζ' γ' τ' σ')
    (hpos : ∀ k ∈ own, (pos' k ↔ pos k)) (hp : ∀ k ∈ own, p' k = p k / t) (ho : SameOrder own τ σ τ' σ')
    (k : ℕ) (hk : k ∈ own) : (τ' k : ℝ) = t⁻¹ * τ k := by
  have h1 := ((h.clock k hk).comp (tendsto_scale ht)).const_mul t⁻¹
  refine tendsto_nhds_unique (h'.clock k hk) (h1.congr fun ε => ?_)
  have hs : {l | l ∈ own ∧ pos' l ∧ τ' l ≤ τ' k ∧ ε < p' l} = {l | l ∈ own ∧ pos l ∧ τ l ≤ τ k ∧ t * ε < p l} := by
    ext l
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hl => ?_
    rw [hpos l hl, (ho k hk).2 l hl, hp l hl, lt_div_iff₀ ht, mul_comm ε t]
  simp only [Function.comp, hs]
  field_simp

theorem jump_convert (ht : 0 < t) (h : IsRoute C own pos p ζ γ τ σ) (h' : IsRoute C own pos' p' ζ' γ' τ' σ')
    (hpos : ∀ k ∈ own, (pos' k ↔ pos k)) (hp : ∀ k ∈ own, p' k = p k / t) (ho : SameOrder own τ σ τ' σ')
    (h0 : γ' 0 = t⁻¹ • γ 0) (k : ℕ) (hk : k ∈ own) : γ' (τ' k) = t⁻¹ • γ (τ k) := by
  have h1 := ((h.sum k hk).comp (tendsto_scale ht)).const_smul t⁻¹
  have h2 := tendsto_nhds_unique (h'.sum k hk) (h1.congr fun ε => ?_)
  · rw [h0, smul_sub, sub_left_inj] at h2
    exact h2
  have hs : {l | l ∈ own ∧ τ' l ≤ τ' k ∧ ε < p' l} = {l | l ∈ own ∧ τ l ≤ τ k ∧ t * ε < p l} := by
    ext l
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hl => ?_
    rw [(ho k hk).2 l hl, hp l hl, lt_div_iff₀ ht, mul_comm ε t]
  simp only [Function.comp]
  rw [hs, smul_finsum]
  refine finsum_congr fun l => ?_
  rw [smul_finsum]
  refine finsum_congr_Prop rfl fun hl => ?_
  rw [(ho l hl.1).1, hp l hl.1, signed_div]
  have : signed (pos' l) (p l) = signed (pos l) (p l) := by simp only [signed, hpos l hl.1]
  rw [this]
  ext i
  by_cases hi : i = σ l <;> simp [hi]

theorem life_le (h : IsRoute C own pos p ζ γ τ σ) (h' : IsRoute C own pos' p' ζ' γ' τ' σ')
    (hτ : ∀ k ∈ own, τ k = t.toNNReal * τ' k) : ζ ≤ t.toNNReal * ζ' := by
  by_contra hc
  obtain ⟨k, hk, h1, -⟩ := h.dense _ (not_le.1 hc) _ (not_le.1 hc)
  rw [hτ k hk] at h1
  exact absurd (h'.inside k hk).2 (not_lt.2 (le_of_lt (lt_of_mul_lt_mul_left' h1)))

theorem route_convert (ht : 0 < t) (h : IsRoute C own pos p ζ γ τ σ) (h' : IsRoute C own pos' p' ζ' γ' τ' σ')
    (hpos : ∀ k ∈ own, (pos' k ↔ pos k)) (hp : ∀ k ∈ own, p' k = p k / t) (ho : SameOrder own τ σ τ' σ')
    (h0 : γ' 0 = t⁻¹ • γ 0) : (ζ : ℝ) = t * ζ' ∧ γ' = convertPath t γ := by
  have hT : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  have hτ : ∀ k ∈ own, τ k = t.toNNReal * τ' k := fun k hk => by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ ht.le, time_convert ht h h' hpos hp ho k hk]
    field_simp
  have hζ : ζ = t.toNNReal * ζ' := by
    refine le_antisymm (life_le h h' hτ) ?_
    by_contra hc
    have hc' : t.toNNReal⁻¹ * ζ < ζ' := by
      rw [inv_mul_lt_iff₀ hT]; exact not_le.1 hc
    obtain ⟨k, hk, h1, -⟩ := h'.dense _ hc' _ hc'
    rw [inv_mul_lt_iff₀ hT, ← hτ k hk] at h1
    exact absurd (h.inside k hk).2 (not_lt.2 h1.le)
  refine ⟨by rw [hζ, NNReal.coe_mul, Real.coe_toNNReal _ ht.le], ?_⟩
  set η := convertPath t γ with hη
  have hηa : ∀ s, η s = t⁻¹ • γ (t.toNNReal * s) := P597.convertPath_apply t ht γ
  have hk : ∀ k ∈ own, γ' (τ' k) = η (τ' k) := fun k hk => by
    rw [hηa, ← hτ k hk, jump_convert ht h h' hpos hp ho h0 k hk]
  -- before the end: times of jumps accumulate from the right
  have hlt : ∀ s < ζ', γ' s = η s := fun s hs => by
    have hf : ∃ᶠ u in 𝓝[>] s, γ' u = η u := by
      rw [(nhdsGT_basis_of_exists_gt ⟨ζ', hs⟩).frequently_iff]
      intro e he
      obtain ⟨k, hk', h1, h2⟩ := h'.dense s hs e he
      exact ⟨τ' k, ⟨h1, h2⟩, hk k hk'⟩
    exact tendsto_nhds_unique_of_frequently_eq (γ'.cadlag.isRightContinuous s) (η.cadlag.isRightContinuous s) hf
  have hend : γ' ζ' = η ζ' := by
    rcases eq_zero_or_pos ζ' with hz | hz
    · rw [hz, hηa, mul_zero, h0]
    have hz' : 0 < ζ := by rw [hζ]; exact mul_pos hT hz
    have : (𝓝[<] ζ').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hz⟩
    refine tendsto_nhds_unique (h'.closes hz) ?_
    have h1 : Tendsto (fun s => t.toNNReal * s) (𝓝[<] ζ') (𝓝[<] ζ) := by
      rw [hζ]
      refine (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin fun s hs => ?_
      exact mul_lt_mul_of_pos_left hs hT
    have h2 := ((h.closes hz').comp h1).const_smul t⁻¹
    rw [hηa, ← hζ]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hlt s hs, hηa]; rfl
  apply GMCTilings.CadlagPath.ext
  funext s
  rcases lt_or_ge s ζ' with hs | hs
  · exact hlt s hs
  · rw [h'.stops s hs, hend, hηa, hηa, ← hζ, h.stops (t.toNNReal * s) (by rw [hζ]; gcongr)]

end
end CriticalFK.P1624
