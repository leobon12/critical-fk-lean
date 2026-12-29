import CriticalFK.S10StatementsPalm

/-! Consistency checks for the two inclusive repelling thresholds.
These are logical equivalences, not a proof of boundary avoidance. -/

noncomputable section
open MeasureTheory Filter IGBlueprint

namespace CriticalFK.P207
open S10

/-- The paper's physical height gap has the library's κ = 4 normalization. -/
theorem lambda_four_eq_heightGap : lam 4 = heightGap := by
  norm_num [lam, InteractingSLE.sleLambda, heightGap]

/-- Physical upper repulsion is precisely the nonnegative right cumulative
weight, including zero. -/
theorem upper_threshold_iff_weight (c d : ℝ) :
    c + heightGap ≤ d ↔ 0 ≤ (d - c) / heightGap - 1 := by
  rw [sub_nonneg, le_div_iff₀ heightGap_pos]
  constructor <;> intro h <;> linarith

/-- Physical lower repulsion uses the left flank and the same nonnegative
cumulative-weight threshold; it is not a strict inequality. -/
theorem lower_threshold_iff_weight (c d : ℝ) :
    d ≤ c - heightGap ↔ 0 ≤ (c - d) / heightGap - 1 := by
  rw [sub_nonneg, le_div_iff₀ heightGap_pos]
  constructor <;> intro h <;> linarith

/-- The combined statement has exactly the two separately stated thresholds. -/
theorem L6_4_iff_thresholds : L6_4 ↔ L6_4_upper ∧ L6_4_lower := by
  constructor
  · intro h
    constructor
    · intro p q B hB
      filter_upwards [h p q B hB] with x hx
      intro s hs hd
      exact hx s hs (Or.inl hd)
    · intro p q B hB
      filter_upwards [h p q B hB] with x hx
      intro s hs hd
      exact hx s hs (Or.inr hd)
  · rintro ⟨hu, hl⟩ p q B hB
    filter_upwards [hu p q B hB, hl p q B hB] with x hxu hxl
    intro s hs hd
    exact hd.elim (hxu s hs) (hxl s hs)

/-- A first contact is permitted by the threshold statements only in the
strict open interval. In particular neither equality case is discarded. -/
theorem L6_4_iff_contact_interval : L6_4 ↔
    ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
      ∀ᵐ x ∂doubleLaw p q B, ∀ s, ValidPair (initialRecord x) s →
        FirstContact x s →
          x.level - heightGap < x.outer.datum s ∧
            x.outer.datum s < x.level + heightGap := by
  constructor
  · intro h p q B hB
    filter_upwards [h p q B hB] with x hx
    intro s hs hc
    exact ⟨lt_of_not_ge (fun hd => hx s hs (Or.inr hd) hc),
      lt_of_not_ge (fun hd => hx s hs (Or.inl hd) hc)⟩
  · intro h p q B hB
    filter_upwards [h p q B hB] with x hx
    intro s hs hd hc
    obtain ⟨hlo, hhi⟩ := hx s hs hc
    exact hd.elim (not_le_of_gt hhi) (not_le_of_gt hlo)

end CriticalFK.P207
