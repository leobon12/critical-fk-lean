import CriticalFK.P472Contour
import CriticalFK.P149Contacts
import CriticalFK.S44StatementsContacts

/-! P472, part 40: **prescribed contacts have equal images** (`Q16_contact_mixed`, `Q16_contact`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

theorem Smp.target_point (S : Smp h d g) (a : Side) :
    S09.branchPoint (cutReadout 2 (d, g)) a 0 = d.2 ∧
      S09.branchPoint (cutReadout 2 (d, g)) a (contourEnd (branchPath (cutReadout 2 (d, g))) a) = d.2 := by
  have hE := P142.one_lt_end (a := a) S.corner
  constructor
  · unfold S09.branchPoint
    rw [dite_eq_left ⟨le_rfl, by linarith⟩]
    exact P149.cutReadout_target_image 2 (d, g) S.corner _ (Or.inl rfl)
  · unfold S09.branchPoint
    rw [dite_eq_left ⟨by linarith, le_rfl⟩]
    exact P149.cutReadout_target_image 2 (d, g) S.corner _ (Or.inr rfl)

theorem point_occ (b : S07.CriticalBranch) (u : Occurrence (branchPath b)) : occurrenceImage b u = S09.branchPoint b u.val.1 u.val.2 := by
  unfold S09.branchPoint; rw [dite_eq_left u.2]

/-- **Direct links.** -/
theorem Full4.direct (E : Full4 h d g) (hP : ∀ a s t, RecordLink (branchPath (cutReadout 2 (d, g))) a s t → s = t)
    {a : Side} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ contourEnd (branchPath (cutReadout 2 (d, g))) a)
    (e : contourHeight (branchPath (cutReadout 2 (d, g))) a r₁ = contourHeight (branchPath (cutReadout 2 (d, g))) a r₂)
    (hx : ∀ x ∈ Icc r₁ r₂, contourHeight (branchPath (cutReadout 2 (d, g))) a r₁ ≤ contourHeight (branchPath (cutReadout 2 (d, g))) a x) :
    S09.branchPoint (cutReadout 2 (d, g)) a r₁ = S09.branchPoint (cutReadout 2 (d, g)) a r₂ := by
  have S := E.env.smp
  exact all_links S.corner (hP a) S.clock (E.point_cont a) ((S.target_point a).1.trans (S.target_point a).2.symm)
    (fun p hp q hq p0 hpq hqE e hx => E.strict a hp hq p0 hpq hqE e hx) h1 h12 h2 e hx

/-- **Prescribed contacts have equal images**, one good sample. -/
theorem Full4.contact (E : Full4 h d g) (hP : ∀ a s t, RecordLink (branchPath (cutReadout 2 (d, g))) a s t → s = t) :
    ∀ u w : Occurrence (branchPath (cutReadout 2 (d, g))), Contact (branchPath (cutReadout 2 (d, g))) u w →
      occurrenceImage (cutReadout 2 (d, g)) u = occurrenceImage (cutReadout 2 (d, g)) w := by
  have S := E.env.smp
  refine P149.contact_images_of_generators _ ?_ ?_ ?_
  · rintro ⟨⟨a, r⟩, h1, h2⟩ ⟨⟨a', r'⟩, h1', h2'⟩ ⟨e1, e2, e3⟩
    dsimp only at h1 h2 h1' h2' e1 e3
    subst e1
    rw [point_occ, point_occ]
    dsimp only
    rcases le_total r r' with k | k
    · rw [min_eq_left k, max_eq_right k] at e3
      exact E.direct hP h1 k h2' e2 e3
    · rw [min_eq_right k, max_eq_left k] at e3
      refine (E.direct hP h1' k h2 e2.symm fun x hx => ?_).symm
      have := e3 x hx
      rw [e2] at this
      exact this
  · intro t u w hu hw
    rcases eq_or_ne t 0 with rfl | ht
    · have key : ∀ u : Occurrence (branchPath (cutReadout 2 (d, g))), IsTipCopy (branchPath (cutReadout 2 (d, g))) 0 u →
          occurrenceImage (cutReadout 2 (d, g)) u = (cutReadout 2 (d, g)).exploration.geometry.trunk 0 := fun u hu => by
        have hu1 := P149.zero_tip_parameter S.corner u hu
        have h1 : occurrenceImage (cutReadout 2 (d, g)) u = (cutReadout 2 (d, g)).parent.point (toBool u.val.1)
            (contourHeight (branchPath (cutReadout 2 (d, g))) u.val.1 u.val.2) := by unfold occurrenceImage; exact ite_eq_left hu1.le
        rw [h1, hu1, front_height le_rfl, one_mul]
        exact (E.front_end _).symm
      rw [key u hu, key w hw]
    · exact P149.positive_tip_images_equal _ S.corner (pos_iff_ne_zero.2 ht) u w hu hw
  · intro u w hu hw
    rw [P149.cutReadout_target_image 2 (d, g) S.corner u hu, P149.cutReadout_target_image 2 (d, g) S.corner w hw]

/-- **Q16, contacts, random splits.** -/
theorem Q16_contact_mixed_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk) (h3 : CriticalFK.S44.Q13_loops)
    (h4 : CriticalFK.S44.Q13_meet) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q17_clock)
    (h7 : CriticalFK.S44.CriticalReadout_measurable) (h8 : CriticalFK.S44.Q17_law) : CriticalFK.S44.Q16_contact_mixed := fun ρ hρ => by
  filter_upwards [ae_full4 h1 h2 h3 h4 h5 h6 h7 h8 hρ, h6 ρ hρ] with p ⟨h, g₀, hs, E⟩ hc
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run hs
  have hP := hc.2.1.1
  dsimp only at hP ⊢
  rw [e] at hP ⊢
  exact E.contact hP

/-- **Q16, contacts.** -/
theorem Q16_contact_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk) (h3 : CriticalFK.S44.Q13_loops)
    (h4 : CriticalFK.S44.Q13_meet) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q17_clock)
    (h7 : CriticalFK.S44.CriticalReadout_measurable) (h8 : CriticalFK.S44.Q17_law) : CriticalFK.S44.Q16_contact := fun s hs => by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have := Q16_contact_mixed_of h1 h2 h3 h4 h5 h6 h7 h8 _ (splitLaw_dirac hz)
  rwa [cutMix_dirac] at this

end CriticalFK.P472
