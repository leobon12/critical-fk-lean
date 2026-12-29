import CriticalFK.P481Core
import CriticalFK.P481Cap
import CriticalFK.S48StatementsSphere

/-! P481: `S48.BoundaryOrientation`, without hypotheses. -/
noncomputable section
open Set Topology Metric Filter
open scoped Classical unitInterval
namespace CriticalFK.P481
open ST1 S03 P84 P192 S48

theorem ringFlag_eq {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} (h : IsCap (representative J.sample.1) D.2 J.darts)
    (i : Fin (D.1+0)) (s : Bool) : ringFlag J i.val s = some (tf h i s) := by
  have h1 : J.darts.symm (.inr (i, s)) = .inl (tf h i s) := by rw [Equiv.symm_apply_eq]; exact (tf_spec h i s).symm
  unfold ringFlag
  rw [dite_eq_left i.isLt]
  change (match J.darts.symm (.inr (i, s)) with | .inl t => some t | .inr _ => none) = _
  rw [h1]

theorem BoundaryOrientation_of : S48.BoundaryOrientation := by
  intro y hy
  have hx : ‖y.1.2‖ = 1 := mem_sphere_zero_iff_norm.1 hy.1
  obtain ⟨ε, hε, hε4, K, hK, hlab, -⟩ := label_constants hy.2.1 hx
  obtain ⟨l, lc, l0, l1, -, -, hl⟩ := label_clock hy.2.1 hx
  have hln : ∀ t ∈ Icc (0:ℝ) 1, ‖y.label t‖ = 1 := fun t ht => by
    change ‖S04.boundaryLabel y.length y.1.2 t‖ = 1
    rw [hl t ht]; exact P91.circleFrom_mem hx _
  refine ⟨ε, hε, K, fun D F hDK hnear => ?_⟩
  obtain ⟨hcap, i₀, hi, h0⟩ := exact_cap F.exact
  have hk : 0 < D.1 := by omega
  have hk' : (0:ℝ) < D.1 := by exact_mod_cast hk
  have hKk : (1:ℝ) / D.1 ≤ 1 / K :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < K)) (by exact_mod_cast hDK)
  have et : F.cap.anchor = tf hcap i₀ true := tf_eq hcap h0
  have hP : F.place (flagInclusion _ (tf hcap i₀ true) (triangleCorner 2)) = OnePoint.infty := by
    rw [← et]; exact F.outer
  have hT : F.place '' interfaceTrace (representative F.cap.sample.1).1.val (representative F.cap.sample.1).2
      (comp (representative F.cap.sample.1) (tf hcap i₀ true)) = circ := by
    rw [← et]; exact F.seam
  have hb' : (tf hcap i₀ true).2 = false := et ▸ F.exact.1
  obtain ⟨ρ, r0, rl, r1, r2, r3, r4, r5⟩ := exists_disc hcap hi hb' hk
  refine positive_core hcap hb' hk F.place hP hT r0 r1 r2 r3 r4 r5 ?_
  have hcirc : ∀ z, ‖z‖ = 1 → F.place (ρ z) ∈ circ := fun z hz => hT ▸ mem_image_of_mem F.place (r2 z hz)
  have hval : ∀ z, ‖z‖ = 1 → F.place (ρ z) = OnePoint.some (planeValue (F.place (ρ z))) ∧
      ‖planeValue (F.place (ρ z))‖ = 1 := fun z hz => by
    have h1 := hcirc z hz
    have h2 := coe_planeValue (z := F.place (ρ z)) (fun e => infty_disc (circ_disc (e ▸ h1)))
    refine ⟨h2.symm, ?_⟩
    rw [← h2, some_circ] at h1; exact h1
  have hV : ContinuousOn (fun z => planeValue (F.place (ρ z))) (sphere (0:ℂ) 1) := fun z hz => by
    have h1 := hcirc z (mem_sphere_zero_iff_norm.1 hz)
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => F.place (ρ z))
      (planeValue_continuousAt fun e => infty_disc (circ_disc (e ▸ h1)))
      ((F.place.continuous.comp_continuousOn (r0.mono sphere_subset_closedBall)) z hz)
  let c : ℂ := Complex.exp ((3 * Real.pi / (2 * D.1) : ℝ) * Complex.I)
  refine logOn_labels hx (Complex.norm_exp_ofReal_mul_I _ : ‖c‖ = 1) lc l0 l1 hV fun τ hτ => ?_
  have e1 : c * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I) = turnAt D.1 (2 * D.1 * τ) := by
    simp only [c, turnAt]
    rw [← Complex.exp_add]; congr 1
    have : (D.1 : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast; field_simp; ring
  obtain ⟨i, b, x, hq⟩ := hour_surj hk (q := 2 * D.1 * τ) (by have := hτ.1; positivity)
    (mul_le_of_le_one_right (by positivity) hτ.2)
  have e2 : mm D.1 ((i, b), (1, x)) = turnAt D.1 (2 * D.1 * τ) := by
    rw [← hq]; simp [mm]
  have hn : ‖turnAt D.1 (2 * D.1 * τ)‖ = 1 := turnAt_norm _ _
  have e3 := rl ((i, b), (1, x))
  rw [e2] at e3
  rw [e1]
  obtain ⟨v1, v2⟩ := hval _ hn
  have h1 := hnear i.val b _ (ringFlag_eq hcap i b) (pt 1 x)
  change F.place (lift hcap ((i, b), (1, x))) ∈ closedDisc →
    dist (F.place (lift hcap ((i, b), (1, x)))) _ < ε at h1
  rw [← e3] at h1
  have h2 := h1 (circ_disc (hcirc _ hn))
  have hi1 : ((i.val : ℕ) : ℝ) + 1 ≤ D.1 := by exact_mod_cast (show i.val < D.1 from i.isLt)
  have him : ((i.val : ℕ) : ℝ) / D.1 ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hk').2 (by linarith)⟩
  obtain ⟨m1, m2⟩ := hour_mem b x
  have h3 : |((i.val : ℕ) : ℝ) / D.1 - τ| ≤ 1 / K := by
    refine le_trans ?_ hKk
    have e4 : τ = (((i.val : ℕ) : ℝ) + hour b x / 2) / D.1 := by
      rw [eq_div_iff hk'.ne']; linarith
    rw [e4, ← sub_div, abs_div, abs_of_pos hk']
    refine div_le_div_of_nonneg_right ?_ hk'.le
    rw [abs_le]; constructor <;> linarith
  have h4 := hlab _ him _ hτ h3
  rw [v1] at h2
  have h5 := (P191.circle_le_dist v2 (hln _ him)).trans_lt h2
  change ‖y.label (((i.val : ℕ) : ℝ) / D.1) - S04.boundaryLabel y.length y.1.2 τ‖ < ε at h4
  rw [hl τ hτ] at h4
  have h6 := norm_sub_le_norm_sub_add_norm_sub (planeValue (F.place (ρ (turnAt D.1 (2 * D.1 * τ)))))
    (y.label (((i.val : ℕ) : ℝ) / D.1)) (S04.circleFrom y.1.2 (l τ))
  linarith

#print axioms BoundaryOrientation_of
end CriticalFK.P481
