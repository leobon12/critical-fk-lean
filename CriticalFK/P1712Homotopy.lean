import CriticalFK.P481Homotopy
import CriticalFK.F01CircleMirror
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze

/-! P1712: a homeomorphism of the sphere which keeps the closed unit disc and has a continuous angle on the unit circle is homotopic to
the identity. One homotopy in the disc; outside the same one after the reflection in the circle. -/
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval Classical
namespace CriticalFK.P1712
open P481 P192 F01

theorem value_continuousOn : ContinuousOn planeValue disc := fun _ hp =>
  (planeValue_continuousAt fun h => infty_disc (h ▸ hp)).continuousWithinAt

/-- The homotopy in the disc. On the circle it turns the point `z` by the angle `t * b z`. -/
theorem disc_homotopy {k : Sph → Sph} (hk : Continuous k) (hm : ∀ p ∈ disc, k p ∈ disc) (b : C(ℂ, ℝ))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → k (OnePoint.some z) = OnePoint.some (z * Complex.exp (b z * Complex.I))) :
    ∃ F : I × Sph → Sph, ContinuousOn F (univ ×ˢ disc) ∧ (∀ p ∈ disc, F (0, p) = p) ∧ (∀ p ∈ disc, F (1, p) = k p) ∧
      ∀ (t : I) (z : ℂ), ‖z‖ = 1 → F (t, OnePoint.some z) = OnePoint.some (z * Complex.exp ((t : ℝ) * b z * Complex.I)) := by
  let h : I × Sph → ℂ := fun q =>
    (1 - ((q.1 : ℝ) : ℂ)) * (planeValue q.2 * Complex.exp ((q.1 : ℝ) * b (planeValue q.2) * Complex.I)) +
      ((q.1 : ℝ) : ℂ) * (planeValue (k q.2) * Complex.exp (-(1 - ((q.1 : ℝ) : ℂ)) * b (planeValue q.2) * Complex.I))
  have ht : Continuous fun q : I × Sph => ((q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hv : ContinuousOn (fun q : I × Sph => planeValue q.2) (univ ×ˢ disc) :=
    value_continuousOn.comp continuousOn_snd fun q hq => hq.2
  have hw : ContinuousOn (fun q : I × Sph => planeValue (k q.2)) (univ ×ˢ disc) :=
    value_continuousOn.comp (hk.comp continuous_snd).continuousOn fun q hq => hm _ hq.2
  have hB : ContinuousOn (fun q : I × Sph => ((b (planeValue q.2) : ℝ) : ℂ)) (univ ×ˢ disc) :=
    (Complex.continuous_ofReal.comp b.continuous).comp_continuousOn hv
  have hc : ContinuousOn h (univ ×ˢ disc) :=
    ((continuousOn_const.sub ht.continuousOn).mul (hv.mul ((ht.continuousOn.mul hB).mul continuousOn_const).cexp)).add
      (ht.continuousOn.mul (hw.mul (((continuousOn_const.sub ht.continuousOn).neg.mul hB).mul continuousOn_const).cexp))
  refine ⟨fun q => OnePoint.some (h q), OnePoint.continuous_coe.comp_continuousOn hc, fun p hp => ?_, fun p hp => ?_, fun t z hz => ?_⟩
  · have e : h (0, p) = planeValue p := by simp [h]
    change OnePoint.some (h (0, p)) = p
    rw [e]; exact coe_planeValue fun h => infty_disc (h ▸ hp)
  · have e : h (1, p) = planeValue (k p) := by simp [h]
    change OnePoint.some (h (1, p)) = k p
    rw [e]; exact coe_planeValue fun h => infty_disc (h ▸ hm p hp)
  · change OnePoint.some (h (t, OnePoint.some z)) = _
    congr 1
    have e1 : planeValue (OnePoint.some z) = z := rfl
    have e2 : planeValue (k (OnePoint.some z)) = z * Complex.exp (b z * Complex.I) := by rw [hb z hz]; rfl
    simp only [h, e1, e2]
    rw [mul_assoc z (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    have e3 : (b z : ℂ) * Complex.I + -(1 - ((t : ℝ) : ℂ)) * b z * Complex.I = (t : ℝ) * b z * Complex.I := by ring
    rw [e3]; ring

theorem mirror_mem (p : Sph) : circleMirror p ∈ disc ↔ p ∉ sphereDisk := by
  have h : circleMirror '' disc = sphereDiskᶜ := circleMirror_closedDisk
  rw [← mem_compl_iff, ← h]
  exact ⟨fun hp => ⟨_, hp, circleMirror_involutive p⟩, by rintro ⟨q, hq, rfl⟩; rwa [circleMirror_involutive q]⟩

theorem some_open (z : ℂ) : (OnePoint.some z : Sph) ∈ sphereDisk ↔ ‖z‖ < 1 := by
  change (OnePoint.some z : Sph) ∈ OnePoint.some '' ball (0:ℂ) 1 ↔ _
  rw [OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff]

/-- A point of the closed disc which is not in the open disc is on the circle. -/
theorem edge {p : Sph} (h : p ∈ disc) (h' : p ∉ sphereDisk) : ∃ z : ℂ, ‖z‖ = 1 ∧ p = OnePoint.some z := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h => h' ((some_open z).2 h)), rfl⟩

/-- **Homotopy criterion**: a continuous angle on the unit circle is enough. -/
theorem homotopic_of_angle (k : Sph ≃ₜ Sph) (hm : ∀ p, k p ∈ disc ↔ p ∈ disc) (b : C(ℂ, ℝ))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → k (OnePoint.some z) = OnePoint.some (z * Complex.exp (b z * Complex.I))) :
    ContinuousMap.Homotopic (ContinuousMap.id Sph) ⟨k, k.continuous⟩ := by
  have hn (z : ℂ) (hz : ‖z‖ = 1) (s : ℝ) : ‖z * Complex.exp (s * Complex.I)‖ = 1 := by
    rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul]
  have fix {z : ℂ} (hz : ‖z‖ = 1) : circleMirror (OnePoint.some z) = OnePoint.some z := circleMirror_fixed hz
  obtain ⟨A, cA, A0, A1, Ac⟩ := disc_homotopy k.continuous (fun p hp => (hm p).2 hp) b hb
  obtain ⟨B, cB, B0, B1, Bc⟩ := disc_homotopy (k := fun p => circleMirror (k (circleMirror p)))
    (circleMirror.continuous.comp (k.continuous.comp circleMirror.continuous)) (fun p hp => by
      rw [mirror_mem]
      have h1 : circleMirror p ∉ sphereDisk := by rw [← mirror_mem, circleMirror_involutive p]; exact hp
      by_cases h2 : circleMirror p ∈ disc
      · obtain ⟨z, hz, e⟩ := edge h2 h1
        rw [e, hb z hz, some_open, hn z hz]; exact lt_irrefl _
      · intro h3
        exact h2 ((hm _).1 ((image_mono ball_subset_closedBall : sphereDisk ⊆ disc) h3))) b (fun z hz => by
      change circleMirror (k (circleMirror (OnePoint.some z))) = _
      rw [fix hz, hb z hz, fix (hn z hz _)])
  let F : I × Sph → Sph := fun q => if q.2 ∈ disc then A q else circleMirror (B (q.1, circleMirror q.2))
  have F1 : EqOn F A (univ ×ˢ disc) := fun q hq => ite_eq_left hq.2
  have F2 : EqOn F (fun q => circleMirror (B (q.1, circleMirror q.2))) (univ ×ˢ sphereDiskᶜ) := by
    rintro ⟨t, p⟩ ⟨-, hp⟩
    by_cases h : p ∈ disc
    · obtain ⟨z, hz, rfl⟩ := edge h hp
      change F (t, OnePoint.some z) = circleMirror (B (t, circleMirror (OnePoint.some z)))
      have e := hn z hz ((t : ℝ) * b z)
      push_cast at e
      rw [F1 ⟨mem_univ _, h⟩, Ac t z hz, fix hz, Bc t z hz, fix e]
    · exact ite_eq_right h
  have hF : Continuous F := by
    have d1 : IsClosed (disc : Set Sph) := ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
    have c1 : ContinuousOn F (univ ×ˢ disc) := cA.congr F1
    have c2 : ContinuousOn F (univ ×ˢ sphereDiskᶜ) :=
      (circleMirror.continuous.comp_continuousOn (cB.comp
        (continuous_fst.prodMk (circleMirror.continuous.comp continuous_snd)).continuousOn
        fun q hq => ⟨mem_univ _, (mirror_mem _).2 hq.2⟩)).congr F2
    have h := c1.union_of_isClosed c2 (isClosed_univ.prod d1) (isClosed_univ.prod sphereDisk_open.isClosed_compl)
    rw [← prod_union, show disc ∪ (sphereDisk : Set Sph)ᶜ = univ from eq_univ_of_forall fun p => by
      by_cases h : p ∈ sphereDisk
      · exact Or.inl ((image_mono ball_subset_closedBall : sphereDisk ⊆ disc) h)
      · exact Or.inr h, univ_prod_univ] at h
    exact continuousOn_univ.1 h
  refine ⟨⟨⟨F, hF⟩, fun p => ?_, fun p => ?_⟩⟩
  · change F (0, p) = p
    by_cases h : p ∈ sphereDisk
    · have h : p ∈ disc := (image_mono ball_subset_closedBall : sphereDisk ⊆ disc) h
      rw [F1 (x := (0, p)) ⟨mem_univ _, h⟩, A0 p h]
    · rw [F2 (x := (0, p)) ⟨mem_univ _, h⟩]
      change circleMirror (B (0, circleMirror p)) = p
      rw [B0 _ ((mirror_mem p).2 h), circleMirror_involutive p]
  · change F (1, p) = k p
    by_cases h : p ∈ sphereDisk
    · have h : p ∈ disc := (image_mono ball_subset_closedBall : sphereDisk ⊆ disc) h
      rw [F1 (x := (1, p)) ⟨mem_univ _, h⟩, A1 p h]
    · rw [F2 (x := (1, p)) ⟨mem_univ _, h⟩]
      change circleMirror (B (1, circleMirror p)) = k p
      rw [B1 _ ((mirror_mem p).2 h), circleMirror_involutive p, circleMirror_involutive (k p)]

end CriticalFK.P1712
#print axioms CriticalFK.P1712.homotopic_of_angle
