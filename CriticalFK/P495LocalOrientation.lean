import CriticalFK.P495Homotopy

/-! P495: local orientation determines the sphere homotopy class. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P495
open ST3 IGBlueprint.Lib.SphereTopology

theorem segment_ne_zero {w v : ℂ} (h : ‖w - v‖ < ‖v‖) (t : I) :
    (1 - (t : ℂ)) * w + (t : ℂ) * v ≠ 0 := by
  have ht : ‖1 - (t : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 t.2.2)]
    linarith [t.2.1]
  have hd : ‖((1 - (t : ℂ)) * w + (t : ℂ) * v) - v‖ < ‖v‖ := by
    rw [show ((1 - (t : ℂ)) * w + (t : ℂ) * v) - v =
      (1 - (t : ℂ)) * (w - v) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_lt (by simpa using h)
  intro he
  exact (lt_irrefl ‖v‖) (by simpa only [he, zero_sub, norm_neg] using hd)

/-- A homeomorphism and a complex linear model have the same homotopy class if
their expressions in one target chart are relatively close near the origin. -/
theorem homotopic_of_local_linear (f g N : Sphere ≃ₜ Sphere) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 r))
    (hw0 : w 0 = 0)
    (hfw : ∀ z ∈ closedBall (0 : ℂ) r, N (f (OnePoint.some z)) = OnePoint.some (w z))
    (hgw : ∀ z : ℂ, N (g (OnePoint.some z)) = OnePoint.some (a * z))
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ‖w z - a * z‖ < ‖a * z‖) :
    ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨g, g.continuous⟩ := by
  let A : Set Sphere := OnePoint.some '' closedBall (0 : ℂ) r
  have hA : IsClosed A := ((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed
  have hi0 : (OnePoint.some (0 : ℂ) : Sphere) ∈ interior A :=
    (interior_maximal (image_mono ball_subset_closedBall)
      (OnePoint.isOpenMap_coe _ isOpen_ball)) ⟨0, mem_ball_self hr, rfl⟩
  have ho0 : (OnePoint.some (0 : ℂ) : Sphere) ∉ closure Aᶜ := by
    rw [closure_compl]; exact fun h => h hi0
  have hz0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hf0 : N (f (OnePoint.some 0)) = OnePoint.some (0 : ℂ) := by rw [hfw 0 hz0, hw0]
  have hg0 : N (g (OnePoint.some 0)) = OnePoint.some (0 : ℂ) := by rw [hgw]; simp
  let E := N.trans (toPole 0)
  have hE {z : Sphere} : E z = OnePoint.infty ↔ N z = OnePoint.some (0 : ℂ) := by
    change toPole 0 (N z) = OnePoint.infty ↔ _
    have hx : toPole 0 (OnePoint.some (0 : ℂ)) = (OnePoint.infty : Sphere) := toPole_self 0
    rw [← hx, (toPole 0).injective.eq_iff]
  have hfin (z : Sphere) (hz : z ∈ A) : z ≠ OnePoint.infty := by
    obtain ⟨u, -, rfl⟩ := hz; exact OnePoint.coe_ne_infty u
  have hmem (z : Sphere) (hz : z ∈ A) : P192.planeValue z ∈ closedBall (0 : ℂ) r := by
    obtain ⟨u, hu, rfl⟩ := hz; exact hu
  let K : I × Sphere → Sphere := fun q => N.symm (OnePoint.some
    ((1 - (q.1 : ℂ)) * w (P192.planeValue q.2) + (q.1 : ℂ) * (a * P192.planeValue q.2)))
  have hp : ContinuousOn (fun q : I × Sphere => P192.planeValue q.2) (Prod.snd ⁻¹' A) :=
    fun q hq => (P192.planeValue_continuousAt (hfin q.2 hq)).comp_continuousWithinAt
      (f := Prod.snd) continuous_snd.continuousWithinAt
  have hc : Continuous (fun q : I × Sphere => (q.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hK : ContinuousOn K (Prod.snd ⁻¹' A) :=
    N.symm.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn
      (((continuousOn_const.sub hc.continuousOn).mul
        (hw.comp hp fun q hq => hmem q.2 hq)).add
          (hc.continuousOn.mul (continuousOn_const.mul hp))))
  have hK0 (z : Sphere) (hz : z ∈ A) : K (0, z) = f z := by
    obtain ⟨u, hu, rfl⟩ := hz
    change N.symm (OnePoint.some ((1 - (0 : ℂ)) * w u + 0 * (a * u))) = _
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [← hfw u hu, N.symm_apply_apply]
  have hK1 (z : Sphere) (hz : z ∈ A) : K (1, z) = g z := by
    obtain ⟨u, hu, rfl⟩ := hz
    change N.symm (OnePoint.some ((1 - (1 : ℂ)) * w u + 1 * (a * u))) = _
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [← hgw u, N.symm_apply_apply]
  refine homotopic_of_local hA ⟨f, f.continuous⟩ ⟨g, g.continuous⟩ E K hK hK0 hK1 ?_ ?_ ?_
  · intro z hz he
    have he' : z = OnePoint.some 0 := f.injective (N.injective ((hE.1 he).trans hf0.symm))
    exact ho0 (he' ▸ hz)
  · intro z hz he
    have he' : z = OnePoint.some 0 := g.injective (N.injective ((hE.1 he).trans hg0.symm))
    exact ho0 (he' ▸ hz)
  · intro t z hz he
    obtain ⟨u, hu, rfl⟩ := hA.frontier_subset hz
    have hu0 : u ≠ 0 := fun he => hz.2 (he ▸ hi0)
    have he' := hE.1 he
    change N (N.symm (OnePoint.some ((1 - (t : ℂ)) * w u + (t : ℂ) * (a * u)))) =
      OnePoint.some (0 : ℂ) at he'
    rw [N.apply_symm_apply] at he'
    exact segment_ne_zero (hne u hu hu0) t (OnePoint.coe_injective he')

theorem homotopic_of_local_derivative (f g N : Sphere ≃ₜ Sphere) {a : ℂ}
    (ha : a ≠ 0) (h0 : N (f (OnePoint.some 0)) = OnePoint.some (0 : ℂ))
    (hd : HasDerivAt (fun z : ℂ => P192.planeValue (N (f (OnePoint.some z)))) a 0)
    (hgw : ∀ z : ℂ, N (g (OnePoint.some z)) = OnePoint.some (a * z)) :
    ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨g, g.continuous⟩ := by
  let w : ℂ → ℂ := fun z => P192.planeValue (N (f (OnePoint.some z)))
  have hw0 : w 0 = 0 := by dsimp [w]; rw [h0]; rfl
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖w z - a * z‖ ≤ (‖a‖ / 2) * ‖z‖ := by
    have hd' : HasDerivAt w a 0 := hd
    simpa only [sub_zero, hw0, smul_eq_mul, mul_comm] using hd'.isLittleO.bound (half_pos ha')
  have hc : Continuous (fun z : ℂ => N (f (OnePoint.some z))) :=
    N.continuous.comp (f.continuous.comp OnePoint.continuous_coe)
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), N (f (OnePoint.some z)) ≠ OnePoint.infty :=
    hc.continuousAt.eventually_ne (by rw [h0]; exact OnePoint.coe_ne_infty 0)
  obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhds_iff.1 (hb.and hf)
  have hδz (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (δ / 2)) :
      ‖w z - a * z‖ ≤ (‖a‖ / 2) * ‖z‖ ∧ N (f (OnePoint.some z)) ≠ OnePoint.infty := by
    apply hδp
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hz
    linarith
  have hw : ContinuousOn w (closedBall 0 (δ / 2)) := fun z hz =>
    (P192.planeValue_continuousAt (hδz z hz).2).comp_continuousWithinAt
      (f := fun z : ℂ => N (f (OnePoint.some z))) hc.continuousWithinAt
  refine homotopic_of_local_linear f g N (half_pos hδ) hw hw0
    (fun z hz => (P192.coe_planeValue (hδz z hz).2).symm) hgw ?_
  intro z hz hz0
  have hz' := norm_pos_iff.2 hz0
  rw [norm_mul]
  exact (hδz z hz).1.trans_lt (by nlinarith [mul_pos ha' hz'])

#print axioms homotopic_of_local_derivative
end CriticalFK.P495
