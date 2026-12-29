import CriticalFK.P472Phys

/-! P472, part 51: **the curves and the exact contacts** (`Q16_curve`, `Q16_exact`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04 S07
open P106 (Gen)

variable {d : S05.MarkedD} {g : Geometry} {h : IGBlueprint.HField}

/-- **Exact contacts**, one good sample. -/
theorem Full4.exact (E : Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) : ExactContacts (cutReadout 2 (d, g)) := fun u w => by
  obtain ⟨F, U, ℓ, P⟩ := E.phys hP
  rw [point_occ, point_occ]; exact P.exact u w

/-- **The boundary of every child is a simple closed curve.** -/
theorem Full4.jordan (E : Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut 2 d g n = some x) : JordanJump (pinchChild 2 d g x) := by
  have S := E.env.smp
  obtain ⟨F, U, ℓ, P⟩ := E.phys hP
  have hoff : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  obtain ⟨a, -, hj, -, -⟩ := S.matched.1 n _ hoff
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 (branchPath (cutReadout 2 (d, g)))).1 _).1 hj
  obtain ⟨ht, hlt⟩ := enum_jump hk
  obtain ⟨m, y, q, hy, y1, hq, hb, hends, hval⟩ := E.child_full ht hlt
  have e1 : quantumClock 2 d g y.time = quantumClock 2 d g x.time := by rw [← S.coe, ← S.coe x.time, y1]; rfl
  obtain rfl := S.one hy hx e1
  obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
  obtain ⟨c1, c2⟩ := E.env.image_ends hx
  have D := E.env.child _ _ hx
  set s := (pinchChild 2 d g y).time with hs
  refine ⟨D.per, (E.env.image_cont hx).continuousOn, c1.trans c2.symm, ?_⟩
  have hB : contourBefore (branchPath (cutReadout 2 (d, g))) a s ∈ Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a s)
    (contourAfter (branchPath (cutReadout 2 (d, g))) a s) := ⟨le_rfl, hlt.le⟩
  have hA : contourAfter (branchPath (cutReadout 2 (d, g))) a s ∈ Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a s)
    (contourAfter (branchPath (cutReadout 2 (d, g))) a s) := ⟨hlt.le, le_rfl⟩
  have close : S09.branchPoint (cutReadout 2 (d, g)) a (contourBefore (branchPath (cutReadout 2 (d, g))) a s) =
      S09.branchPoint (cutReadout 2 (d, g)) a (contourAfter (branchPath (cutReadout 2 (d, g))) a s) := by
    rw [hval _ hB, hval _ hA]
    rcases hends with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1, k2, c1, c2]
  have swap : ∀ u ∈ Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a s) (contourAfter (branchPath (cutReadout 2 (d, g))) a s),
      ∃ u' ∈ Ico (contourBefore (branchPath (cutReadout 2 (d, g))) a s) (contourAfter (branchPath (cutReadout 2 (d, g))) a s),
        S09.branchPoint (cutReadout 2 (d, g)) a u' = S09.branchPoint (cutReadout 2 (d, g)) a u ∧ (u' = u ∨
          (u = contourAfter (branchPath (cutReadout 2 (d, g))) a s ∧ u' = contourBefore (branchPath (cutReadout 2 (d, g))) a s)) := fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · exact ⟨_, ⟨le_rfl, hlt⟩, by rw [e]; exact close, Or.inr ⟨e, rfl⟩⟩
    · exact ⟨u, ⟨hu.1, e⟩, rfl, Or.inl rfl⟩
  intro p hp r hr e
  have hp' : p ∈ Ico 0 y.perimeter := hp
  have hr' : r ∈ Ico 0 y.perimeter := hr
  obtain ⟨u, hu, rfl⟩ := hb.surjOn (Ico_subset_Icc_self hp')
  obtain ⟨w, hw, rfl⟩ := hb.surjOn (Ico_subset_Icc_self hr')
  obtain ⟨u', hu', u1, u2⟩ := swap u hu
  obtain ⟨w', hw', w1, w2⟩ := swap w hw
  have e2 : S09.branchPoint (cutReadout 2 (d, g)) a u' = S09.branchPoint (cutReadout 2 (d, g)) a w' := by
    rw [u1, w1, hval u hu, hval w hw]; exact e
  have e3 := P.simple hk hu' hw' e2
  have bad : ¬ (q (contourBefore (branchPath (cutReadout 2 (d, g))) a s) < y.perimeter ∧ q (contourAfter (branchPath (cutReadout 2 (d, g))) a s) < y.perimeter) := by
    rintro ⟨k1, k2⟩
    rcases hends with ⟨-, k⟩ | ⟨k, -⟩
    · exact k2.ne k
    · exact k1.ne k
  rcases u2 with u2 | ⟨u2, u3⟩ <;> rcases w2 with w2 | ⟨w2, w3⟩
  · rw [← u2, ← w2, e3]
  · refine absurd ⟨?_, ?_⟩ bad
    · rw [← w3, ← e3, u2]; exact hp'.2
    · rw [← w2]; exact hr'.2
  · refine absurd ⟨?_, ?_⟩ bad
    · rw [← u3, e3, w2]; exact hr'.2
    · rw [← u2]; exact hp'.2
  · rw [u2, w2]

/-- **The disks of the jumps**, one good sample. -/
theorem Full4.jumps (E : Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) : JumpGeometry (cutReadout 2 (d, g)) := by
  intro n c hc
  have hc' : (rawCut 2 d g n).map (pinchChild 2 d g) = some c := hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc'
  refine ⟨E.jordan hP hx, fun hp => ?_⟩
  obtain ⟨a, L⟩ := E.env.loop_disk hx hp
  have k1 : incomingPrime d g x ∈ boundaryCircle := (P112.pinch_run E.env.smp.marks E.env.smp.crit.gen.tame E.env.smp.crit.gen.full0 hx).2.2.1
  rw [disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨z, hz, e⟩
  have h1 : (pinchChild 2 d g x).image q ∈ x.chart '' sphere 0 1 := ⟨_, mem_sphere_zero_iff_norm.2 (P91.label_mem _ k1 _), rfl⟩
  rw [L.rim] at h1
  obtain ⟨t, ht, e'⟩ := h1
  have h2 := L.hang.ball t ht
  rw [e', ← e] at h2
  have h3 : ‖z‖ < 1 := h2
  rw [mem_sphere_zero_iff_norm.1 hz] at h3
  exact lt_irrefl _ h3

/-- **Q16, curves.** -/
theorem Q16_curve_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk) (h3 : CriticalFK.S44.Q13_loops)
    (h4 : CriticalFK.S44.Q13_meet) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q17_clock)
    (h7 : CriticalFK.S44.CriticalReadout_measurable) (h8 : CriticalFK.S44.Q17_law) : CriticalFK.S44.Q16_curve := fun ρ hρ => by
  filter_upwards [ae_full4 h1 h2 h3 h4 h5 h6 h7 h8 hρ, h6 ρ hρ] with p ⟨h, g₀, hs, E⟩ hc
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run hs
  have hP := hc.2.1
  dsimp only at hP ⊢
  rw [e] at hP ⊢
  exact ⟨E.env.smp.trunk_simple, E.jumps hP, E.front_end, fun a => ⟨P142.height_continuousOn E.env.smp.corner, E.point_cont a⟩⟩

/-- **Q16, exact contacts.** -/
theorem Q16_exact_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk) (h3 : CriticalFK.S44.Q13_loops)
    (h4 : CriticalFK.S44.Q13_meet) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q17_clock)
    (h7 : CriticalFK.S44.CriticalReadout_measurable) (h8 : CriticalFK.S44.Q17_law) : CriticalFK.S44.Q16_exact := fun ρ hρ => by
  filter_upwards [ae_full4 h1 h2 h3 h4 h5 h6 h7 h8 hρ, h6 ρ hρ] with p ⟨h, g₀, hs, E⟩ hc
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run hs
  have hP := hc.2.1
  rw [e] at hP ⊢
  exact E.exact hP

end CriticalFK.P472
