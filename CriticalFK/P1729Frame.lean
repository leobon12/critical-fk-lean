import CriticalFK.P1729Sphere
import CriticalFK.P481Orientation
import CriticalFK.P703Assemble

/-! P1729: every filling has a positive frame in which the ring, as a curve in the unit circle, is known: the clock of `P481` turns once. -/
noncomputable section
open Set Topology Metric Filter
open scoped Classical unitInterval
namespace CriticalFK.P1729
open ST1 S03 P84 P192 S48 P481

theorem next_hour {k : ℕ} (j : Fin (k+0)) : mm k ((cyclicNext j, false), ((1:I), (0:I))) = mm k ((j, true), ((1:I), (0:I))) := by
  have hj : j.val < k := j.isLt
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hj).ne'
  simp only [mm, hour, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  change turnAt k (2 * (((j.val + 1) % (k + 0) : ℕ) : ℝ) + ((0:I):ℝ)) = turnAt k (2 * (j.val:ℝ) + (2 - ((0:I):ℝ)))
  rw [show ((0:I):ℝ) = 0 from rfl]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
  · rw [show (j.val + 1) % (k + 0) = 0 from (congrArg (· % k) h).trans (Nat.mod_self k)]
    unfold turnAt
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have h1 : (j.val:ℝ) = k - 1 := by
      have : ((j.val.succ : ℕ) : ℝ) = k := congrArg Nat.cast h
      push_cast at this; linarith
    have e : -(Real.pi * (2 * ((0:ℕ):ℝ) + 0 - 3/2) / k) = -(Real.pi * (2 * (j.val:ℝ) + (2 - 0) - 3/2) / k) + 2 * Real.pi := by
      rw [h1]; field_simp; push_cast; ring
    rw [e]; push_cast; ring
  · rw [show (j.val + 1) % (k + 0) = j.val + 1 from Nat.mod_eq_of_lt h]; congr 1; push_cast; ring

section inj
variable {n : ℕ+} {M : Decorated n} {k : ℕ} {D : Disk k} {g : TutteSide M ≃ RingDart D pointDisk}
variable (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (hb : (tf h i₀ true).2 = false)
include hi hb

/-- Points of the ring have one hour. -/
theorem lift_inj (a a' : Fin (k+0) × Bool) (x y : I) (e : lift h (a, (1, x)) = lift h (a', (1, y))) : mm k (a, (1, x)) = mm k (a', (1, y)) := by
  have h1 := glue_lift M (Q := fun q => ∃ (c : Fin (k+0) × Bool) (z : I), q.1 = tf h c.1 c.2 ∧ q.2 = pt 1 z ∧ mm k (c, (1, z)) = mm k (a, (1, x)))
    (fun u p i hp hq => by
      obtain ⟨⟨j, c⟩, z, rfl, h2, h3⟩ := hq
      dsimp only at h2 hp ⊢
      subst h2
      fin_cases i
      · have hz : z = 1 := by
          have h4 : 1 - 2 * ((1:I):ℝ) * z / 3 - (1 - 2 * ((1:I):ℝ) / 3) = 0 := hp
          apply Subtype.ext
          change (z:ℝ) = 1
          rw [show ((1:I):ℝ) = 1 from rfl] at h4; linarith
        subst hz
        refine ⟨(j, !c), 1, ?_, rfl, ?_⟩
        · have h5 := tf_seam_side h hi j
          rw [ite_eq_left hb] at h5
          cases c
          · change across M.1.val 0 (tf h j false) = tf h j true
            rw [← h5, P70.across_involutive]
          · exact h5
        · rw [← h3]
          cases c <;> simp only [mm, hour, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] <;>
            rw [show ((1:I):ℝ) = 1 from rfl] <;> norm_num
      · have hz : z = 0 := by
          have h4 : 2 * ((1:I):ℝ) * z / 3 = 0 := hp
          apply Subtype.ext
          change (z:ℝ) = 0
          rw [show ((1:I):ℝ) = 1 from rfl] at h4; linarith
        subst hz
        cases c
        · obtain ⟨j', rfl⟩ : ∃ j', cyclicNext j' = j := by
            have hf : Function.Injective (cyclicNext : Fin (k+0) → Fin (k+0)) := fun u v huv => by
              have h6 := (tf_across h u).trans ((congrArg (fun w => tf h w false) huv).trans (tf_across h v).symm)
              have h7 := congrArg (across M.1.val 1) h6
              rw [P70.across_involutive, P70.across_involutive] at h7
              exact (tf_inj h h7).1
            exact (Finite.injective_iff_surjective.1 hf) j
          refine ⟨(j', true), 0, ?_, rfl, ?_⟩
          · change across M.1.val 1 (tf h (cyclicNext j') false) = tf h j' true
            rw [← tf_across, P70.across_involutive]
          · rw [← h3]; exact (next_hour j').symm
        · exact ⟨(cyclicNext j, false), 0, tf_across h j, rfl, by rw [← h3]; exact next_hour j⟩
      · have h4 : 1 - 2 * ((1:I):ℝ) / 3 = 0 := hp
        rw [show ((1:I):ℝ) = 1 from rfl] at h4; norm_num at h4) (Quotient.exact e)
  obtain ⟨c, z, h2, h3, h4⟩ := h1.mp ⟨a, x, rfl, rfl, rfl⟩
  dsimp only at h2 h3
  obtain ⟨h5, h6⟩ := tf_inj h h2
  have h7 : y = z := by
    have h8 := congrArg (fun p : Triangle => p.val.1) h3
    change 2 * ((1:I):ℝ) * y / 3 = 2 * ((1:I):ℝ) * z / 3 at h8
    rw [show ((1:I):ℝ) = 1 from rfl] at h8
    apply Subtype.ext; linarith
  rw [← h4, h7, show a' = c from Prod.ext h5 h6]

end inj

/-- The ring of a capped disk as a curve on the clock, with everything which is used of it. -/
theorem ring_curve {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (hJ : J.Exact) (hk : 0 < D.1) : ∃ ρ : ℂ → Cap J,
    ContinuousOn ρ (closedBall 0 1) ∧ InjOn ρ (sphere 0 1) ∧
    (∀ z, ‖z‖ = 1 → ρ z ∈ interfaceTrace (representative J.sample.1).1.val (representative J.sample.1).2 (capLoop J)) ∧
    (∀ i s t, ringFlag J i s = some t → ∀ p, spot J t p ∈ interfaceTrace (representative J.sample.1).1.val (representative J.sample.1).2 (capLoop J) →
      ∃ x : I, spot J t p = ρ (turnAt D.1 (2 * (i:ℝ) + hour s x))) ∧
    ∀ P : Cap J ≃ₜ ST3.Sphere, P (redPoint J) = OnePoint.infty →
      P '' interfaceTrace (representative J.sample.1).1.val (representative J.sample.1).2 (capLoop J) = circ →
      LogOn (fun z => planeValue (P (ρ z)) * z) (sphere (0:ℂ) 1) → S09.PositivePlacement (capSample J) P := by
  obtain ⟨hcap, i₀, hi, h0⟩ := exact_cap hJ
  have et : J.anchor = tf hcap i₀ true := tf_eq hcap h0
  have hb : (tf hcap i₀ true).2 = false := et ▸ hJ.1
  have hT : capLoop J = comp (representative J.sample.1) (tf hcap i₀ true) := by rw [← et]; rfl
  obtain ⟨ρ, r0, rl, r1, r2, r3, r4, r5⟩ := exists_disc hcap hi hb hk
  have one : ∀ a x, mm D.1 (a, ((1:I), x)) = turnAt D.1 (2 * (a.1.val:ℝ) + hour a.2 x) := fun a x => by simp [mm]
  rw [hT]
  refine ⟨ρ, r0, fun z hz w hw e => ?_, r2, fun i s t ht p hp => ?_, fun P h1 h2 h3 => ?_⟩
  · have hz := mem_sphere_zero_iff_norm.1 hz
    have hw := mem_sphere_zero_iff_norm.1 hw
    obtain ⟨⟨a, r, x⟩, rfl⟩ := mm_surj hk hz.le
    obtain ⟨⟨a', r', x'⟩, rfl⟩ := mm_surj hk hw.le
    rw [mm_norm] at hz hw
    obtain rfl : r = 1 := Subtype.ext hz
    obtain rfl : r' = 1 := Subtype.ext hw
    rw [rl, rl] at e
    exact lift_inj hcap hi hb a a' x x' e
  · have hik : i < D.1 + 0 := by
      by_contra h; unfold ringFlag at ht; rw [dite_eq_right h] at ht; cases ht
    have h1 := ringFlag_eq hcap ⟨i, hik⟩ s
    obtain rfl := Option.some.inj (ht.symm.trans h1)
    obtain ⟨u, hu, r, e⟩ := hp
    have h2 := glue_lift (representative J.sample.1) (Q := fun q => comp _ q.1 = comp _ (tf hcap i₀ true) ∧ P191.OnSegment _ q.1 q.2)
      (fun u p i hp hq => P191.segment_step _ _ u p i hp hq) (Quotient.exact e)
    have h3 := (h2.mpr ⟨hu, P191.onSegment_point _ u r⟩).2
    simp only [P191.OnSegment, ite_eq_left ((tf_occ hcap hi ⟨i, hik⟩ s).2 hb)] at h3
    have p0 : 0 ≤ p.val.1 := p.2.1
    have p1 : p.val.1 + p.val.2 ≤ 1 := p.2.2.2
    refine ⟨⟨3 * p.val.1 / 2, by linarith, by linarith⟩, ?_⟩
    rw [← one (⟨i, hik⟩, s), rl]
    change flagInclusion _ _ _ = flagInclusion _ _ _
    congr 1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.val.1 = 2 * ((1:I):ℝ) * (3 * p.val.1 / 2) / 3
      rw [show ((1:I):ℝ) = 1 from rfl]; ring
    · change p.val.2 = 1 - 2 * ((1:I):ℝ) / 3
      rw [show ((1:I):ℝ) = 1 from rfl, h3]; norm_num
  · exact positive_core hcap hb hk P (by rw [← et]; exact h1) h2 r0 r1 r2 r3 r4 r5 h3

/-- A frame read through the complex conjugation. -/
def mirror {D : S08.Filling} (F : Frame D) : Frame D where
  cap := F.cap
  exact := F.exact
  place := F.place.trans P703.conjSphere
  tour i := ⟨fun s => P703.conjSphere (F.tour i s), P703.conjSphere.continuous.comp (F.tour i).continuous⟩
  tour_spec i := ⟨fun a b e => (F.tour_spec i).1 (P703.conjSphere.injective e), by
    have h := congrArg (fun S => P703.conjSphere '' S) (F.tour_spec i).2
    rw [← range_comp, image_image] at h
    exact h⟩
  seam := by
    have h := congrArg (fun S => P703.conjSphere '' S) F.seam
    rw [image_image] at h
    refine h.trans ?_
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨starRingEnd ℂ w, by rw [mem_sphere_zero_iff_norm, Complex.norm_conj]; exact mem_sphere_zero_iff_norm.1 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨starRingEnd ℂ w, by rw [mem_sphere_zero_iff_norm, Complex.norm_conj]; exact mem_sphere_zero_iff_norm.1 hw, rfl⟩,
        congrArg OnePoint.some (Complex.conj_conj w)⟩
  outer := by
    change P703.conjSphere (F.place (redPoint F.cap)) = _
    rw [F.outer]; rfl

/-- What is used of the ring of a frame: `R` is the ring as a curve on the clock. -/
structure Turned {D : S08.Filling} (F : Frame D) (R : ℂ → ℂ) : Prop where
  cont : ContinuousOn R (sphere 0 1)
  norm : ∀ z ∈ sphere (0:ℂ) 1, ‖R z‖ = 1
  inj : InjOn R (sphere 0 1)
  turn : LogOn (fun z => R z * z) (sphere (0:ℂ) 1)
  read : ∀ i s t, ringFlag F.cap i s = some t → ∀ p, F.place (spot F.cap t p) ∈ circ →
    ∃ x : I, F.place (spot F.cap t p) = OnePoint.some (R (turnAt D.1 (2 * (i:ℝ) + hour s x)))
  positive : S09.PositivePlacement (capSample F.cap) F.place

theorem exists_turned (D : S08.Filling) (hk : 0 < D.1) : ∃ (F : Frame D) (R : ℂ → ℂ), Turned F R := by
  obtain ⟨⟨J, hJ⟩, hall⟩ := CapSphere_of D hk
  obtain ⟨F, rfl, -⟩ := (hall J hJ).2.2.2
  obtain ⟨ρ, r0, r1, r2, r3, r4⟩ := ring_curve F.cap hJ hk
  have base : ∀ P : Cap F.cap ≃ₜ ST3.Sphere, P (redPoint F.cap) = OnePoint.infty →
      P '' interfaceTrace (representative F.cap.sample.1).1.val (representative F.cap.sample.1).2 (capLoop F.cap) = circ →
      ContinuousOn (fun z => planeValue (P (ρ z))) (sphere 0 1) ∧ (∀ z ∈ sphere (0:ℂ) 1, ‖planeValue (P (ρ z))‖ = 1 ∧
        P (ρ z) = OnePoint.some (planeValue (P (ρ z)))) := fun P h1 h2 => by
    have hc : ∀ z ∈ sphere (0:ℂ) 1, P (ρ z) ∈ circ := fun z hz => h2 ▸ mem_image_of_mem P (r2 z (mem_sphere_zero_iff_norm.1 hz))
    have hn : ∀ z ∈ sphere (0:ℂ) 1, P (ρ z) ≠ OnePoint.infty := fun z hz e => infty_disc (circ_disc (e ▸ hc z hz))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact ContinuousAt.comp_continuousWithinAt (f := fun z => P (ρ z)) (planeValue_continuousAt (hn z hz))
        ((P.continuous.comp_continuousOn (r0.mono sphere_subset_closedBall)) z hz)
    · have h3 := coe_planeValue (hn z hz)
      have h4 := hc z hz
      rw [← h3, some_circ] at h4
      exact ⟨h4, h3.symm⟩
  have make : ∀ P : Cap F.cap ≃ₜ ST3.Sphere, P (redPoint F.cap) = OnePoint.infty →
      P '' interfaceTrace (representative F.cap.sample.1).1.val (representative F.cap.sample.1).2 (capLoop F.cap) = circ →
      LogOn (fun z => planeValue (P (ρ z)) * z) (sphere (0:ℂ) 1) →
      InjOn (fun z => planeValue (P (ρ z))) (sphere 0 1) ∧
      (∀ i s t, ringFlag F.cap i s = some t → ∀ p, P (spot F.cap t p) ∈ circ →
        ∃ x : I, P (spot F.cap t p) = OnePoint.some (planeValue (P (ρ (turnAt D.1 (2 * (i:ℝ) + hour s x)))))) ∧
      S09.PositivePlacement (capSample F.cap) P := fun P h1 h2 h3 => by
    obtain ⟨b1, b2⟩ := base P h1 h2
    refine ⟨fun z hz w hw e => r1 hz hw (P.injective ?_), fun i s t ht p hp => ?_, r4 P h1 h2 h3⟩
    · rw [(b2 z hz).2, (b2 w hw).2]; exact congrArg OnePoint.some e
    · rw [← h2, P.injective.mem_set_image] at hp
      obtain ⟨x, hx⟩ := r3 i s t ht p hp
      exact ⟨x, by rw [hx]; exact (b2 _ (mem_sphere_zero_iff_norm.2 (turnAt_norm _ _))).2⟩
  obtain ⟨b1, b2⟩ := base F.place F.outer F.seam
  have hinj : InjOn (fun z => planeValue (F.place (ρ z))) (sphere 0 1) := fun z hz w hw e => r1 hz hw (F.place.injective (by
    rw [(b2 z hz).2, (b2 w hw).2]; exact congrArg OnePoint.some e))
  rcases circle_turn b1 (fun z hz => (b2 z hz).1) hinj with h | h
  · obtain ⟨m1, m2, m3⟩ := make F.place F.outer F.seam h
    exact ⟨F, _, b1, fun z hz => (b2 z hz).1, m1, h, m2, m3⟩
  · obtain ⟨c1, c2⟩ := base (mirror F).place (mirror F).outer (mirror F).seam
    have h' : LogOn (fun z => planeValue ((mirror F).place (ρ z)) * z) (sphere (0:ℂ) 1) := h.congr fun z hz => by
      have : (mirror F).place (ρ z) = P703.conjSphere (F.place (ρ z)) := rfl
      rw [this, (b2 z hz).2]; rfl
    obtain ⟨m1, m2, m3⟩ := make (mirror F).place (mirror F).outer (mirror F).seam h'
    exact ⟨mirror F, _, c1, fun z hz => (c2 z hz).1, m1, h', m2, m3⟩
end CriticalFK.P1729
#print axioms CriticalFK.P1729.exists_turned
