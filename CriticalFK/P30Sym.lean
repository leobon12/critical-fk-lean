import CriticalFK.P30SC5

/-! P30: an automorphism of the disc moves four boundary parts in cyclic pattern to the four arcs of
the symmetric position; the angle is a continuous function of the four corners. -/

noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace CriticalFK.P30

/-- An automorphism of the closed disc, holomorphic inside. -/
structure DiscAut (N : ℂ → ℂ) : Prop where
  cont : ContinuousOn N (closedBall 0 1)
  diff : DifferentiableOn ℂ N (ball 0 1)
  inj : InjOn N (closedBall 0 1)
  ball : N '' ball 0 1 = ball 0 1
  sph : N '' sphere 0 1 = sphere 0 1

theorem discAut_mob {a : ℂ} (ha : ‖a‖ < 1) : DiscAut (mob a) where
  cont := continuousOn_mob ha
  diff := differentiableOn_mob ha
  inj z hz w hw h := by
    rw [← mob_mob ha (z := z) (by simpa using hz), h, mob_mob ha (by simpa using hw)]
  ball := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; simpa using norm_mob_lt ha (by simpa using hz)
    · intro hw
      have ha' : ‖-a‖ < 1 := by simpa using ha
      refine ⟨mob (-a) w, by simpa using norm_mob_lt ha' (by simpa using hw), ?_⟩
      have := mob_mob ha' (z := w) (by simpa using (mem_ball_zero_iff.1 hw).le)
      rwa [neg_neg] at this
  sph := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; simpa using norm_mob_eq ha (by simpa using hz)
    · intro hw
      have ha' : ‖-a‖ < 1 := by simpa using ha
      refine ⟨mob (-a) w, by simpa using norm_mob_eq ha' (by simpa using hw), ?_⟩
      have := mob_mob ha' (z := w) (mem_sphere_zero_iff_norm.1 hw).le
      rwa [neg_neg] at this

theorem discAut_rot {u : ℂ} (hu : ‖u‖ = 1) : DiscAut (fun z => u * z) where
  cont := by fun_prop
  diff := by fun_prop
  inj z _ w _ h := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) h
  ball := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; simpa [hu] using hz
    · intro hw; exact ⟨u⁻¹ * w, by simpa [hu] using hw, mul_inv_cancel_left₀ h0 w⟩
  sph := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; simpa [hu] using hz
    · intro hw; exact ⟨u⁻¹ * w, by simpa [hu] using hw, mul_inv_cancel_left₀ h0 w⟩

theorem DiscAut.closed {N : ℂ → ℂ} (h : DiscAut N) : N '' closedBall 0 1 = closedBall 0 1 := by
  rw [← ball_union_sphere, image_union, h.ball, h.sph]

theorem DiscAut.comp {N M : ℂ → ℂ} (h : DiscAut N) (h' : DiscAut M) :
    DiscAut (fun z => M (N z)) where
  cont := h'.cont.comp h.cont fun z hz => h.closed ▸ mem_image_of_mem N hz
  diff := h'.diff.comp h.diff fun z hz => h.ball ▸ mem_image_of_mem N hz
  inj := h'.inj.comp h.inj fun z hz => h.closed ▸ mem_image_of_mem N hz
  ball := by rw [← image_image M N, h.ball, h'.ball]
  sph := by rw [← image_image M N, h.sph, h'.sph]

variable {S : Fin 4 → Set ℂ} {p : Fin 4 → ℂ}

theorem Sides.sub (h : Sides S p) (i : Fin 4) : S i ⊆ closedBall 0 1 := fun z hz => by
  simp [h.circ i z hz]

theorem Sides.map (h : Sides S p) {N : ℂ → ℂ} (hN : DiscAut N) :
    Sides (fun i => N '' S i) (fun i => N (p i)) where
  closed i := ((((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (h.closed i)
    (h.sub i))).image_of_continuousOn (hN.cont.mono (h.sub i))).isClosed
  conn i := (h.conn i).image _ (hN.cont.mono (h.sub i))
  circ i := by
    rintro _ ⟨z, hz, rfl⟩
    have : N z ∈ sphere (0 : ℂ) 1 := by
      rw [← hN.sph]; exact mem_image_of_mem N (by simp [h.circ i z hz])
    simpa using this
  cover z hz := by
    have : z ∈ N '' sphere (0 : ℂ) 1 := by rw [hN.sph]; simpa using hz
    obtain ⟨w, hw, rfl⟩ := this
    obtain ⟨i, hi⟩ := h.cover w (by simpa using hw)
    exact ⟨i, mem_image_of_mem N hi⟩
  meet i := by
    rw [← hN.inj.image_inter (h.sub _) (h.sub _), h.meet i, image_singleton]
  opp i := by
    rw [← hN.inj.image_inter (h.sub _) (h.sub _), h.opp i, image_empty]

/-- The same parts in the reversed order. -/
theorem Sides.rev (h : Sides S p) : Sides (fun i => S (-i)) (fun i => p (-i - 1)) where
  closed i := h.closed _
  conn i := h.conn _
  circ i := h.circ _
  cover z hz := by obtain ⟨i, hi⟩ := h.cover z hz; exact ⟨-i, by rwa [neg_neg]⟩
  meet i := by
    have := h.meet (-i - 1)
    rw [inter_comm, sub_add_cancel] at this
    have e : -(i + 1) = -i - 1 := neg_add' i 1
    rw [e]; exact this
  opp i := by
    have := h.opp (-i)
    have e : ∀ i : Fin 4, -(i + 2) = -i + 2 := by decide
    rw [e]; exact this

theorem cross_rev (p : Fin 4 → ℂ) : cross (fun i => p (-i - 1)) = cross p := by
  have e0 : (-0 - 1 : Fin 4) = 3 := by decide
  have e1 : (-1 - 1 : Fin 4) = 2 := by decide
  have e2 : (-2 - 1 : Fin 4) = 1 := by decide
  have e3 : (-3 - 1 : Fin 4) = 0 := by decide
  simp only [cross, e0, e1, e2, e3]
  rw [norm_sub_rev (p 3) (p 2), norm_sub_rev (p 1) (p 0), norm_sub_rev (p 3) (p 1),
    norm_sub_rev (p 2) (p 0), mul_comm, mul_comm ‖p 1 - p 3‖]

/-- The arcs as images of intervals. -/
theorem arc_eq (θ : ℝ) (i : Fin 4) : arc θ i = cis '' (![Icc (-θ) θ, Icc θ (Real.pi - θ),
    Icc (Real.pi - θ) (Real.pi + θ), Icc (Real.pi + θ) (2 * Real.pi - θ)] i) := by
  have key : ∀ a b : ℝ, {z | -z ∈ cis '' Icc a b} = cis '' Icc (a + Real.pi) (b + Real.pi) := by
    intro a b; ext z; constructor
    · rintro ⟨t, ht, e⟩
      exact ⟨t + Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [cis_add_pi, e, neg_neg]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, cis_neg_pi t⟩
  fin_cases i
  · rfl
  · rfl
  · show {z | -z ∈ cis '' Icc (-θ) θ} = cis '' Icc (Real.pi - θ) (Real.pi + θ)
    rw [key]; congr 2 <;> ring
  · show {z | -z ∈ cis '' Icc θ (Real.pi - θ)} = cis '' Icc (Real.pi + θ) (2 * Real.pi - θ)
    rw [key]; congr 2 <;> ring

/-- In the symmetric position the parts are the arcs. -/
theorem Sides.eq_arc (h : Sides S p) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (e0 : p 0 = cis θ) (e1 : p 1 = cis (Real.pi - θ)) (e2 : p 2 = cis (Real.pi + θ))
    (e3 : p 3 = cis (-θ)) (i : Fin 4) : S i = arc θ i := by
  have hpi := Real.pi_pos
  have per : ∀ t, cis (t + 2 * Real.pi) = cis t := fun t => by
    rw [show t + 2 * Real.pi = t + Real.pi + Real.pi by ring, cis_add_pi, cis_add_pi, neg_neg]
  have e3' : p 3 = cis (2 * Real.pi - θ) := by rw [e3, ← per (-θ)]; congr 1; ring
  have e0' : p 0 = cis (θ + 2 * Real.pi) := by rw [e0, per]
  have m0 := h.mem 0; have m1 := h.mem 1; have m2 := h.mem 2; have m3 := h.mem 3
  have n0 := h.notMem 0; have n1 := h.notMem 1; have n2 := h.notMem 2; have n3 := h.notMem 3
  have sub : ∀ j, arc θ j ⊆ S j := by
    intro j
    rw [arc_eq]
    fin_cases j
    · rintro _ ⟨t, ht, rfl⟩
      exact arc_subset (h.conn 0) (h.circ 0) (a := -θ) (b := θ) (s := Real.pi - θ) (by linarith)
        (by linarith) (by linarith) (by rw [← e3]; exact m3.2) (by rw [← e0]; exact m0.1)
        (by rw [← e1]; exact n1.2) t ht
    · rintro _ ⟨t, ht, rfl⟩
      exact arc_subset (h.conn 1) (h.circ 1) (a := θ) (b := Real.pi - θ) (s := Real.pi + θ)
        (by linarith) (by linarith) (by linarith) (by rw [← e0]; exact m0.2)
        (by rw [← e1]; exact m1.1) (by rw [← e2]; exact n2.2) t ht
    · rintro _ ⟨t, ht, rfl⟩
      exact arc_subset (h.conn 2) (h.circ 2) (a := Real.pi - θ) (b := Real.pi + θ)
        (s := 2 * Real.pi - θ)
        (by linarith) (by linarith) (by linarith) (by rw [← e1]; exact m1.2)
        (by rw [← e2]; exact m2.1) (by rw [← e3']; exact n3.2) t ht
    · rintro _ ⟨t, ht, rfl⟩
      exact arc_subset (h.conn 3) (h.circ 3) (a := Real.pi + θ) (b := 2 * Real.pi - θ)
        (s := θ + 2 * Real.pi)
        (by linarith) (by linarith) (by linarith) (by rw [← e2]; exact m2.2)
        (by rw [← e3']; exact m3.1) (by rw [← e0']; exact n0.2) t ht
  -- the corners are in the arcs
  have corner : ∀ j, p j ∈ arc θ j ∧ p j ∈ arc θ (j + 1) := by
    intro j
    rw [arc_eq, arc_eq]
    fin_cases j
    · exact ⟨⟨θ, ⟨by linarith, le_rfl⟩, e0.symm⟩, ⟨θ, ⟨le_rfl, by linarith⟩, e0.symm⟩⟩
    · exact ⟨⟨_, ⟨by linarith, le_rfl⟩, e1.symm⟩, ⟨_, ⟨le_rfl, by linarith⟩, e1.symm⟩⟩
    · exact ⟨⟨_, ⟨by linarith, le_rfl⟩, e2.symm⟩, ⟨_, ⟨le_rfl, by linarith⟩, e2.symm⟩⟩
    · exact ⟨⟨_, ⟨by linarith, le_rfl⟩, e3'.symm⟩, ⟨-θ, ⟨le_rfl, by linarith⟩, e3.symm⟩⟩
  refine Subset.antisymm (fun z hz => ?_) (sub i)
  obtain ⟨j, hj⟩ := arc_cover h0 (h.circ i z hz)
  have hj' := sub j hj
  have four : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 := by decide
  rcases four i j with e | e | e | e
  · rwa [e] at hj
  · have : z ∈ S i ∩ S (i + 1) := ⟨hz, by rwa [e] at hj'⟩
    rw [h.meet i, mem_singleton_iff] at this
    rw [this]; exact (corner i).1
  · have : z ∈ S j ∩ S (j + 1) := ⟨hj', by rwa [e] at hz⟩
    rw [h.meet j, mem_singleton_iff] at this
    rw [this, e]; exact (corner j).2
  · have : z ∈ S i ∩ S (i + 2) := ⟨hz, by rwa [e] at hj'⟩
    rw [h.opp i] at this; exact absurd this (notMem_empty z)

/-- The angle of the symmetric position. -/
def ang (p : Fin 4 → ℂ) : ℝ := Real.arccos (Real.sqrt (cross p))

theorem cross_sym {θ : ℝ} {q : Fin 4 → ℂ} (e0 : q 0 = cis θ) (e1 : q 1 = cis (Real.pi - θ))
    (e2 : q 2 = cis (Real.pi + θ)) (e3 : q 3 = cis (-θ)) : cross q = Real.cos θ ^ 2 := by
  have f1 : q 1 = -cis (-θ) := by rw [e1, cis_pi_sub]
  have f2 : q 2 = -cis θ := by rw [e2, add_comm, cis_add_pi]
  have h : cis θ + cis (-θ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [← conj_cis, add_conj, cis_re]
  have k1 : q 0 - q 1 = ((2 * Real.cos θ : ℝ) : ℂ) := by rw [e0, f1, sub_neg_eq_add, h]
  have k2 : q 2 - q 3 = -((2 * Real.cos θ : ℝ) : ℂ) := by rw [f2, e3, ← h]; ring
  have k3 : ‖q 0 - q 2‖ = 2 := by
    rw [e0, f2, sub_neg_eq_add, ← two_mul, norm_mul, norm_cis]; norm_num
  have k4 : ‖q 1 - q 3‖ = 2 := by
    rw [f1, e3, show -cis (-θ) - cis (-θ) = -2 * cis (-θ) by ring, norm_mul, norm_cis]; norm_num
  rw [cross, k1, k2, k3, k4, norm_neg, norm_real, Real.norm_eq_abs, abs_mul_abs_self]; ring

/-- Positive orientation: the four parts go to the four arcs in order. -/
theorem Sides.normal_pos (h : Sides S p) (ha : p 2 = -p 0) (hb : p 3 = -p 1)
    (ho : 0 < (p 1 / p 0).arg) : ∃ N, DiscAut N ∧ 0 < ang p ∧ ang p < Real.pi / 2 ∧
      ∀ i, N '' S i = arc (ang p) i := by
  have n0 := h.norm_eq 0; have n1 := h.norm_eq 1
  have z0 : p 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [n0]; exact one_ne_zero)
  set β := (p 1 / p 0).arg with hβ
  have hq : ‖p 1 / p 0‖ = 1 := by rw [norm_div, n0, n1, div_one]
  have hβ' : β < Real.pi := by
    refine lt_of_le_of_ne (arg_le_pi _) fun e => ?_
    have h1 := cis_arg hq
    rw [← hβ, e] at h1
    have h2 : cis Real.pi = -1 := by have := cis_add_pi 0; rwa [zero_add, cis_zero] at this
    rw [h2, eq_div_iff z0, neg_one_mul, ← ha] at h1
    exact h.ne 2 1 (by decide) h1
  have e10 : p 1 = p 0 * cis β := by rw [cis_arg hq, mul_div_cancel₀ _ z0]
  set θ := (Real.pi - β) / 2 with hθ
  have h0 : 0 < θ := by rw [hθ]; linarith
  have h1 : θ < Real.pi / 2 := by rw [hθ]; linarith
  set u := cis θ / p 0 with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_div, norm_cis, n0, div_one]
  have hN := discAut_rot hun
  have f0 : u * p 0 = cis θ := div_mul_cancel₀ _ z0
  have f1 : u * p 1 = cis (Real.pi - θ) := by
    rw [e10, ← mul_assoc, f0, ← cis_add]; congr 1; rw [hθ]; ring
  have f2 : u * p 2 = cis (Real.pi + θ) := by rw [ha, mul_neg, f0, add_comm, cis_add_pi]
  have f3 : u * p 3 = cis (-θ) := by rw [hb, mul_neg, f1, cis_pi_sub, neg_neg]
  have hc := cross_sym (q := fun i => u * p i) f0 f1 f2 f3
  have hc' : cross (fun i => u * p i) = cross p := by
    simp only [cross, ← mul_sub, norm_mul, hun, one_mul]
  have hang : ang p = θ := by
    rw [ang, ← hc', hc, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1.le⟩),
      Real.arccos_cos h0.le (by linarith)]
  rw [hang]
  exact ⟨_, hN, h0, h1, fun i => (h.map hN).eq_arc h0 h1 f0 f1 f2 f3 i⟩

/-- **Symmetric position.** -/
theorem Sides.normal (h : Sides S p) : ∃ N, DiscAut N ∧ 0 < ang p ∧ ang p < Real.pi / 2 ∧
    ((∀ i, N '' S i = arc (ang p) i) ∨ ∀ i, N '' S (-i) = arc (ang p) i) := by
  obtain ⟨κ, hκ, c1, c2⟩ := h.exists_cross
  obtain ⟨a, ha, hsym⟩ := exists_centre hκ
  have hM := discAut_mob ha
  have hT := h.map hM
  have g1 := hsym _ _ (h.norm_eq 0) (h.norm_eq 2) c1
  have g2 := hsym _ _ (h.norm_eq 1) (h.norm_eq 3) c2
  have hang : ang (fun i => mob a (p i)) = ang p := by
    rw [ang, ang, cross_mob ha h.norm_eq (h.ne 0 2 (by decide)) (h.ne 1 3 (by decide))]
  have n0 : ‖mob a (p 0)‖ = 1 := hT.norm_eq 0
  have n1 : ‖mob a (p 1)‖ = 1 := hT.norm_eq 1
  have z0 : mob a (p 0) ≠ 0 := norm_ne_zero_iff.1 (by rw [n0]; exact one_ne_zero)
  have z1 : mob a (p 1) ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  have hq : ‖mob a (p 1) / mob a (p 0)‖ = 1 := by rw [norm_div, n0, n1, div_one]
  rcases lt_trichotomy (mob a (p 1) / mob a (p 0)).arg 0 with ho | ho | ho
  · have hR := hT.rev
    have e0 : (-0 - 1 : Fin 4) = 3 := by decide
    have e1 : (-1 - 1 : Fin 4) = 2 := by decide
    have e2 : (-2 - 1 : Fin 4) = 1 := by decide
    have e3 : (-3 - 1 : Fin 4) = 0 := by decide
    have hang' : ang (fun i => mob a (p (-i - 1))) = ang p := by
      rw [← hang, ang, ang]; rw [cross_rev (fun i => mob a (p i))]
    obtain ⟨N, hN, h0, h1, hi⟩ := hR.normal_pos (by simp only [e0, e2, g2, neg_neg])
      (by simp only [e1, e3, g1, neg_neg]) (by
        simp only [e0, e1, g1, g2, neg_div_neg_eq]
        have e : mob a (p 0) / mob a (p 1) = (mob a (p 1) / mob a (p 0))⁻¹ := (inv_div _ _).symm
        rw [e, arg_inv, if_neg (by linarith [Real.pi_pos])]; linarith)
    rw [hang'] at h0 h1 hi
    exact ⟨_, hM.comp hN, h0, h1, Or.inr fun i => by rw [← hi i, image_image]⟩
  · exfalso
    have := cis_arg hq
    rw [ho, cis_zero, eq_div_iff z0, one_mul] at this
    exact hT.ne 0 1 (by decide) this
  · obtain ⟨N, hN, h0, h1, hi⟩ := hT.normal_pos g1 g2 ho
    rw [hang] at h0 h1 hi
    exact ⟨_, hM.comp hN, h0, h1, Or.inl fun i => by rw [← hi i, image_image]⟩

end CriticalFK.P30
