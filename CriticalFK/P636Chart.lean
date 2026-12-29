import CriticalFK.P642Chart
import IGBlueprint.Lib.N59_2MobiusSphere
import IGBlueprint.Lib.N79_1PosStaCodA

/-! P636, step 2a: two charts of one region which read the same part of its boundary on the same ray differ by a dilation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P636
open IGBlueprint.Lib

/-- A real fractional map which keeps the positive ray is a dilation. -/
theorem ray_fix {a b c d : ℝ} (hdet : 0 < a * d - b * c) (h1 : ∀ x > 0, c * x + d ≠ 0 ∧ 0 < (a * x + b) / (c * x + d))
    (h2 : ∀ y > 0, ∃ x > 0, (a * x + b) / (c * x + d) = y) : b = 0 ∧ c = 0 := by
  have k1 : 0 ≤ c * d := by
    by_contra! h
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : 0 < -d / c := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hc with h' | h'
      · right; exact ⟨by nlinarith, h'⟩
      · left; exact ⟨by nlinarith, h'⟩
    exact (h1 _ this).1 (by field_simp; ring)
  have k2 : 0 ≤ a * b := by
    by_contra! h
    have hc : a ≠ 0 := by rintro rfl; simp at h
    have : 0 < -b / a := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hc with h' | h'
      · right; exact ⟨by nlinarith, h'⟩
      · left; exact ⟨by nlinarith, h'⟩
    have e : a * (-b / a) + b = 0 := by field_simp; ring
    have := (h1 _ this).2
    rw [e, zero_div] at this; exact lt_irrefl _ this
  have k3 : c * a ≤ 0 := by
    by_contra! h
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : 0 < a / c := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hc with h' | h'
      · right; exact ⟨by nlinarith, h'⟩
      · left; exact ⟨by nlinarith, h'⟩
    obtain ⟨x, hx, e⟩ := h2 _ this
    rw [div_eq_div_iff (h1 x hx).1 hc] at e
    nlinarith
  have k4 : d * b ≤ 0 := by
    by_contra! h
    have hc : d ≠ 0 := by rintro rfl; simp at h
    have : 0 < b / d := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hc with h' | h'
      · right; exact ⟨by nlinarith, h'⟩
      · left; exact ⟨by nlinarith, h'⟩
    obtain ⟨x, hx, e⟩ := h2 _ this
    rw [div_eq_div_iff (h1 x hx).1 hc] at e
    nlinarith
  rcases lt_or_ge 0 (a * d) with h | h
  · have ha : a ≠ 0 := by rintro rfl; simp at h
    have hd : d ≠ 0 := by rintro rfl; simp at h
    have e1 : a * d * (c * c) = (c * a) * (c * d) := by ring
    have e2 : a * d * (b * b) = (a * b) * (d * b) := by ring
    constructor
    · by_contra hb
      have : 0 < b * b := mul_self_pos.2 hb
      nlinarith [mul_nonneg k2 (neg_nonneg.2 k4)]
    · by_contra hb
      have : 0 < c * c := mul_self_pos.2 hb
      nlinarith [mul_nonneg k1 (neg_nonneg.2 k3)]
  · exfalso
    have hb : b ≠ 0 := by rintro rfl; linarith
    have h3 := h1 1 one_pos
    simp only [mul_one] at h3
    have h4 : 0 < (a + b) * (c + d) := by
      rcases div_pos_iff.1 h3.2 with h5 | h5
      · exact mul_pos h5.1 h5.2
      · exact mul_pos_of_neg_of_neg h5.1 h5.2
    nlinarith

theorem mem_ray_opp {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ∉ s.opp.ray := fun h' => by
  have h1 : 0 < s.sign * x := h
  have h2 : 0 < s.opp.sign * x := h'
  cases s <;> simp [Side.sign, Side.opp] at h1 h2 <;> linarith

/-- The points of the closed half-plane. -/
theorem half_split (s : Side) {u : Sph} (hu : u ∈ closure half) :
    u ∈ half ∨ u ∈ s.physicalRay ∨ u ∈ s.opp.physicalRay ∨ u = pt 0 ∨ u = pole := by
  rcases N79_1PosSta.half_cases hu with h | h | ⟨x, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rcases lt_trichotomy (s.sign * x) 0 with h | h | h
    · refine Or.inr (Or.inr (Or.inl ⟨x, ?_, rfl⟩))
      show 0 < s.opp.sign * x
      cases s <;> simp [Side.sign, Side.opp] at h ⊢ <;> linarith
    · have : x = 0 := by cases s <;> simpa [Side.sign] using h
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [realPt]))))
    · exact Or.inr (Or.inl ⟨x, h, rfl⟩)

theorem ray_not_half {s : Side} {u : Sph} (h : u ∈ s.physicalRay) : u ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  rintro ⟨z, hz, e⟩
  have : z = (x : ℂ) := OnePoint.coe_injective e
  subst this
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℂ)).im from hz))

theorem ray_mem (s : Side) {u : Sph} (h : u ∈ s.physicalRay) : u ∈ closure half := by
  obtain ⟨x, -, rfl⟩ := h; exact N4_5J.realPt_mem_closure _

theorem mob_real {a b c d : ℝ} (hdet : 0 < a * d - b * c) {x : ℝ} (h : N59_2.mobiusSphere a b c d (realPt x) ≠ pole) :
    c * x + d ≠ 0 ∧ N59_2.mobiusSphere a b c d (realPt x) = realPt ((a * x + b) / (c * x + d)) := by
  by_cases h0 : c * x + d ≠ 0
  · refine ⟨h0, ?_⟩
    have h0' : (c : ℂ) * (x : ℂ) + d ≠ 0 := by exact_mod_cast h0
    show N59_2.mobiusSphere a b c d (pt x) = _
    rw [N59_2.mobiusSphere_pt hdet h0']
    refine congrArg pt ?_
    unfold QuantumZipper.CA.realMobius
    push_cast; ring
  · refine absurd ?_ h
    rw [not_not] at h0
    have hc : c ≠ 0 := by
      rintro rfl
      have : d = 0 := by simpa using h0
      subst this; simp at hdet
    unfold N59_2.mobiusSphere
    rw [ite_eq_right hc]
    simp only [Function.comp_apply]
    have h1 : translate ((d / c : ℝ) : ℂ) (realPt x) = pt 0 := by
      show pt ((x : ℂ) + ((d / c : ℝ) : ℂ)) = pt 0
      have : x + d / c = 0 := by field_simp; linarith
      rw [← Complex.ofReal_add, this, Complex.ofReal_zero]
    rw [h1, N7_1C.exchange_zero]; rfl

/-- Same for a ray on either side. -/
theorem ray_fix_side (s : Side) {a b c d : ℝ} (hdet : 0 < a * d - b * c) (h1 : ∀ x ∈ s.ray, c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) ∈ s.ray)
    (h2 : ∀ y ∈ s.ray, ∃ x ∈ s.ray, (a * x + b) / (c * x + d) = y) : b = 0 ∧ c = 0 := by
  cases s with
  | right =>
    refine ray_fix hdet (fun x hx => ?_) fun y hy => ?_
    · have := h1 x (by simpa [Side.ray, Side.sign] using hx)
      simpa [Side.ray, Side.sign] using this
    · simpa [Side.ray, Side.sign] using h2 y (by simpa [Side.ray, Side.sign] using hy)
  | left =>
    have := ray_fix (a := a) (b := -b) (c := -c) (d := d) (by linarith) (fun x hx => ?_) fun y hy => ?_
    · exact ⟨neg_eq_zero.1 this.1, neg_eq_zero.1 this.2⟩
    · obtain ⟨h3, h4⟩ := h1 (-x) (by simpa [Side.ray, Side.sign] using hx)
      have h4' : (a * -x + b) / (c * -x + d) < 0 := by simpa [Side.ray, Side.sign] using h4
      refine ⟨by contrapose! h3; linarith, ?_⟩
      have : (a * x + -b) / (-c * x + d) = -((a * -x + b) / (c * -x + d)) := by
        rw [← neg_div]; congr 1 <;> ring
      rw [this]; linarith
    · obtain ⟨x, hx, e⟩ := h2 (-y) (by simpa [Side.ray, Side.sign] using hy)
      refine ⟨-x, by simpa [Side.ray, Side.sign] using hx, ?_⟩
      have : (a * -x + -b) / (-c * -x + d) = -((a * x + b) / (c * x + d)) := by
        rw [← neg_div]; congr 1 <;> ring
      rw [this, e, neg_neg]

theorem exists_toPole (x : Sph) : ∃ M : Sph ≃ₜ Sph, M x = pole ∧ ∀ z : ℂ, M (pt z) ≠ pole → SphereRiemann.HoloAt M z := by
  cases x using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl, fun z _ => differentiableAt_id⟩
  | coe o =>
    refine ⟨SphereTopology.toPole o, SphereTopology.toPole_self o, fun z hz => ?_⟩
    have hz0 : z - o ≠ 0 := fun h => hz (by rw [SphereTopology.toPole_apply_pt, h]; exact SphereTopology.toPole_self o ▸ by rw [SphereTopology.toPole_apply_pt, sub_self])
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w - o)⁻¹) z := (differentiableAt_id.sub_const o).inv hz0
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_ne hz0] with w hw
    show value (SphereTopology.toPole o (pt w)) = _
    rw [SphereTopology.toPole_apply_pt, SphereTopology.invert_pt_of_ne (show w - o ≠ 0 from hw)]
    rfl

/-- **Two charts of one region** which send the same boundary points (those of `S`) to the ray `t` differ by a dilation. -/
theorem transition {f g : SphereMap} {U : Region} (hf : Extended f half U) (hg : Extended g half U) {x : Sph} (hx : x ∉ U) {S : Set Sph} (t : Side)
    (h1 : ∀ p ∈ closure half, p ∉ half → (f p ∈ S ↔ p ∈ t.physicalRay)) (h2 : ∀ p ∈ closure half, p ∉ half → (g p ∈ S ↔ p ∈ t.physicalRay)) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ dilation a) (closure half) := by
  obtain ⟨M, hM, hMh⟩ := exists_toPole x
  have hp : pole ∉ M '' U := by
    rintro ⟨y, hy, h⟩
    exact hx (M.injective (h.trans hM.symm) ▸ hy)
  have mk : ∀ {k : SphereMap}, Extended k half U → ChordChart (M ∘ k) (M '' U) (M (k (pt 0))) (M (k pole)) := fun h => ⟨P642.half_post h hMh, rfl, rfl⟩
  have hF := N13_1Fin.cc_conformal hp (mk hf)
  have hG := N13_1Fin.cc_conformal hp (mk hg)
  set θ := Function.invFunOn (localCoord (M ∘ g)) QuantumZipper.H ∘ localCoord (M ∘ f) with hθ
  have hθc : SupercriticalConformalCovariance.IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  obtain ⟨a, b, c, d, hdet, he⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hθc.1 hθc.2
  have key : EqOn ((M ∘ g) ∘ N59_2.mobiusSphere a b c d) (id ∘ (M ∘ f)) (closure half) := by
    refine N59_2.extended_comp_agree (mk hf).1 (mk hg).1 continuous_id hdet ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 < z.im := hz
    rw [Function.comp_apply, N59_2.mobiusSphere_pt hdet (QuantumZipper.CA.realMobius_denom_ne_zero hdet hz), ← he hz,
      N13_1Fin.cc_pt hp (mk hg) (hθc.2.mapsTo hz), Function.comp_apply, N13_1Fin.cc_pt hp (mk hf) hz']
    exact congrArg pt (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key' : ∀ p ∈ closure half, g (N59_2.mobiusSphere a b c d p) = f p := fun p hp => M.injective (key hp)
  have hb := N59_2.mobiusSphere_bijOn_closure hdet
  have hh := N59_2.mobiusSphere_mapsTo_half hdet
  have hn : ∀ p ∈ closure half, (N59_2.mobiusSphere a b c d p ∈ half ↔ p ∈ half) := fun p hp => by
    refine ⟨fun h => ?_, fun h => hh.mapsTo h⟩
    obtain ⟨q, hq, e⟩ := hh.surjOn h
    rwa [← hb.injOn (subset_closure hq) hp e]
  have hr : ∀ p ∈ closure half, p ∉ half → (N59_2.mobiusSphere a b c d p ∈ t.physicalRay ↔ p ∈ t.physicalRay) := fun p hp hp' => by
    rw [← h1 p hp hp', ← h2 _ (hb.mapsTo hp) (fun h => hp' ((hn p hp).1 h)), key' p hp]
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by
    refine ray_fix_side t hdet (fun x hx => ?_) fun y hy => ?_
    · have hm : realPt x ∈ t.physicalRay := ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := (hr _ (ray_mem t hm) (ray_not_half hm)).2 hm
      obtain ⟨h3, h4⟩ := mob_real hdet (x := x) (by rw [← e]; exact OnePoint.coe_ne_infty _)
      refine ⟨h3, ?_⟩
      rw [h4] at e
      have : y = (a * x + b) / (c * x + d) := Complex.ofReal_injective (OnePoint.coe_injective e)
      rwa [← this]
    · have hm : realPt y ∈ t.physicalRay := ⟨y, hy, rfl⟩
      obtain ⟨p, hp, e⟩ := hb.surjOn (ray_mem t hm)
      have hp' : p ∉ half := fun h => ray_not_half hm (e ▸ hh.mapsTo h)
      obtain ⟨x, hx, rfl⟩ := (hr p hp hp').1 (e ▸ hm)
      obtain ⟨h3, h4⟩ := mob_real hdet (x := x) (by rw [e]; exact OnePoint.coe_ne_infty _)
      rw [h4] at e
      exact ⟨x, hx, Complex.ofReal_injective (OnePoint.coe_injective e)⟩
  have had : 0 < a * d := by simpa using hdet
  have hd : d ≠ 0 := by rintro rfl; simp at had
  refine ⟨a / d, ?_, fun p hp => ?_⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos had with h | h
    exacts [div_pos h.1 h.2, div_pos_of_neg_of_neg h.1 h.2]
  · rw [← key' p hp, Function.comp_apply]
    congr 1
    unfold N59_2.mobiusSphere
    rw [ite_eq_left rfl]
    cases p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((a / d : ℝ) : ℂ) * z + ((0 / d : ℝ) : ℂ)) = pt (((a / d : ℝ) : ℂ) * z)
      simp

end CriticalFK.P636
