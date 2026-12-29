import CriticalFK.P464Rim
import CriticalFK.P201Mono

/-! P464, `Q13_grid`, 24: **the geometry of the splitting by the head and its loops**: a cell with a value `≠ 0` reaches the head (`G2.touch`), and all
points outside the cells are on the head or limits of such cells (`G2.cover`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P460
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (shore_not_half)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- The pockets with the constant value `0`. -/
def Cst (j : J1) : Prop := j.1 = none ∧ j.2.1.1 = .left ∧ j.2.2 = 1

/-- The side of the trunk. -/
def sd (j : J1) : Side := match j.1 with
  | none => j.2.1.1
  | some i => i.1.opp

theorem kt_cst {j : J1} (h : Cst j) : p1.Leaf (kt j.1 j.2) := by
  obtain ⟨o, ⟨⟨s, n⟩, k⟩⟩ := j
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : o = none := h1
  have h2 : s = .left := h2
  have h3 : k = 1 := h3
  subst h1; subst h2; subst h3
  exact ⟨rfl, Or.inr rfl⟩

theorem ks_cst {j : J1} (h : Cst j) : ks j.1 j.2 = -lm4 ∧ (kt j.1 j.2).x = lm4 := by
  obtain ⟨o, ⟨⟨s, n⟩, k⟩⟩ := j
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : o = none := h1
  have h2 : s = .left := h2
  have h3 : k = 1 := h3
  subst h1; subst h2; subst h3
  exact ⟨rfl, rfl⟩

theorem kt_ln {j : J1} (h : ¬ Cst j) : Ln (sd j) (kt j.1 j.2) [] := by
  obtain ⟨o, ⟨⟨s, n⟩, k⟩⟩ := j
  rcases o with _ | ⟨a, m⟩
  · rcases s with _ | _
    · have hk : k ≠ 1 := fun hk => h ⟨rfl, rfl, hk⟩
      have e : kt none ((.left, n), k) = ⟨.A1, 0⟩ := by unfold kt; simp only; rw [ite_eq_right hk]
      show Ln .left (kt none ((.left, n), k)) []
      rw [e]; exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inl rfl, rfl⟩
  · rcases a with _ | _
    · exact ⟨Or.inr rfl, rfl⟩
    · exact ⟨Or.inl rfl, rfl⟩

theorem ks_or (j : J1) : ks j.1 j.2 = -lm4 ∨ ks j.1 j.2 = lm4 := by
  obtain ⟨o, ⟨⟨s, n⟩, k⟩⟩ := j
  rcases o with _ | ⟨a, m⟩
  · rcases s with _ | _
    · unfold ks; simp only; split_ifs <;> simp
    · exact Or.inl rfl
  · rcases a with _ | _
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The three values. -/
theorem lab_or {T : ℝ≥0} {x : X2} {q : J2} (h : x ∈ A2 T q) : lab q = -(2 * lm4) ∨ lab q = 0 ∨ lab q = 2 * lm4 := by
  have h1 := (tA_leaf h.2).2
  unfold lab
  have e1 : p1.a = lm4 := rfl
  have e2 : p1.b = lm4 := rfl
  rw [e1, e2] at h1
  rcases h1 with h1 | h1 <;> rcases ks_or q.1 with h2 | h2 <;> rw [h1, h2]
  · left; ring
  · right; left; ring
  · right; left; ring
  · right; right; ring

theorem lab_good {T : ℝ≥0} {x : X2} {q : J2} (h : x ∈ A2 T q) (h0 : lab q ≠ 0) : ¬ Cst q.1 ∧ (tyT p1 (kt q.1.1 q.1.2) q.2).x = ks q.1.1 q.1.2 := by
  constructor
  · intro hc
    have hl := kt_cst hc
    have e := (leaf_tA hl).1 h.2
    obtain ⟨h1, h2⟩ := ks_cst hc
    apply h0; unfold lab
    rw [e, h1]; show (kt q.1.1 q.1.2).x + _ = 0; rw [h2]; ring
  · have h1 := (tA_leaf h.2).2
    unfold lab at h0
    have e1 : p1.a = lm4 := rfl
    have e2 : p1.b = lm4 := rfl
    rw [e1, e2] at h1
    rcases h1 with h1 | h1 <;> rcases ks_or q.1 with h2 | h2 <;> rw [h1, h2] at h0 ⊢
    · exact absurd (by ring) h0
    · exact absurd (by ring) h0

/-- **What is used about the sample.** -/
structure G2 (T : ℝ≥0) (x : X2) : Prop where
  base : rgn (bA T) (bF T) x.1.1 = N4_5K.offTr (sg w1 T x.1.1)
  eg : ∀ o, EG (x.1.2 o)
  tg : ∀ j, ¬ Cst j → TGeo p1 (kt j.1 j.2) (sd j) (x.2 j)

theorem ae_G2 {T : ℝ≥0} (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T) : ∀ᵐ x ∂m2, G2 T x := by
  have h1 : ∀ᵐ c ∂chordal 4 w1, rgn (bA T) (bF T) c = N4_5K.offTr (sg w1 T c) := by
    filter_upwards [hG, ae_nice w1_legal, kw_all w1_legal] with c h1 h2 h3 using base_reg h2.toWhole h1 h3
  filter_upwards [ae_fst2 (ae_fst1 h1), ae_fst2 (ae_snd1 fun _ => ae_EG),
    ae_snd2 (q := fun j ω => ¬ Cst j → TGeo p1 (kt j.1 j.2) (sd j) ω) fun j => (ae_tgeo (kt_vt j.1 j.2)).mono fun _ h _ => h] with x a b c
  exact ⟨a, b, c⟩

/-! ### Translations of the sphere -/

/-- A translation of the sphere. -/
def ta (a : ℝ) : Sph ≃ₜ Sph := (Homeomorph.addRight (a : ℂ)).onePointCongr

theorem ta_pt (a : ℝ) (z : ℂ) : ta a (IGBlueprint.pt z) = IGBlueprint.pt (z + a) := rfl
theorem ta_pole (a : ℝ) : ta a pole = pole := rfl

theorem ta_shore {a : ℝ} {s : Side} (h : 0 ≤ s.sign * a) {z : Sph} (hz : z ∈ shore s) : ta a z ∈ shore s := by
  rcases N5_3Fin.shore_cases hz with rfl | ⟨x, hx, rfl⟩
  · rw [ta_pole]; exact N14_1.pole_mem_closure_ray _
  · have e : ta a (realPt x) = realPt (x + a) := by
      show IGBlueprint.pt ((x : ℂ) + a) = IGBlueprint.pt ((x + a : ℝ) : ℂ)
      push_cast; rfl
    rw [e]
    have h1 : 0 ≤ s.sign * (x + a) := by rw [mul_add]; exact add_nonneg hx h
    rcases h1.eq_or_lt with h2 | h2
    · have h3 : x + a = 0 := by
        rcases mul_eq_zero.1 h2.symm with h4 | h4
        · cases s <;> simp [Side.sign] at h4
        · exact h4
      rw [h3]; exact N14_1.zero_mem_closure_ray _
    · exact subset_closure ⟨_, h2, rfl⟩

theorem coord_shift {f : SphereMap} (hf : Gd f) (a : ℝ) {V' : Set ℂ} (hV : V' ⊆ H) :
    IGBlueprint.pt '' ((localCoord f ∘ fun z => z + (a : ℂ)) '' V') = f '' (ta a '' (IGBlueprint.pt '' V')) := by
  rw [image_image, image_image, image_image]
  refine image_congr fun z hz => ?_
  have h1 : z + (a : ℂ) ∈ H := (wk_shift a).maps (hV hz)
  rw [ta_pt]; exact (hf.coe h1).2.symm

theorem pt_closure {S : Set ℂ} {z : ℂ} (h : IGBlueprint.pt z ∈ closure (IGBlueprint.pt '' S)) : z ∈ closure S := by
  rwa [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]

/-- The limits in a chart with a translation. -/
theorem shift_cl {f : SphereMap} (hf : Gd f) (a : ℝ) {V' : Set ℂ} (hV : V' ⊆ H) {z : Sph} (hz : z ∈ closure (IGBlueprint.pt '' V')) :
    f (ta a z) ∈ closure (IGBlueprint.pt '' ((localCoord f ∘ fun z => z + (a : ℂ)) '' V')) := by
  rw [coord_shift hf a hV]
  have h1 : ta a z ∈ closure (ta a '' (IGBlueprint.pt '' V')) := by rw [← (ta a).image_closure]; exact ⟨z, hz, rfl⟩
  have h2 : closure (ta a '' (IGBlueprint.pt '' V')) ⊆ closure half := closure_mono (by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w + a, (wk_shift a).maps (hV hw), rfl⟩)
  exact (hf.cont.mono h2).image_closure ⟨_, h1, rfl⟩

section
variable {T : ℝ≥0} {x : X2} (hG : G2 T x)
include hG

/-- The final cells, in the pocket, are far. -/
theorem G2.far {q : J2} (hq : x ∈ A2 T q) (h0 : lab q ≠ 0) :
    Far (lF q.1.1 q.1.2 (x.1.2 q.1.1) '' Vw (tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1))) := by
  obtain ⟨hc, -⟩ := lab_good hq h0
  have hln := kt_ln hc
  have hv := kt_vt q.1.1 q.1.2
  obtain ⟨z, ⟨y, hy, hz⟩, hzs⟩ := near_side hln (hG.tg _ hc) hv hq.2
  have hgd := (Ts_ok hv).gd q.2 (x.2 q.1)
  have hz1 : z ∈ closure (IGBlueprint.pt '' Vw (tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1))) := by
    show z ∈ closure (IGBlueprint.pt '' V _)
    rw [closure_V hgd]; exact ⟨y, hy, hz⟩
  have hVH : Vw (tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1)) ⊆ H := hgd.V_sub
  obtain ⟨⟨o, ⟨⟨s, n⟩, k⟩⟩, ν⟩ := q
  rcases o with _ | i
  · have hA : x.1.2 none ∈ eA ((s, n), k) := hq.1.2
    have hok := eA_ok hA
    set a : ℝ := (if k = 0 ∧ s = .left then x0 n (x.1.2 none) else 0 : ℝ) with ha
    have ha0 : 0 ≤ s.sign * a := by
      rcases s with _ | _
      · rw [ha]
        split_ifs with h
        · have hk : k = 0 := h.1
          subst hk
          have h2 : x.1.2 none ∈ (K1 n)ᶜ ∩ (K2 n)ᶜ := by
            have := hA.2; rwa [ite_eq_left rfl] at this
          have h3 := (x0_spec hok h2.1 h2.2).1
          show 0 ≤ (-1 : ℝ) * _
          linarith
        · simp
      · rw [ha, ite_eq_right (fun h => by simp at h)]; simp
    have hgk := kw_gd (w := we) (s, n) (x.1.2 none)
    refine far_of (shift_cl hgk a hVH hz1) fun h' => ?_
    exact shore_not_half (kw_shore hok ⟨_, ta_shore ha0 hzs, rfl⟩) h'
  · have e : lF (some i) ((s, n), k) (x.1.2 (some i)) = fun z => z := rfl
    simp only [e, image_id']
    exact far_of hz1 (shore_not_half hzs)

omit hG in
theorem cel2_eq {T : ℝ≥0} {x : X2} {q : J2} (hq : x ∈ A2 T q) : cel (A2 T) (F2 T) x q =
    bF T q.1.1 x.1.1 '' (lF q.1.1 q.1.2 (x.1.2 q.1.1) '' Vw (tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1))) := by
  rw [cel_of hq]
  show Vw ((bF T q.1.1 x.1.1 ∘ lF q.1.1 q.1.2 (x.1.2 q.1.1)) ∘ tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1)) = _
  rw [Vw_comp, image_comp]

/-- **A cell with a value reaches the head.** -/
theorem G2.touch {q : J2} (hq : x ∈ A2 T q) (h0 : lab q ≠ 0) (hc : IsCompact (closure (cel (A2 T) (F2 T) x q))) (hcH : closure (cel (A2 T) (F2 T) x q) ⊆ H) :
    (closure (cel (A2 T) (F2 T) x q) ∩ (H ∩ (sg w1 T x.1.1).finiteTrace)).Nonempty := by
  have e := cel2_eq hq
  rw [e] at hc hcH ⊢
  have h1 := far_touch (base_cls T) hq.1.1 (S := lF q.1.1 q.1.2 (x.1.2 q.1.1) '' Vw (tF p1 (kt q.1.1 q.1.2) q.2 (x.2 q.1)))
    (image_subset_iff.2 fun z hz => ((line_cut q.1.1).wk q.1.2 _).maps ((Ts_ok (kt_vt q.1.1 q.1.2)).gd q.2 _ |>.V_sub hz)) (hG.far hq h0) hc hcH
  obtain ⟨z, hz, hz2, hz3⟩ := h1
  refine ⟨z, hz, hz2, ?_⟩
  by_contra h'
  exact hz3 (by rw [hG.base]; exact ⟨hz2, h'⟩)

end
end CriticalFK.P464
