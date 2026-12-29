import CriticalFK.P472Carrier

/-! P472, part 45: the carrier map is continuous on the closed skeleton. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace CriticalFK.P472
open S07
open P144 (RadiusBounds flp plc model)

variable {v : CornerPath} {β : Side → ℝ → ℂ} {T : ℝ≥0 → ℂ} {F : ℕ → ℂ → ℂ} {U : ℕ → Set ℂ} {ℓ : ℕ → ℝ → ℂ} {R : ℕ → ℝ}

/-- The coordinate of a point of a disk. -/
def dc (hv : CornerRegular v) (h : RadiusBounds v R) (n : ℕ) (z : ℂ) : ℂ := (z - tangentCenter v (model hv h) n) / ((R n / 2 : ℝ) : ℂ)

theorem dc_cont (hv : CornerRegular v) (h : RadiusBounds v R) (n : ℕ) : Continuous (dc hv h n) := (continuous_id.sub continuous_const).div_const _

theorem disk_eq (hv : CornerRegular v) (h : RadiusBounds v R) {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) :
    tangentDisk v (model hv h) n = closedBall (tangentCenter v (model hv h) n) (R n / 2) := by
  unfold tangentDisk; rw [ite_eq_left (by rw [hn]; rfl)]; rfl

theorem dc_norm (hv : CornerRegular v) (h : RadiusBounds v R) {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) (z : ℂ) :
    ‖dc hv h n z‖ = dist z (tangentCenter v (model hv h) n) / (R n / 2) := by
  have hR : 0 < R n / 2 := half_pos (h n _ hn).1
  unfold dc
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, dist_eq_norm]

theorem dc_mem (hv : CornerRegular v) (h : RadiusBounds v R) {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) (z : ℂ) :
    ‖dc hv h n z‖ ≤ 1 ↔ z ∈ tangentDisk v (model hv h) n := by
  rw [dc_norm hv h hn, disk_eq hv h hn, mem_closedBall, div_le_one (half_pos (h n _ hn).1)]

theorem dc_int (hv : CornerRegular v) (h : RadiusBounds v R) {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) (z : ℂ) :
    ‖dc hv h n z‖ < 1 ↔ z ∈ interior (tangentDisk v (model hv h) n) := by
  rw [dc_norm hv h hn, disk_eq hv h hn, interior_closedBall _ (half_pos (h n _ hn).1).ne', mem_ball, div_lt_one (half_pos (h n _ hn).1)]

theorem dc_inj (hv : CornerRegular v) (h : RadiusBounds v R) {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) :
    Function.Injective (dc hv h n) := fun z w e => by
  have hR' : ((R n / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos (h n _ hn).1).ne'
  exact sub_left_inj.1 ((div_left_inj' hR').1 e)

theorem disk_some {hv : CornerRegular v} {h : RadiusBounds v R} {n : ℕ} {z : ℂ} (hz : z ∈ tangentDisk v (model hv h) n) :
    ∃ j, jumpEnumeration v n = some j := by
  unfold tangentDisk at hz
  split_ifs at hz with k
  · exact Option.isSome_iff_exists.1 k
  · exact absurd hz (notMem_empty z)

/-- The time of a point of the diameter. -/
def tt (v : CornerPath) (z : ℂ) : ℝ≥0 := ((z.re + 1) / 2 * v.1.toReal).toNNReal

theorem tt_diam (hv : CornerRegular v) (t : ℝ≥0) : tt v (diameterPoint v t) = t := by
  have h1 : v.1.toReal ≠ 0 := (ENNReal.toReal_pos hv.1.ne' hv.2.1.ne).ne'
  have h2 : (diameterPoint v t).re = 2 * (t : ℝ) / v.1.toReal - 1 := by unfold diameterPoint; exact Complex.ofReal_re _
  unfold tt
  rw [h2, show (2 * (t : ℝ) / v.1.toReal - 1 + 1) / 2 * v.1.toReal = t by field_simp; ring, Real.toNNReal_coe]

theorem tt_cont : Continuous (tt v) := by unfold tt; fun_prop

theorem diam_norm (hv : CornerRegular v) {t : ℝ≥0} (ht : t ≤ v.1.toNNReal) (h1 : 1 ≤ ‖diameterPoint v t‖) : t = 0 ∨ t = v.1.toNNReal := by
  by_contra k
  push Not at k
  have := P144.diameter_inside hv (pos_iff_ne_zero.2 k.1) ((P142.lt_life hv).2 (lt_of_le_of_ne ht k.2))
  rw [Complex.abs_re_eq_norm.2 (P144.diam_real t)] at this
  linarith

/-- The carrier map. -/
def carr (hv : CornerRegular v) (h : RadiusBounds v R) (T : ℝ≥0 → ℂ) (F : ℕ → ℂ → ℂ) (H : ℂ → ℂ) (K : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  open Classical in
  if 1 ≤ ‖z‖ then H z else if k : ∃ n, z ∈ tangentDisk v (model hv h) n then F k.choose (K k.choose (dc hv h k.choose z)) else T (tt v z)

/-- The two families of homeomorphisms. -/
structure Homs (hv : CornerRegular v) (h : RadiusBounds v R) (β : Side → ℝ → ℂ) (ℓ : ℕ → ℝ → ℂ) (H : ℂ ≃ₜ ℂ) (K : ℕ → ℂ ≃ₜ ℂ) : Prop where
  hn : ∀ z, ‖H z‖ = ‖z‖
  ha : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, H (pl hv h a u) = β a u
  kn : ∀ n j, jumpEnumeration v n = some j → ∀ z, ‖K n z‖ = ‖z‖
  ka : ∀ n t a, jumpEnumeration v n = some (t, a) → ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), K n (dc hv h n (pl hv h a u)) = ℓ n u

theorem Phys.homs (P : Phys v β T F U ℓ) (h : RadiusBounds v R) : ∃ H K, Homs P.reg h β ℓ H K := by
  obtain ⟨H, h1, h2⟩ := P.outer h
  have : ∀ n, ∃ K : ℂ ≃ₜ ℂ, (∀ j, jumpEnumeration v n = some j → ∀ z, ‖K z‖ = ‖z‖) ∧ ∀ t a, jumpEnumeration v n = some (t, a) →
      ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), K (dc P.reg h n (pl P.reg h a u)) = ℓ n u := fun n => by
    cases hj : jumpEnumeration v n with
    | none => exact ⟨Homeomorph.refl _, (fun j hj' => nomatch hj'), (fun t a hj' => nomatch hj')⟩
    | some j =>
      obtain ⟨t, a⟩ := j
      obtain ⟨K, k1, k2⟩ := P.inner h hj
      refine ⟨K, fun _ _ => k1, fun t' a' e => ?_⟩
      cases e
      exact k2
  choose K hK using this
  exact ⟨H, K, h1, h2, fun n j hj => (hK n).1 j hj, fun n t a hj => (hK n).2 t a hj⟩

section
variable (P : Phys v β T F U ℓ) (h : RadiusBounds v R) {H : ℂ ≃ₜ ℂ} {K : ℕ → ℂ ≃ₜ ℂ} (M : Homs P.reg h β ℓ H K)
include M

theorem carr_out {z : ℂ} (hz : 1 ≤ ‖z‖) : carr P.reg h T F H (fun n => K n) z = H z := by unfold carr; rw [ite_eq_left hz]

theorem carr_disk {n : ℕ} {z : ℂ} (hz : z ∈ tangentDisk v (model P.reg h) n) :
    carr P.reg h T F H (fun n => K n) z = F n (K n (dc P.reg h n z)) := by
  obtain ⟨j, hj⟩ := disk_some hz
  have hC := P144.model_tangent P.reg h
  have h1 : ¬ 1 ≤ ‖z‖ := not_le.2 (mem_ball_zero_iff.1 ((hC.1 n j hj).2.1 hz))
  have h2 : ∃ n, z ∈ tangentDisk v (model P.reg h) n := ⟨n, hz⟩
  have h3 : h2.choose = n := by
    by_contra k
    exact disjoint_left.1 (hC.2.1 _ _ k) h2.choose_spec hz
  unfold carr
  rw [ite_eq_right h1, dite_eq_left h2, h3]

theorem carr_diam {t : ℝ≥0} (ht : t ≤ v.1.toNNReal) : carr P.reg h T F H (fun n => K n) (diameterPoint v t) = T t := by
  have hC := P144.model_tangent P.reg h
  by_cases h1 : 1 ≤ ‖diameterPoint v t‖
  · rw [carr_out P h M h1]
    rcases diam_norm P.reg ht h1 with rfl | rfl
    · have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have k : IsTipCopy v 0 (ofr P.reg h .left o) := ⟨by simpa using P.reg.1, Or.inl (P144.before_zero _).symm⟩
      rw [← P144.tip_place P.reg h k]
      exact (M.ha .left 1 o).trans (P.tip 0 _ k)
    · have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have k : IsTargetCopy v (ofr P.reg h .left o) := Or.inl rfl
      rw [P144.diam_life P.reg, ← P144.target_place P.reg h k]
      exact (M.ha .left 0 o).trans (P.tgt _ k)
  · by_cases h2 : ∃ n, diameterPoint v t ∈ tangentDisk v (model P.reg h) n
    · obtain ⟨n, hz⟩ := h2
      obtain ⟨⟨s, a⟩, hj⟩ := disk_some hz
      have hs := (P144.jump_time P.reg hj).2
      have e : diameterPoint v t = diameterPoint v s := by
        have := (hC.1 n _ hj).2.2
        have h3 : diameterPoint v t ∈ tangentDisk v (model P.reg h) n ∩ (diameterPoint v '' Icc 0 v.1.toNNReal) := ⟨hz, t, ⟨zero_le, ht⟩, rfl⟩
        rw [this] at h3; exact h3
      obtain rfl := P144.diameter_injective P.reg e
      have hu : contourBefore v a t ∈ Icc (contourBefore v a t) (contourAfter v a t) := ⟨le_rfl, P144.before_le_after t⟩
      have k : IsTipCopy v t (oap P.reg hs hu) := ⟨hs, Or.inl rfl⟩
      rw [carr_disk P h M hz, ← P144.tip_place P.reg h k]
      have h4 := M.ka n t a hj _ hu
      rw [show plc P.reg h (oap P.reg hs hu) = pl P.reg h a (contourBefore v a t) from rfl, h4, ← P.lab n t a hj _ hu]
      exact P.tip t _ k
    · unfold carr
      rw [ite_eq_right h1, dite_eq_right h2, tt_diam P.reg]

/-- **The value at an occurrence.** -/
theorem carr_occ (u : Occurrence v) : carr P.reg h T F H (fun n => K n) (plc P.reg h u) = β u.val.1 u.val.2 := by
  rcases P144.occ_cases P.reg h u with hu | ⟨t, hu, e⟩ | ⟨hu, e⟩ | ⟨n, t, κ, hn, hκ, hx, e⟩
  · rw [hu.2, ← P144.diam_life P.reg, carr_diam P h M le_rfl]; exact (P.tgt u hu.1).symm
  · rw [e, carr_diam P h M ((P142.lt_life P.reg).1 hu.1).le]; exact (P.tip t u hu).symm
  · have h1 : 1 ≤ ‖plc P.reg h u‖ := by rw [e, P144.norm_flp]; exact (Complex.norm_exp_ofReal_mul_I _).ge
    rw [carr_out P h M h1]; exact M.ha _ _ (Ioo_subset_Icc_self hu)
  · have h1 := P144.rim_inside hn hκ hx
    have h2 : u.val.2 ∈ Icc (contourBefore v u.val.1 t) (contourAfter v u.val.1 t) := ⟨h1.1.le, h1.2.1.le⟩
    have h3 : plc P.reg h u ∈ tangentDisk v (model P.reg h) n := by
      rw [disk_eq P.reg h hn, mem_closedBall, dist_eq_norm]; exact (rim_on P.reg h hn h2).le
    rw [carr_disk P h M h3, plc_pl, M.ka n t _ hn _ h2, ← P.lab n t _ hn _ h2]

/-- **The carrier map is continuous on the skeleton.** -/
theorem carr_cont : ContinuousOn (carr P.reg h T F H (fun n => K n))
    (((ball (0 : ℂ) 1)ᶜ ∪ diameterPoint v '' Icc 0 v.1.toNNReal) ∪ ⋃ n, tangentDisk v (model P.reg h) n) := by
  have hC := P144.model_tangent P.reg h
  have c1 : IsClosed ((ball (0 : ℂ) 1)ᶜ) := isOpen_ball.isClosed_compl
  have c2 := (P149.diameter_isCompact v).isClosed
  have hd : ∀ n, ContinuousOn (carr P.reg h T F H (fun n => K n)) (tangentDisk v (model P.reg h) n) := fun n => by
    cases hj : jumpEnumeration v n with
    | none => rw [show tangentDisk v (model P.reg h) n = ∅ by unfold tangentDisk; rw [hj]; rfl]; exact continuousOn_empty _
    | some j =>
      refine ContinuousOn.congr ((P.cht n j hj).cont.comp ((K n).continuous.comp (dc_cont P.reg h n)).continuousOn fun z hz => ?_)
        fun z hz => carr_disk P h M hz
      rw [mem_closedBall_zero_iff]
      exact (M.kn n j hj _).trans_le ((dc_mem P.reg h hj z).2 hz)
  refine attached_cont (c1.union c2) (P149.tangentDisk_isCompact v _) hC.2.1 (fun n hn => ?_) (P149.tangentDisk_null hC) ?_ hd fun ε hε => ?_
  · obtain ⟨r, h1, h2⟩ := P149.tangentDisk_meets_diameter hC n hn
    exact ⟨r, h1, Or.inr h2⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ c1 c2
    · exact H.continuous.continuousOn.congr fun z hz => carr_out P h M (by simpa using hz)
    · have k : ContinuousOn (fun z => T (tt v z)) (diameterPoint v '' Icc 0 v.1.toNNReal) := by
        refine P.trunk.comp tt_cont.continuousOn ?_
        rintro _ ⟨t, ht, rfl⟩; rw [tt_diam P.reg]; exact ht
      refine k.congr ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [carr_diam P h M ht.2]; exact (congrArg T (tt_diam P.reg t)).symm
  · refine (P.small ε hε).subset ?_
    rintro n ⟨x, hx, y, hy, hxy⟩
    obtain ⟨j, hj⟩ := disk_some hx
    rw [carr_disk P h M hx, carr_disk P h M hy] at hxy
    exact ⟨by rw [hj]; rfl, _, mem_closedBall_zero_iff.2 ((M.kn n j hj _).trans_le ((dc_mem P.reg h hj x).2 hx)), _,
      mem_closedBall_zero_iff.2 ((M.kn n j hj _).trans_le ((dc_mem P.reg h hj y).2 hy)), hxy⟩

end
end CriticalFK.P472
