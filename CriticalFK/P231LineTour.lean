import CriticalFK.P231Regap
import CriticalFK.P100Scale
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsMap

/-! P231, scaling of the exploration, second part (deterministic): if trunk and loops of `h'` are those of `h`, scaled, then the scaled
exploration of `h` is an exploration of `h'` (`tour_scaled`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S44 (IsTour Tours Met InTour contact turn ring filling trunkAt loopLayer)

/-- Division by the root of `c`. -/
def shr (c : ℝ≥0) (z : ℂ) : ℂ := z / (Real.sqrt c : ℂ)

/-- Trunk and loops of `h'` are those of `h` divided by `√c`; the trunk with another time. -/
structure Shrunk (c : ℝ≥0) (h h' : HField) (ψ : ℝ≥0 ≃o ℝ≥0) : Prop where
  pos : 0 < c
  trunk : ∀ u, trunkAt h' (ψ u) = shr c (trunkAt h u)
  back : ∀ j, S10.CellIndex dWin (loopLayer h') j → ∃ n, S10.CellIndex dWin (loopLayer h) n ∧
    filling h' j = shr c '' filling h n ∧ turn h' j = turn h n
  loop : ∀ n, S10.CellIndex dWin (loopLayer h) n → ∃ j, S10.CellIndex dWin (loopLayer h') j ∧
    filling h' j = shr c '' filling h n ∧ turn h' j = turn h n

/-! ## Two excursions at the same trunk time are the same -/

theorem exc_sub {h : HField} {g : Geometry} (H : IsTour h g) {i j : ℕ} {a b A B : ℝ≥0} (hi : g.excursion i = some (a, b))
    (hj : g.excursion j = some (A, B)) (h1 : A ≤ a) (h2 : b ≤ B) : a = A ∧ b = B := by
  obtain ⟨n, -, T⟩ := H.tours i a b hi
  obtain ⟨m, -, T'⟩ := H.tours j A B hj
  have hb : b = B := by
    by_contra hne
    exact T.lt.ne (T'.once ⟨h1, T.lt.trans_le h2⟩ ⟨h1.trans T.lt.le, lt_of_le_of_ne h2 hne⟩ T.closed)
  subst hb
  exact ⟨T'.once ⟨h1, T.lt⟩ ⟨le_rfl, T'.lt⟩ (T.closed.trans T'.closed.symm), rfl⟩

theorem exc_clock {h : HField} {g : Geometry} (H : IsTour h g) {i j : ℕ} {a b a' b' : ℝ≥0} (hi : g.excursion i = some (a, b))
    (hj : g.excursion j = some (a', b')) {s t : ℝ≥0} (hs : s ∈ Icc a b) (ht : t ∈ Icc a' b') (e : g.clock s = g.clock t) :
    a = a' ∧ b = b' := by
  obtain ⟨n, -, T⟩ := H.tours i a b hi
  obtain ⟨m, -, T'⟩ := H.tours j a' b' hj
  have hc : ∀ r ∈ Icc a b, g.clock r = g.clock s := fun r hr => (T.still r hr).trans (T.still s hs).symm
  have hc' : ∀ r ∈ Icc a' b', g.clock r = g.clock s := fun r hr => ((T'.still r hr).trans (T'.still t ht).symm).trans e.symm
  have h1 : g.clock (min a a') = g.clock (max b b') := by
    have x1 : g.clock (min a a') = g.clock s := by
      rcases min_choice a a' with q | q <;> rw [q]
      exacts [hc _ ⟨le_rfl, T.lt.le⟩, hc' _ ⟨le_rfl, T'.lt.le⟩]
    have x2 : g.clock (max b b') = g.clock s := by
      rcases max_choice b b' with q | q <;> rw [q]
      exacts [hc _ ⟨T.lt.le, le_rfl⟩, hc' _ ⟨T'.lt.le, le_rfl⟩]
    rw [x1, x2]
  obtain ⟨k, A, B, hk, h2, h3⟩ := H.pause _ _ ((min_le_left _ _).trans_lt (T.lt.trans_le (le_max_left _ _))) h1
  have r1 := exc_sub H hi hk (h2.trans (min_le_left _ _)) ((le_max_left _ _).trans h3)
  have r2 := exc_sub H hj hk (h2.trans (min_le_right _ _)) ((le_max_right _ _).trans h3)
  exact ⟨r1.1.trans r2.1.symm, r1.2.trans r2.2.symm⟩

theorem exc_common {h : HField} {g : Geometry} (H : IsTour h g) {i j : ℕ} {a b a' b' : ℝ≥0} (hi : g.excursion i = some (a, b))
    (hj : g.excursion j = some (a', b')) {t : ℝ≥0} (hs : t ∈ Ioo a b) (ht : t ∈ Ioo a' b') : a = a' ∧ b = b' :=
  exc_clock H hi hj (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) rfl

theorem exists_rational {a b : ℝ≥0} (h : a < b) : ∃ n, rationalTime n ∈ Ioo a b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  refine ⟨Encodable.encode q, ?_⟩
  unfold rationalTime
  rw [Encodable.encodek]
  have hq : (0 : ℝ) ≤ q := a.coe_nonneg.trans h1.le
  constructor <;> rw [← NNReal.coe_lt_coe] <;> simp only [Option.getD_some, Real.coe_toNNReal _ hq] <;> assumption

/-! ## The scaled geometry -/

/-- The excursion which has its first rational time at the number `j`. -/
def excOf (c : ℝ≥0) (g : Geometry) (j : ℕ) : Option (ℝ≥0 × ℝ≥0) :=
  if H : ∃ p : ℝ≥0 × ℝ≥0, (∃ n, g.excursion n = some (c * p.1, c * p.2)) ∧ rationalTime j ∈ Ioo p.1 p.2 ∧
    ∀ i < j, rationalTime i ∉ Ioo p.1 p.2 then some H.choose else none

def shrunkGeo (c : ℝ≥0) (ψ : ℝ≥0 ≃o ℝ≥0) (h' : HField) (g : Geometry) : Geometry where
  full s := shr c (g.full (c * s))
  trunk := trunkAt h'
  driver s := g.driver (c * s) / Real.sqrt c
  force s := g.force (c * s) / Real.sqrt c
  clock s := ψ (g.clock (c * s))
  complete u := sInf {t | u < ψ (g.clock (c * t))}
  excursion := excOf c g

theorem excOf_spec {c : ℝ≥0} {g : Geometry} {j : ℕ} {s e : ℝ≥0} (h : excOf c g j = some (s, e)) :
    (∃ n, g.excursion n = some (c * s, c * e)) ∧ rationalTime j ∈ Ioo s e ∧ ∀ i < j, rationalTime i ∉ Ioo s e := by
  unfold excOf at h
  split_ifs at h with H
  have h1 := H.choose_spec
  rw [Option.some.inj h] at h1
  exact h1

variable {c : ℝ≥0} {h h' : HField} {ψ : ℝ≥0 ≃o ℝ≥0} {g : Geometry}

theorem mul_mem_Ioo (hc : 0 < c) {t a b : ℝ≥0} : c * t ∈ Ioo (c * a) (c * b) ↔ t ∈ Ioo a b := by
  simp only [mem_Ioo, mul_lt_mul_iff_right₀ hc]

theorem mul_mem_Icc (hc : 0 < c) {t a b : ℝ≥0} : c * t ∈ Icc (c * a) (c * b) ↔ t ∈ Icc a b := by
  simp only [mem_Icc, mul_le_mul_iff_right₀ hc]

theorem exc_exists (hc : 0 < c) (H : IsTour h g) {n : ℕ} {s e : ℝ≥0} (hn : g.excursion n = some (c * s, c * e)) :
    ∃ j, excOf c g j = some (s, e) := by
  obtain ⟨m, -, T⟩ := H.tours n _ _ hn
  have hse : s < e := lt_of_mul_lt_mul_left T.lt c.coe_nonneg
  have hx := exists_rational hse
  refine ⟨Nat.find hx, ?_⟩
  have K : ∃ p : ℝ≥0 × ℝ≥0, (∃ n, g.excursion n = some (c * p.1, c * p.2)) ∧ rationalTime (Nat.find hx) ∈ Ioo p.1 p.2 ∧
      ∀ i < Nat.find hx, rationalTime i ∉ Ioo p.1 p.2 := ⟨(s, e), ⟨n, hn⟩, Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩
  unfold excOf
  rw [dite_eq_left K]
  obtain ⟨⟨m', hm'⟩, k1, -⟩ := K.choose_spec
  obtain ⟨e1, e2⟩ := exc_common H hm' hn ((mul_mem_Ioo hc).2 k1) ((mul_mem_Ioo hc).2 (Nat.find_spec hx))
  exact congrArg some (Prod.ext (mul_left_cancel₀ hc.ne' e1) (mul_left_cancel₀ hc.ne' e2))

theorem shr_inj (hc : 0 < c) : Function.Injective (shr c) := fun z w hzw =>
  div_left_injective₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne') hzw

theorem shr_frontier (hc : 0 < c) (S : Set ℂ) : frontier (shr c '' S) = shr c '' frontier S := by
  have h0 : ((Real.sqrt c)⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne')
  have e : shr c = Homeomorph.mulRight₀ _ h0 := funext fun z => div_eq_mul_inv _ _
  rw [e]; exact ((Homeomorph.mulRight₀ _ h0).image_frontier S).symm

theorem ring_shr (hc : 0 < c) {n j : ℕ} (e : filling h' j = shr c '' filling h n) : ring h' j = shr c '' ring h n := by
  unfold S44.ring; rw [e, shr_frontier hc]

theorem hit_shr (S : Shrunk c h h' ψ) {n j : ℕ} (e : filling h' j = shr c '' filling h n) (u : ℝ≥0) :
    trunkAt h' (ψ u) ∈ ring h' j ↔ trunkAt h u ∈ ring h n := by
  rw [ring_shr S.pos e, S.trunk, (shr_inj S.pos).mem_set_image]

theorem met_shr (S : Shrunk c h h' ψ) {n j : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n)
    (hj : S10.CellIndex dWin (loopLayer h') j) (e : filling h' j = shr c '' filling h n) : Met h' j ↔ Met h n := by
  refine ⟨fun ⟨_, u, hu⟩ => ⟨hn, ψ.symm u, (hit_shr S e _).1 ?_⟩, fun ⟨_, u, hu⟩ => ⟨hj, ψ u, (hit_shr S e u).2 hu⟩⟩
  rw [ψ.apply_symm_apply]; exact hu

theorem contact_shr (S : Shrunk c h h' ψ) {n j : ℕ} (hn : Met h n) (e : filling h' j = shr c '' filling h n) :
    contact h' j = ψ (contact h n) := by
  have hne : {u | trunkAt h u ∈ ring h n}.Nonempty := hn.2
  unfold S44.contact
  rw [ψ.map_csInf' hne (OrderBot.bddBelow _)]
  congr 1
  ext u
  constructor
  · intro hu
    refine ⟨ψ.symm u, (hit_shr S e _).1 ?_, ψ.apply_symm_apply u⟩
    rw [ψ.apply_symm_apply]; exact hu
  · rintro ⟨v, hv, rfl⟩
    exact (hit_shr S e v).2 hv

/-- **A tour, scaled.** -/
theorem tours_shr (S : Shrunk c h h' ψ) {n j : ℕ} (hn : Met h n) (e : filling h' j = shr c '' filling h n) (ht : turn h' j = turn h n)
    {s t : ℝ≥0} (T : Tours h g n (c * s) (c * t)) : Tours h' (shrunkGeo c ψ h' g) j s t := by
  have hc := S.pos
  have hR : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
  refine ⟨lt_of_mul_lt_mul_left T.lt c.coe_nonneg, fun r hs => ?_, congrArg (shr c) T.closed, fun a ha b hb hab => ?_, ?_, ?_, fun r hr' => ?_⟩
  · show ψ _ = _
    rw [T.still _ ((mul_mem_Icc hc).2 hs), contact_shr S hn e]
  · have h1 := T.once (x₁ := c * a) (x₂ := c * b) ⟨mul_le_mul_right ha.1 c, (mul_lt_mul_iff_right₀ hc).2 ha.2⟩
      ⟨mul_le_mul_right hb.1 c, (mul_lt_mul_iff_right₀ hc).2 hb.2⟩ (shr_inj hc hab)
    exact mul_left_cancel₀ hc.ne' h1
  · rw [ring_shr hc e, ← T.onto, image_image]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨c * r, (mul_mem_Icc hc).2 hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have h1 : c * (c⁻¹ * r) = r := mul_inv_cancel_left₀ hc.ne' r
      refine ⟨c⁻¹ * r, (mul_mem_Icc hc).1 (h1.symm ▸ hr), ?_⟩
      show shr c (g.full (c * (c⁻¹ * r))) = _
      rw [h1]
  · rw [e, ht]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, h1, h2, h3⟩ := T.winds z hz
    refine ⟨fun r => θ (c * r), h1.comp (continuous_const.mul continuous_id).continuousOn fun r hr => (mul_mem_Icc hc).2 hr,
      fun r hr => ?_, h3⟩
    obtain ⟨k1, k2⟩ := h2 _ ((mul_mem_Icc hc).2 hr)
    refine ⟨fun q => k1 (shr_inj hc q), ?_⟩
    show shr c (g.full (c * r)) - shr c z = ‖shr c (g.full (c * r)) - shr c z‖ * _
    have q : shr c (g.full (c * r)) - shr c z = (g.full (c * r) - z) / (Real.sqrt c : ℂ) := (sub_div _ _ _).symm
    rw [q, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    conv_lhs => rw [k2]
    push_cast; ring
  · show g.force (c * r) / Real.sqrt c = g.driver (c * r) / Real.sqrt c - _
    rw [T.gap _ ((mul_mem_Icc hc).2 hr'), ht, sub_div, mul_div_assoc]
    congr 2
    have := S44.gap_scale (c := c) (by exact_mod_cast hc) s t r
    push_cast; exact this

end CriticalFK.P231
