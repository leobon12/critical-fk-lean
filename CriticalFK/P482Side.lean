import CriticalFK.P482Strip

/-! The strip of a capped disk, periodic in the angle: it covers the part of the ring in the closed side, its upper end
is the interface. -/
noncomputable section
open Set Topology
namespace CriticalFK.P482
open ST1 S03 S48

variable {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (hk : 0 < D.1)

abbrev lay : Decorated (ST4.size J.index) := representative J.sample.1

/-- The strip in the angle `θ`, of period 1. -/
def band (θ s : ℝ) : Cap J := strip (lay J) (fl J hk) ⌊θ * D.1⌋ (Int.fract (θ * D.1)) s

def capTrace : Set (Cap J) := ST1.interfaceTrace (lay J).1.val (lay J).2 (capLoop J)

variable (h : J.Exact)
include hk h

theorem band_eq (l : ℤ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (s : ℝ) :
    band J hk ((l + y) / D.1) s = strip (lay J) (fl J hk) l y s := by
  have hD : (D.1 : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold band
  rw [div_mul_cancel₀ _ hD]
  rcases hy.2.eq_or_lt with h1 | h1
  · rw [h1, show (l : ℝ) + 1 = ((l + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.fract_intCast,
      (ringFlags h hk).strip_glue]
  · have : ⌊(l : ℝ) + y⌋ = l := by rw [Int.floor_eq_iff]; constructor <;> linarith [hy.1]
    rw [Int.fract, this, add_sub_cancel_left]

theorem band_cont : Continuous fun p : ℝ × ℝ => band J hk p.1 p.2 :=
  glue_cont (M := (D.1 : ℝ)) (fun l y s => strip (lay J) (fl J hk) l y s) (ringFlags h hk).strip_cont
    (ringFlags h hk).strip_glue

theorem band_per (θ s : ℝ) : band J hk (θ + 1) s = band J hk θ s := by
  unfold band
  rw [show (θ + 1) * (D.1 : ℝ) = θ * D.1 + ((D.1 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast,
    Int.fract_add_intCast]
  have h1 : ∀ b, fl J hk (⌊θ * D.1⌋ + (D.1 : ℤ)) b = fl J hk ⌊θ * D.1⌋ b := fun b => by
    simpa using (ringFlags h hk).per ⌊θ * D.1⌋ b 1
  unfold strip; rw [h1, h1]

omit h in
/-- The height is a coordinate on the sphere. -/
theorem band_height (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (barycentricProjection (lay J).1.val (band J hk θ s)).val.2 = s / 3 := by
  obtain ⟨b, τ, hτ, e, -⟩ := strip_rep (M := lay J) (f := fl J hk) ⌊θ * D.1⌋
    (y := Int.fract (θ * D.1)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  unfold band
  rw [e]
  exact (pt_bary hτ hs).2.2

theorem trace_point (x : Cap J) : x ∈ capTrace J ↔ ∃ i b, ∃ s ∈ Icc (0:ℝ) 1,
    x = flagInclusion (lay J).1.val (fl J hk i b) (pt s 1) := by
  have R := ringFlags h hk
  have h1 : ∀ i b (s : unitInterval), segmentPoint (lay J).2 (fl J hk i b) s = pt s 1 := by
    intro i b s
    apply Subtype.ext
    unfold segmentPoint
    rw [ite_eq_left (R.occ i b)]
    simp only [pt, cl_eq s.2, cl_eq (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)]
    refine Prod.ext ?_ rfl
    change 2 * (s:ℝ) / 3 = (1 - 1/3) * s
    ring
  constructor
  · rintro ⟨t, ht, s, rfl⟩
    obtain ⟨i, b, rfl⟩ := (R.comp t).1 ht
    exact ⟨i, b, s, s.2, by rw [← h1]⟩
  · rintro ⟨i, b, s, hs, rfl⟩
    exact ⟨fl J hk i b, (R.comp _).2 ⟨i, b, rfl⟩, ⟨s, hs⟩, by rw [h1]⟩

/-- A point of a half slot in the coordinates of the strip. -/
theorem half_point (i : ℤ) (b : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) : ∃ y ∈ Icc (0:ℝ) 1,
    ∀ s, flagInclusion (lay J).1.val (fl J hk i b) (pt τ s) = strip (lay J) (fl J hk) i y s := by
  cases b
  · refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, fun s => ?_⟩
    rw [strip, ite_eq_left (by linarith [hτ.2]), show 2 * (τ / 2) = τ by ring]
  · refine ⟨1 - τ / 2, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, fun s => ?_⟩
    rw [(ringFlags h hk).strip_true i (by linarith [hτ.2]), show 2 * (1 - (1 - τ / 2)) = τ by ring]

theorem band_top (θ : ℝ) : band J hk θ 1 ∈ capTrace J := by
  obtain ⟨b, τ, hτ, e, -⟩ := strip_rep (M := lay J) (f := fl J hk) ⌊θ * D.1⌋
    (y := Int.fract (θ * D.1)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact (trace_point J hk h _).2 ⟨_, b, τ, hτ, e 1⟩

theorem trace_band {x : Cap J} (hx : x ∈ capTrace J) : ∃ θ, band J hk θ 1 = x := by
  obtain ⟨i, b, s, hs, rfl⟩ := (trace_point J hk h x).1 hx
  obtain ⟨y, hy, e⟩ := half_point J hk h i b hs
  exact ⟨(i + y) / D.1, by rw [band_eq J hk h i hy, e]⟩

theorem trace_height {x : Cap J} (hx : x ∈ capTrace J) :
    (barycentricProjection (lay J).1.val x).val.2 = 1/3 := by
  obtain ⟨θ, rfl⟩ := trace_band J hk h hx
  exact band_height J hk θ (by simp)

theorem band_low (θ : ℝ) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : band J hk θ s ∉ capTrace J := by
  intro hx
  have h1 := trace_height J hk h hx
  rw [band_height J hk θ ⟨hs.1, hs.2.le⟩] at h1
  linarith [hs.2]

/-- The far part of the ring is on the side of the red point. -/
theorem far_side (i : ℤ) (b : Bool) {p : Triangle} (hp : 1/3 < p.val.2) :
    flagInclusion (lay J).1.val (fl J hk i b) p ∉ capSide J := by
  have R := ringFlags h hk
  have h2 : ∀ i, flagInclusion (lay J).1.val (fl J hk i false) (triangleCorner 2) =
      flagInclusion (lay J).1.val (fl J hk i true) (triangleCorner 2) := fun i => by
    rw [← R.zero]; exact P266.glue_step _ _ 2 0 (by decide)
  have h3 : ∀ i, flagInclusion (lay J).1.val (fl J hk (i + 1) true) (triangleCorner 2) =
      flagInclusion (lay J).1.val (fl J hk i true) (triangleCorner 2) := fun i => by
    rw [← h2, ← R.one]; exact P266.glue_step _ _ 2 1 (by decide)
  have h4 : ∀ i, flagInclusion (lay J).1.val (fl J hk i true) (triangleCorner 2) = redPoint J := by
    intro i
    induction i using Int.induction_on with
    | zero => rw [redPoint, spot, R.anchor]
    | succ i ih => rw [h3, ih]
    | pred i ih => rw [← h3, sub_add_cancel, ih]
  have h5 : flagInclusion (lay J).1.val (fl J hk i b) (triangleCorner 2) = redPoint J := by
    cases b
    · rw [h2, h4]
    · exact h4 i
  have hq : ∀ r ∈ Icc (0:ℝ) 1, (((1 - r) * p.val.1, (1 - r) * p.val.2 + r) : ℝ × ℝ) ∈ triangleSet := by
    intro r hr
    have a1 := p.2.1; have a2 := p.2.2.1; have a3 := p.2.2.2
    refine ⟨mul_nonneg (by linarith [hr.2]) a1, by have := mul_nonneg (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) a2; dsimp only; linarith [hr.1], ?_⟩
    dsimp only; nlinarith [hr.1, hr.2]
  let g : unitInterval → Triangle := fun r => ⟨_, hq r r.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hS : IsPreconnected (range fun r => flagInclusion (lay J).1.val (fl J hk i b) (g r)) :=
    isPreconnected_range ((inc_cont _ _).comp hg)
  have hsub : (range fun r => flagInclusion (lay J).1.val (fl J hk i b) (g r)) ⊆ (capTrace J)ᶜ := by
    rintro _ ⟨r, rfl⟩ hx
    have h6 := trace_height J hk h hx
    change (1 - (r:ℝ)) * p.val.2 + r = 1/3 at h6
    have h7 := r.2.1; have h8 := r.2.2
    have h9 : p.val.2 ≤ 1 := by linarith [p.2.1, p.2.2.2]
    nlinarith
  have hred : redPoint J ∈ range fun r => flagInclusion (lay J).1.val (fl J hk i b) (g r) := by
    refine ⟨1, ?_⟩
    rw [← h5]; dsimp only; congr 1
    apply Subtype.ext
    simp [g, triangleCorner]
  have h0 : flagInclusion (lay J).1.val (fl J hk i b) p ∈
      range fun r => flagInclusion (lay J).1.val (fl J hk i b) (g r) := by
    refine ⟨0, ?_⟩
    dsimp only; congr 1
    apply Subtype.ext
    simp [g]
  exact fun hn => hn (hS.subset_connectedComponentIn hred hsub h0)

/-- **The ring in the closed side is the strip.** -/
theorem side_strip (i : ℤ) (b : Bool) (p : Triangle)
    (hp : flagInclusion (lay J).1.val (fl J hk i b) p ∈ capSide J) :
    ∃ y ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, flagInclusion (lay J).1.val (fl J hk i b) p = band J hk ((i + y) / D.1) s := by
  have h1 : p.val.2 ≤ 1/3 := by by_contra hn; exact far_side J hk h i b (not_le.1 hn) hp
  have a1 : 0 ≤ p.val.1 := p.2.1; have a2 : 0 ≤ p.val.2 := p.2.2.1; have a3 : p.val.1 + p.val.2 ≤ 1 := p.2.2.2
  have hs : 3 * p.val.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : 0 < 1 - p.val.2 := by linarith
  have hτ : p.val.1 / (1 - p.val.2) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg a1 h2.le, by rw [div_le_one h2]; linarith⟩
  have e : p = pt (p.val.1 / (1 - p.val.2)) (3 * p.val.2) := by
    apply Subtype.ext
    simp only [pt, cl_eq hs, cl_eq hτ]
    refine Prod.ext ?_ (by dsimp only; ring)
    dsimp only
    rw [show 1 - 3 * p.val.2 / 3 = 1 - p.val.2 by ring, mul_div_cancel₀ _ h2.ne']
  obtain ⟨y, hy, e2⟩ := half_point J hk h i b hτ
  exact ⟨y, hy, _, hs, by rw [band_eq J hk h i hy, ← e2, ← e]⟩

/-- The strip lies in the closed side, if the disk does. -/
theorem band_side (h0 : corner J hk 0 ∈ capSide J) (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    band J hk θ s ∈ capSide J := by
  intro hx
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1] at hx
    exact connectedComponentIn_subset _ _ hx (band_top J hk h θ)
  have hS : IsPreconnected ((fun p : ℝ × ℝ => band J hk p.1 p.2) '' (univ ×ˢ Ico 0 1)) :=
    (isPreconnected_univ.prod isPreconnected_Ico).image _ (band_cont J hk h).continuousOn
  have hsub : ((fun p : ℝ × ℝ => band J hk p.1 p.2) '' (univ ×ˢ Ico 0 1)) ⊆ (capTrace J)ᶜ := by
    rintro _ ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩; exact band_low J hk h θ hs
  have h2 := hS.subset_connectedComponentIn (x := band J hk θ s) ⟨(θ, s), ⟨mem_univ _, hs.1, h1⟩, rfl⟩ hsub
  have h3 : corner J hk 0 ∈ (fun p : ℝ × ℝ => band J hk p.1 p.2) '' (univ ×ˢ Ico 0 1) := by
    refine ⟨(0, 0), ⟨mem_univ _, by simp⟩, ?_⟩
    have := band_eq J hk h 0 (y := 0) (by simp) 0
    simp only [Int.cast_zero, add_zero, zero_div] at this
    dsimp only
    rw [this, strip_zero]; rfl
  refine h0 ?_
  rw [connectedComponentIn_eq hx]
  exact h2 h3

theorem band_inj {θ θ' s s' : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1)
    (e : band J hk θ s = band J hk θ' s') : s = s' ∧ ∃ n : ℤ, θ - θ' = n := by
  have hD : (D.1 : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨h1, h2, n, hn⟩ := (ringFlags h hk).strip_inj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hs hs' e
  refine ⟨h1, n, ?_⟩
  have h3 : (⌊θ * D.1⌋ : ℝ) - ⌊θ' * D.1⌋ = D.1 * n := by exact_mod_cast hn
  have h4 := Int.floor_add_fract (θ * (D.1 : ℝ)); have h5 := Int.floor_add_fract (θ' * (D.1 : ℝ))
  have h6 : (θ - θ') * D.1 = n * D.1 := by linear_combination -h4 + h5 + h2 + h3
  exact mul_right_cancel₀ hD h6

theorem band_vert (i : ℤ) : band J hk (i / D.1) 0 = vert (lay J) (fl J hk) i := by
  have := band_eq J hk h i (y := 0) (by simp) 0
  rw [add_zero] at this
  rw [this, strip_zero]

theorem band_coin (i j : ℤ) {y y' : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (hy' : y' ∈ Ico (0:ℝ) 1)
    (e : band J hk ((i + y) / D.1) 0 = band J hk ((j + y') / D.1) 0) :
    (y = y' ∧ ((D.1 : ℤ) ∣ i - j ∨ y = 0)) ∨
    (band J hk (i / D.1) 0 = band J hk ((j + 1 : ℤ) / D.1) 0 ∧
      band J hk ((i + 1 : ℤ) / D.1) 0 = band J hk (j / D.1) 0) := by
  rw [band_eq J hk h i ⟨hy.1, hy.2.le⟩, band_eq J hk h j ⟨hy'.1, hy'.2.le⟩] at e
  simp only [band_vert J hk h]
  exact (ringFlags h hk).strip_coin hy hy' e

open scoped Classical in
/-- **Short pinches**, in the angle. -/
theorem band_pinch (i j : ℤ) (e : band J hk (i / D.1) 0 = band J hk (j / D.1) 0) :
    ∃ n : ℤ, |i - j - n * D.1| ≤ S09.maximalPinch D.2 := by
  rw [band_vert J hk h, band_vert J hk h] at e
  have h1 := corner_eq h hk e
  have hi := (idx hk i).isLt; have hj := (idx hk j).isLt
  have h2 : S09.cyclicSeparation D.1 (idx hk i).val (idx hk j).val ≤ S09.maximalPinch D.2 := by
    have h3 := Finset.le_sup (f := fun ij : ℕ × ℕ =>
      if S09.boundaryEqual D.2 ij.1 ij.2 then S09.cyclicSeparation D.1 ij.1 ij.2 else 0)
      (Finset.mk_mem_product (Finset.mem_range.2 hi) (Finset.mem_range.2 hj))
    simp only [h1, ite_true] at h3
    exact h3
  have h3 := idx_val hk i; have h4 := idx_val hk j
  have h5 := Int.emod_add_mul_ediv i D.1; have h6 := Int.emod_add_mul_ediv j D.1
  set a := (idx hk i).val; set b := (idx hk j).val
  have hD : i - j - (i / D.1 - j / D.1) * D.1 = a - b := by rw [h3, h4]; linear_combination -h5 + h6
  unfold S09.cyclicSeparation at h2
  dsimp only at h2
  rw [Nat.mod_eq_of_lt (show a < D.1 from hi)] at h2
  rcases (show a ≤ b ∨ b < a by omega) with hab | hab
  · have h7 : (b + D.1 - a) % D.1 = b - a := by
      rw [show b + D.1 - a = b - a + D.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h7] at h2
    rcases min_le_iff.1 h2 with h8 | h8
    · exact ⟨i / D.1 - j / D.1, by rw [hD, abs_le]; omega⟩
    · refine ⟨i / D.1 - j / D.1 - 1, ?_⟩
      rw [show i - j - (i / D.1 - j / D.1 - 1) * D.1 = i - j - (i / D.1 - j / D.1) * D.1 + D.1 by ring, hD, abs_le]
      omega
  · have h7 : (b + D.1 - a) % D.1 = b + D.1 - a := Nat.mod_eq_of_lt (by omega)
    rw [h7] at h2
    rcases min_le_iff.1 h2 with h8 | h8
    · refine ⟨i / D.1 - j / D.1 + 1, ?_⟩
      rw [show i - j - (i / D.1 - j / D.1 + 1) * D.1 = i - j - (i / D.1 - j / D.1) * D.1 - D.1 by ring, hD, abs_le]
      omega
    · exact ⟨i / D.1 - j / D.1, by rw [hD, abs_le]; omega⟩

theorem ringFlag_iff {i : ℕ} {b : Bool} {t} : ringFlag J i b = some t ↔ i < D.1 ∧ t = fl J hk i b := by
  unfold ringFlag
  by_cases hi : i < D.1 + 0
  · have h1 : (⟨i, hi⟩ : Fin (D.1 + 0)) = idx hk i := (idx_coe hk ⟨i, hi⟩).symm
    rw [dite_eq_left hi, h1, fl_symm h hk]
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨hi, e.symm⟩, fun e => e.2.symm⟩
  · rw [dite_eq_right hi]
    exact ⟨fun e => (by cases e), fun e => (hi e.1).elim⟩

#print axioms side_strip
#print axioms band_side
#print axioms band_pinch
#print axioms ringFlag_iff
end CriticalFK.P482
