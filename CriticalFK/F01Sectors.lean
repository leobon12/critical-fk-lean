import CriticalFK.F01Coordinates

/-! Disjoint sectors about side interiors and the diamond obtained by unfolding
two paired sectors. No assumption that the two incident faces differ is used. -/

noncomputable section
open Set

namespace CriticalFK.F01

def EdgeSector (p : Triangle) : Prop := p.val.2 < p.val.1 ∧ p.val.1 + 2 * p.val.2 < 1

def SideSector (j : Fin 3) (p : Triangle) : Prop := EdgeSector (sideReparam j p)

theorem isOpen_edgeSector : IsOpen {p : Triangle | EdgeSector p} := by
  unfold EdgeSector
  exact (isOpen_lt (continuous_snd.comp continuous_subtype_val)
    (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).add
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))) continuous_const)

theorem isOpen_sideSector (j : Fin 3) : IsOpen {p : Triangle | SideSector j p} :=
  isOpen_edgeSector.preimage (sideReparam j).continuous

theorem sideSector_unique {i j : Fin 3} {p : Triangle}
    (hi : SideSector i p) (hj : SideSector j p) : i = j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (dsimp [SideSector, EdgeSector, sideReparam, rotateTriangle, Homeomorph.refl] at hi hj
       exfalso; linarith [hi.1, hi.2, hj.1, hj.2])

theorem edgeSector_not_corner {p : Triangle} (hp : EdgeSector p) : ¬ IsCorner p := by
  rintro ⟨j, rfl⟩
  fin_cases j <;> norm_num [EdgeSector, corner] at hp

theorem sideSector_not_corner {j : Fin 3} {p : Triangle} (hp : SideSector j p) :
    ¬ IsCorner p := (sideReparam_corner j p).not.mp (edgeSector_not_corner hp)

theorem sideSector_edge_iff (j : Fin 3) (t : Interval) :
    SideSector j (edge j t) ↔ 0 < t.val ∧ t.val < 1 := by
  unfold SideSector
  rw [sideReparam_edge]
  simp [EdgeSector, edge]

theorem sideSector_boundary {j : Fin 3} {p : Triangle} (hp : SideSector j p)
    (hn : ¬ IsInterior p) : ∃ t : Interval, p = edge j t := by
  obtain ⟨k, t, rfl⟩ := exists_edge_of_not_interior hn
  have ht := (edge_isCorner_iff k t).not.mp (sideSector_not_corner hp)
  have hs : SideSector k (edge k t) := (sideSector_edge_iff k t).mpr
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm (fun h => ht (Or.inl h))),
      lt_of_le_of_ne t.property.2 (fun h => ht (Or.inr h))⟩
  have hkj := sideSector_unique hs hp
  exact ⟨t, by rw [hkj]⟩

theorem sideSector_edge_side {j k : Fin 3} {t : Interval}
    (h : SideSector j (edge k t)) : j = k := by
  obtain ⟨u, hu⟩ := sideSector_boundary h (edge_not_interior k t)
  exact (edge_rep_unique hu (sideSector_not_corner h)).1.symm

theorem triangleCoord_sideReparam_edge (j : Fin 3) (t : Interval) :
    triangleCoord (sideReparam j (edge j t)) = (t.val : ℂ) := by
  rw [sideReparam_edge]
  simp [triangleCoord, edge]

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem sector_face_eq {s r : Fin n × Fin 3} {p q : Triangle}
    (hp : SideSector s.2 p) (hq : SideSector r.2 q)
    (he : P.face s.1 p = P.face r.1 q) :
    (s = r ∧ p = q) ∨
      (P.pair s = r ∧ triangleCoord (sideReparam s.2 p) =
        1 - triangleCoord (sideReparam r.2 q)) := by
  rcases (P.face_eq_iff_of_regular (sideSector_not_corner hp)).mp he with h | h
  · obtain ⟨hi, rfl⟩ := Prod.mk.inj h
    exact Or.inl ⟨Prod.ext hi (sideSector_unique hp hq), rfl⟩
  · obtain ⟨a, t, hx, hy⟩ := h
    have hpi : s.1 = a.1 := (Prod.mk.inj hx).1
    have hpe : p = edge a.2 t := congrArg Prod.snd hx
    have hqi : r.1 = (P.pair a).1 := (Prod.mk.inj hy).1
    have hqe : q = edge (P.pair a).2 (reverseParam t) := congrArg Prod.snd hy
    have hs : s = a := Prod.ext hpi (sideSector_edge_side (hpe ▸ hp))
    have hr : r = P.pair a := Prod.ext hqi (sideSector_edge_side (hqe ▸ hq))
    refine Or.inr ⟨by rw [hs, hr], ?_⟩
    rw [hs, hr, hpe, hqe, triangleCoord_sideReparam_edge, triangleCoord_sideReparam_edge]
    simp [reverseParam]

end SidePairing

def edgeDiamond : Set ℂ :=
  {z | Real.sqrt 3 * |z.im| < z.re ∧ z.re + Real.sqrt 3 * |z.im| < 1}

theorem isOpen_edgeDiamond : IsOpen edgeDiamond := by
  exact (isOpen_lt (continuous_const.mul Complex.continuous_im.abs) Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.add
      (continuous_const.mul Complex.continuous_im.abs)) continuous_const)

theorem diamond_one_sub {z : ℂ} (hz : z ∈ edgeDiamond) : 1 - z ∈ edgeDiamond := by
  simp only [edgeDiamond, mem_setOf_eq, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hz ⊢
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

def foldUpper (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem foldUpper_continuous : Continuous foldUpper := by
  have he : foldUpper = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [foldUpper]
  rw [he]
  fun_prop

theorem foldUpper_eq {z : ℂ} (hz : 0 ≤ z.im) : foldUpper z = z := by
  apply Complex.ext
  · rfl
  · exact abs_of_nonneg hz

theorem foldUpper_mem {z : ℂ} (hz : z ∈ edgeDiamond) : foldUpper z ∈ edgeDiamond := by
  simpa [edgeDiamond, foldUpper] using hz

theorem planeCoord_diamond_iff (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    planeCoord p ∈ edgeDiamond ↔ p.2 < p.1 ∧ p.1 + 2 * p.2 < 1 := by
  have hs : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change Real.sqrt 3 * |((p.1 : ℂ) + (p.2 : ℂ) * omega).im| <
    ((p.1 : ℂ) + (p.2 : ℂ) * omega).re ∧
    ((p.1 : ℂ) + (p.2 : ℂ) * omega).re +
    Real.sqrt 3 * |((p.1 : ℂ) + (p.2 : ℂ) * omega).im| < 1 ↔ _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, omega_re, Complex.add_im, Complex.mul_im, omega_im,
    add_zero, zero_add]
  rw [abs_of_nonneg (mul_nonneg hp (div_nonneg hs (by norm_num)))]
  have he : Real.sqrt 3 * (p.2 * (Real.sqrt 3 / 2)) = 3 * p.2 / 2 := by
    nlinarith [sq_nonneg (Real.sqrt 3 - p.2)]
  rw [he]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

theorem triangleCoord_mem_diamond (p : Triangle) :
    triangleCoord p ∈ edgeDiamond ↔ EdgeSector p :=
  planeCoord_diamond_iff p.val p.property.2.1

theorem diamond_upper_inverse {z : ℂ} (hz : z ∈ edgeDiamond) (hi : 0 ≤ z.im) :
    0 ≤ (planeCoord.symm z).1 ∧ 0 ≤ (planeCoord.symm z).2 ∧
      (planeCoord.symm z).1 + (planeCoord.symm z).2 ≤ 1 := by
  have hv : 0 ≤ (planeCoord.symm z).2 := by
    change 0 ≤ 2 * z.im / Real.sqrt 3
    positivity
  have hp := (planeCoord_diamond_iff (planeCoord.symm z) hv).mp
    (by simpa using hz)
  exact ⟨by linarith [hp.1], hv, by linarith [hp.2]⟩

/-- Fold either half of the diamond into the sector in the closed triangle. -/
def diamondTriangle (z : edgeDiamond) : Triangle :=
  ⟨planeCoord.symm (foldUpper z.val),
    diamond_upper_inverse (foldUpper_mem z.property) (abs_nonneg _)⟩

theorem diamondTriangle_coord (z : edgeDiamond) :
    triangleCoord (diamondTriangle z) = foldUpper z.val :=
  planeCoord.apply_symm_apply _

theorem diamondTriangle_sector (z : edgeDiamond) : EdgeSector (diamondTriangle z) := by
  apply (triangleCoord_mem_diamond _).mp
  rw [diamondTriangle_coord]
  exact foldUpper_mem z.property

theorem diamondTriangle_continuous : Continuous diamondTriangle := by
  unfold diamondTriangle
  exact (planeCoord.symm.continuous.comp
    (foldUpper_continuous.comp continuous_subtype_val)).subtype_mk _

def diamondFlip : edgeDiamond ≃ₜ edgeDiamond where
  toFun z := ⟨1 - z.val, diamond_one_sub z.property⟩
  invFun z := ⟨1 - z.val, diamond_one_sub z.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem diamond_real {t : ℝ} : (t : ℂ) ∈ edgeDiamond ↔ 0 < t ∧ t < 1 := by
  simp [edgeDiamond]

end CriticalFK.F01
