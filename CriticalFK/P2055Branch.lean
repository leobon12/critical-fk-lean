import CriticalFK.P2055Visit
import CriticalFK.P2055Sharp
import CriticalFK.P1553Defs
import CriticalFK.P2038Law

/-! P2055, part 8: **branches on the sphere.** Life, trunk, sides, jumps, pieces, remnants and level lines of a caller and of its mate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Visit Met caller quantum branchOf rim source target)
open S07 (branchPath sidePath sideJump jumpComponent)
open P230 (fac RunScaled Rescaled fac_pos fac_coe)
open P701 (affineSphere)
open P1552 (life track side jump piece Agree Covers sideIx)
open P1553 (remnant aim height)

variable {z a : ℂ} {t : ℝ} {ha : a ≠ 0} {D D' : Data} {n n' : ℕ}

theorem aff_inj (ha : a ≠ 0) : Function.Injective (affineSphere z a) := by rw [← P1991.move_coe ha]; exact (P1991.move z a ha).injective
theorem pre_closure (ha : a ≠ 0) (A : Set Sph) : affineSphere z a ⁻¹' closure A = closure (affineSphere z a ⁻¹' A) := by
  rw [← P1991.move_coe ha]; exact Homeomorph.preimage_closure _ _
theorem eq_symm {x y : Sph} (h : affineSphere z a x = y) : x = (P1917.aff z a ha).symm y := aff_inj ha (by rw [h, aff_symm])
theorem pre_image {ι : Type*} (ha : a ≠ 0) {f g : ι → Sph} (h : ∀ i, affineSphere z a (f i) = g i) (A : Set ι) : f '' A = affineSphere z a ⁻¹' (g '' A) := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i).symm⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i, hi, aff_inj ha ((h i).trans e)⟩

section
variable (M : Mate t z ha D.1 D'.1 n n')
include M

theorem aim_mate (j : ℕ) : affineSphere z a (aim D' n' j) = aim D n j := by
  show affineSphere z a ((quantum D'.1 n').embed (target D'.1 n' j)) = _
  rw [M.embed_fwd, M.target]; rfl

theorem height_mate (j : ℕ) (σ : S07.Side) (i : ℕ) : height D' n' j σ i = rate t * height D n j σ i :=
  height_shr (f := fun _ => n') (V := ⟨n,j,0,∅,false,false,false,0⟩) M σ i

variable (R : Runs D.1 n)
include R

theorem life_mate (j : ℕ) : life D' n' j = rate t * life D n j := (M.path R j).1
theorem lt_life (j : ℕ) (u : ℝ≥0) : ((rate t * u : ℝ≥0) : ℝ≥0∞) < life D' n' j ↔ (u : ℝ≥0∞) < life D n j := (M.path R j).lt_life (rate_pos t) u
theorem trunk_mate (j : ℕ) (u : ℝ≥0) : (branchOf D'.1 n' j).exploration.geometry.trunk (rate t * u) = (branchOf D.1 n j).exploration.geometry.trunk u := (M.run R j).trunk u
theorem track_mate (j : ℕ) (u : ℝ≥0) : affineSphere z a (track D' n' j (rate t * u)) = track D n j u := by
  unfold P1552.track; rw [M.embed_fwd, trunk_mate M R]
theorem side_mate (j : ℕ) (σ : S07.Side) (u : ℝ≥0) : side D' n' j σ (rate t * u) = rate t * side D n j σ u := (M.path R j).side σ u
theorem jump_mate (j : ℕ) (σ : S07.Side) (u : ℝ≥0) : jump D' n' j σ (rate t * u) = rate t * jump D n j σ u := (M.path R j).jump (rate_pos t) σ u

theorem piece_mate (j : ℕ) (σ : S07.Side) (u : ℝ≥0) : piece D' n' j σ (rate t * u) = affineSphere z a ⁻¹' piece D n j σ u := by
  unfold P1552.piece
  cases h : jumpComponent (branchOf D.1 n j) u σ with
  | none => rw [M.component_none R j h]; rfl
  | some c =>
    obtain ⟨c', h1, h2⟩ := M.component R j h
    rw [h1]; dsimp only; rw [h2]; exact M.image _

theorem jump_ne (j : ℕ) (σ : S07.Side) (u : ℝ≥0) : jump D' n' j σ (rate t * u) ≠ 0 ↔ jump D n j σ u ≠ 0 := by
  rw [jump_mate M R, mul_ne_zero_iff_left (NNReal.coe_ne_zero.2 (rate_pos t).ne')]

theorem remnant_mate (j : ℕ) (u : ℝ≥0) : remnant D' n' j (rate t * u) = affineSphere z a ⁻¹' remnant D n j u := by
  unfold P1553.remnant
  rw [pre_closure ha]
  congr 1
  ext x
  simp only [mem_iUnion, mem_preimage, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨v, σ⟩, ⟨h1, h2, h3⟩, hx⟩
    obtain ⟨v, rfl⟩ := exists_rate t v
    rw [piece_mate M R] at hx
    exact ⟨(v,σ), ⟨(mul_lt_mul_iff_right₀ (rate_pos t)).1 h1, (lt_life M R j v).1 h2, (jump_ne M R j σ v).1 h3⟩, hx⟩
  · rintro ⟨⟨v, σ⟩, ⟨h1, h2, h3⟩, hx⟩
    exact ⟨(rate t * v,σ), ⟨(mul_lt_mul_iff_right₀ (rate_pos t)).2 h1, (lt_life M R j v).2 h2, (jump_ne M R j σ v).2 h3⟩, by rw [piece_mate M R]; exact hx⟩

theorem agree_mate (i j : ℕ) (r : ℝ≥0) : Agree D' n' i j (rate t * r) ↔ Agree D n i j r := by
  have hb := rate_pos t
  have hc : (rate t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hb.ne'
  have key (q : ℝ≥0) : (track D' n' i (rate t * q) = track D' n' j (rate t * q) ∧ ∀ σ, side D' n' i σ (rate t * q) - side D' n' i σ 0 = side D' n' j σ (rate t * q) - side D' n' j σ 0 ∧
      (0 < rate t * q → jump D' n' i σ (rate t * q) = jump D' n' j σ (rate t * q) ∧ piece D' n' i σ (rate t * q) = piece D' n' j σ (rate t * q))) ↔
      (track D n i q = track D n j q ∧ ∀ σ, side D n i σ q - side D n i σ 0 = side D n j σ q - side D n j σ 0 ∧ (0 < q → jump D n i σ q = jump D n j σ q ∧ piece D n i σ q = piece D n j σ q)) := by
    have s0 (k : ℕ) (σ : S07.Side) : side D' n' k σ 0 = rate t * side D n k σ 0 := by have := side_mate M R k σ 0; rwa [mul_zero] at this
    refine and_congr ?_ (forall_congr' fun σ => and_congr ?_ (imp_congr (mul_pos_iff_of_pos_left hb) (and_congr ?_ ?_)))
    · rw [← track_mate M R, ← track_mate M R]; exact (aff_inj ha).eq_iff.symm
    · rw [side_mate M R, side_mate M R, s0, s0, ← mul_sub, ← mul_sub]; exact mul_right_inj' hc
    · rw [jump_mate M R, jump_mate M R]; exact mul_right_inj' hc
    · rw [piece_mate M R, piece_mate M R]; exact (preimage_injective.2 (P1990.aff_surjective ha)).eq_iff
  constructor
  · exact fun h q hq => (key q).1 (h _ ((mul_le_mul_iff_right₀ hb).2 hq))
  · intro h q hq
    obtain ⟨q, rfl⟩ := exists_rate t q
    exact (key q).2 (h q ((mul_le_mul_iff_right₀ hb).1 hq))

end

/-- The branches of n are straight (`P2038`). -/
def Lines (D : Data) (n : ℕ) : Prop := ∀ j, target D.1 n j ∈ closure IGBlueprint.D ∧
  P2038.Straight (branchOf D.1 n j) (S10.branch dWin (caller D.1 n).node.mean (pt (source D.1 n)) (pt (target D.1 n j)) (unitScalar K13.depth (K13.alone D.1).1 0 n))

/-- **The trunk of the mate is a simple curve, its level line.** The order is read in the new chart from the old branch. -/
theorem level_mate (M : Mate t z ha D.1 D'.1 n n') (R : Runs D.1 n) (hQ : InjOn (quantum D.1 n).embed (closure IGBlueprint.D)) (L : Lines D n) : P2038.LevelOn D' n' := by
  have hQ' : InjOn (quantum D'.1 n').embed (closure IGBlueprint.D) := fun x hx y hy e => hQ hx hy (by rw [← M.embed_fwd, ← M.embed_fwd, e])
  have key := fun j => (L j).2.order hQ'
  have e (j : ℕ) : S11.fanPortion K13.depth (K13.alone D'.1) 0 n' (S11.targetPoint (K13.alone D'.1) 0 n' j) =
      (S10.branch dWin (caller D.1 n).node.mean (pt (source D.1 n)) (pt (target D.1 n j)) (unitScalar K13.depth (K13.alone D.1).1 0 n)).map (quantum D'.1 n').sphereMap := by
    have h1 : (quantum D'.1 n').inverse (S11.targetPoint (K13.alone D'.1) 0 n' j) = target D.1 n j := by
      show (quantum D'.1 n').inverse ((quantum D'.1 n').embed (target D'.1 n' j)) = _
      rw [M.target]; exact S11.QuantumChart.inverse_embed _ hQ' (L j).1
    show (S10.branch dWin (caller D'.1 n').node.mean (pt (source D'.1 n')) (pt ((quantum D'.1 n').inverse _)) (unitScalar K13.depth (K13.alone D'.1).1 0 n')).map _ = _
    rw [h1, M.twin.mean, M.source, M.scalar R.fits R.reads]; rfl
  have tr (j : ℕ) (u : ℝ≥0) : track D' n' j (rate t * u) = (quantum D'.1 n').embed ((branchOf D.1 n j).exploration.geometry.trunk u) := by
    unfold P1552.track; rw [trunk_mate M R]
  have hb := rate_pos t
  refine ⟨fun j => ?_, fun j => ?_, fun j x y => ?_⟩
  · have c : Continuous fun u : ℝ≥0 => (rate t)⁻¹ * u := by fun_prop
    have m : MapsTo (fun u : ℝ≥0 => (rate t)⁻¹ * u) {u | (u : ℝ≥0∞) < life D' n' j} {u | (u : ℝ≥0∞) < life D n j} := fun u hu => by
      refine (lt_life M R j _).1 ?_
      rwa [mul_inv_cancel_left₀ hb.ne']
    refine (ContinuousOn.comp (key j).1 c.continuousOn m).congr fun u _ => ?_
    show _ = (quantum D'.1 n').embed ((branchOf D.1 n j).exploration.geometry.trunk ((rate t)⁻¹ * u))
    rw [← tr, mul_inv_cancel_left₀ hb.ne']
  · intro u hu v hv h
    obtain ⟨u, rfl⟩ := exists_rate t u
    obtain ⟨v, rfl⟩ := exists_rate t v
    rw [tr, tr] at h
    rw [(key j).2.1 ((lt_life M R j u).1 hu) ((lt_life M R j v).1 hv) h]
  · unfold P1552.FanBefore
    rw [e]
    refine Iff.trans ?_ ((key j).2.2 x y)
    constructor
    · rintro ⟨u, v, h1, h2, h3, h4⟩
      obtain ⟨u, rfl⟩ := exists_rate t u
      obtain ⟨v, rfl⟩ := exists_rate t v
      exact ⟨u, v, (mul_le_mul_iff_right₀ hb).1 h1, (lt_life M R j v).1 h2, (tr j u).symm.trans h3, (tr j v).symm.trans h4⟩
    · rintro ⟨u, v, h1, h2, h3, h4⟩
      exact ⟨rate t * u, rate t * v, (mul_le_mul_iff_right₀ hb).2 h1, (lt_life M R j v).2 h2, (tr j u).trans h3, (tr j v).trans h4⟩

end CriticalFK.P2055
#print axioms CriticalFK.P2055.agree_mate
#print axioms CriticalFK.P2055.level_mate
#print axioms CriticalFK.P2055.remnant_mate
