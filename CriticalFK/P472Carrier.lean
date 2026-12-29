import CriticalFK.P472Model
import CriticalFK.P472Match
import CriticalFK.P472Attach
import CriticalFK.P149Skeleton
import CriticalFK.P112Basic

/-! P472, part 44: **the carrier map**. The physical data of an exploration (outer circle, trunk, disks with their labels) give one continuous map of
the closed skeleton of the auxiliary model, which has the prescribed value at every occurrence. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace CriticalFK.P472
open S07
open P144 (RadiusBounds flp plc model)

/-- The physical data: boundary values `β`, trunk `T`, disk charts `F` of regions `U`, labels `ℓ` on the circles of the disks. -/
structure Phys (v : CornerPath) (β : Side → ℝ → ℂ) (T : ℝ≥0 → ℂ) (F : ℕ → ℂ → ℂ) (U : ℕ → Set ℂ) (ℓ : ℕ → ℝ → ℂ) : Prop where
  reg : CornerRegular v
  pol : Polarity v
  link : ∀ u w : Occurrence v, Contact v u w → β u.val.1 u.val.2 = β w.val.1 w.val.2
  tip : ∀ t, ∀ u : Occurrence v, IsTipCopy v t u → β u.val.1 u.val.2 = T t
  tgt : ∀ u : Occurrence v, IsTargetCopy v u → β u.val.1 u.val.2 = T v.1.toNNReal
  trunk : ContinuousOn T (Icc 0 v.1.toNNReal)
  inj : InjOn T (Icc 0 v.1.toNNReal)
  le : ∀ u : Occurrence v, ‖β u.val.1 u.val.2‖ ≤ 1
  out_cont : ∀ a, ContinuousOn (β a) (Icc 0 1)
  out_unit : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ‖β a u‖ = 1
  out_all : ∀ z : ℂ, ‖z‖ = 1 → ∃ a, ∃ u ∈ Icc (0 : ℝ) 1, β a u = z
  out_eq : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a', ∀ u' ∈ Icc (0 : ℝ) 1, β a u = β a' u' → (a = a' ∧ u = u') ∨ (u = 0 ∧ u' = 0) ∨ (u = 1 ∧ u' = 1)
  cht : ∀ n j, jumpEnumeration v n = some j → P112.Cht (U n) (F n)
  sub : ∀ n j, jumpEnumeration v n = some j → U n ⊆ ball 0 1
  dis : ∀ n m j k, jumpEnumeration v n = some j → jumpEnumeration v m = some k → n ≠ m → Disjoint (U n) (U m)
  off : ∀ n j, jumpEnumeration v n = some j → ∀ u : Occurrence v, β u.val.1 u.val.2 ∉ U n
  lab_cont : ∀ n t a, jumpEnumeration v n = some (t, a) → ContinuousOn (ℓ n) (Icc (contourBefore v a t) (contourAfter v a t))
  lab_unit : ∀ n t a, jumpEnumeration v n = some (t, a) → ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), ‖ℓ n u‖ = 1
  lab_all : ∀ n t a, jumpEnumeration v n = some (t, a) → ∀ z : ℂ, ‖z‖ = 1 → ∃ u ∈ Icc (contourBefore v a t) (contourAfter v a t), ℓ n u = z
  lab_eq : ∀ n t a, jumpEnumeration v n = some (t, a) → ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t),
    ∀ w ∈ Icc (contourBefore v a t) (contourAfter v a t), ℓ n u = ℓ n w → u = w ∨
      ((u = contourBefore v a t ∨ u = contourAfter v a t) ∧ (w = contourBefore v a t ∨ w = contourAfter v a t))
  lab_end : ∀ n t a, jumpEnumeration v n = some (t, a) → ℓ n (contourBefore v a t) = ℓ n (contourAfter v a t)
  lab : ∀ n t a, jumpEnumeration v n = some (t, a) → ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), β a u = F n (ℓ n u)
  small : ∀ ε > 0, {n | (jumpEnumeration v n).isSome ∧ ∃ x ∈ closedBall (0 : ℂ) 1, ∃ y ∈ closedBall (0 : ℂ) 1, ε ≤ dist (F n x) (F n y)}.Finite

variable {v : CornerPath} {β : Side → ℝ → ℂ} {T : ℝ≥0 → ℂ} {F : ℕ → ℂ → ℂ} {U : ℕ → Set ℂ} {ℓ : ℕ → ℝ → ℂ} {R : ℕ → ℝ}

/-- A place of the front as an occurrence. -/
def ofr (hv : CornerRegular v) (h : RadiusBounds v R) (a : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Occurrence v :=
  ⟨(a, u), hu.1, hu.2.trans (P144.one_lt_end' hv h a).le⟩

theorem arc_eq (hv : CornerRegular v) (h : RadiusBounds v R) {a a' : Side} {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) :
    pl hv h a u = pl hv h a' u' ↔ (a = a' ∧ u = u') ∨ (u = 0 ∧ u' = 0) ∨ (u = 1 ∧ u' = 1) := by
  constructor
  · intro e
    rcases P144.place_eq hv h (u := ofr hv h a hu) (w := ofr hv h a' hu') e with e | ⟨s, h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg (fun q : Occurrence v => q.val.1) e, congrArg (fun q : Occurrence v => q.val.2) e⟩
    · have key : ∀ {b : Side} {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1), IsTipCopy v s (ofr hv h b hw) → w = 1 := fun {b w} hw k => by
        have k1 := P144.one_le_before hv b s
        have k2 := P144.before_le_after (v := v) (a := b) s
        rcases k.2 with e | e
        · have : w = contourBefore v b s := e
          linarith [hw.2]
        · have : w = contourAfter v b s := e
          linarith [hw.2]
      exact Or.inr (Or.inr ⟨key hu h1, key hu' h2⟩)
    · have key : ∀ {b : Side} {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1), IsTargetCopy v (ofr hv h b hw) → w = 0 := fun {b w} hw k => by
        rcases k with e | e
        · exact e
        · have : w = contourEnd v b := e
          linarith [hw.2, P144.one_lt_end' hv h b]
      exact Or.inr (Or.inl ⟨key hu h1, key hu' h2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [pl_arc hv h a hu, pl_arc hv h a' hu]; cases a <;> cases a' <;> simp [flp]
    · rw [pl_arc hv h a hu, pl_arc hv h a' hu]; cases a <;> cases a' <;> simp [flp]

theorem arc_all (hv : CornerRegular v) (h : RadiusBounds v R) {z : ℂ} (hz : ‖z‖ = 1) : ∃ a, ∃ u ∈ Icc (0 : ℝ) 1, pl hv h a u = z := by
  obtain ⟨u, h1, h2⟩ := P144.cover_arc hv h hz
  exact ⟨u.val.1, u.val.2, ⟨u.2.1, h1⟩, h2⟩

namespace Phys
variable (P : Phys v β T F U ℓ) (h : RadiusBounds v R)
include P

/-- The map outside. -/
theorem outer : ∃ H : ℂ ≃ₜ ℂ, (∀ z, ‖H z‖ = ‖z‖) ∧ ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, H (pl P.reg h a u) = β a u := by
  let φ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℂ := Sum.elim (fun u => pl P.reg h .left u) (fun u => pl P.reg h .right u)
  let ψ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → ℂ := Sum.elim (fun u => β .left u) (fun u => β .right u)
  have hφ : Continuous φ := ((pl_cont P.reg h _).comp continuous_subtype_val).sumElim ((pl_cont P.reg h _).comp continuous_subtype_val)
  have hψ : Continuous ψ := (P.out_cont _).domRestrict.sumElim (P.out_cont _).domRestrict
  have h1 : range φ = sphere 0 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨u | u, rfl⟩
      all_goals
        show ‖pl P.reg h _ _‖ = 1
        rw [pl_arc P.reg h _ u.2, P144.norm_flp]; exact Complex.norm_exp_ofReal_mul_I _
    · intro hz
      obtain ⟨a, u, hu, e⟩ := arc_all P.reg h hz
      cases a
      · exact ⟨Sum.inl ⟨u, hu⟩, e⟩
      · exact ⟨Sum.inr ⟨u, hu⟩, e⟩
  have h2 : range ψ = sphere 0 1 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨u | u, rfl⟩
      · exact P.out_unit _ _ u.2
      · exact P.out_unit _ _ u.2
    · intro hz
      obtain ⟨a, u, hu, e⟩ := P.out_all z hz
      cases a
      · exact ⟨Sum.inl ⟨u, hu⟩, e⟩
      · exact ⟨Sum.inr ⟨u, hu⟩, e⟩
  have h3 : ∀ a a' : Side, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, pl P.reg h a u = pl P.reg h a' u' ↔ β a u = β a' u' := fun a a' u hu u' hu' => by
    rw [arc_eq P.reg h hu hu']
    refine ⟨?_, P.out_eq a u hu a' u' hu'⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (P.tgt (ofr P.reg h a hu) (Or.inl rfl)).trans (P.tgt (ofr P.reg h a' hu) (Or.inl rfl)).symm
    · have k : ∀ b, IsTipCopy v 0 (ofr P.reg h b hu) := fun b => ⟨by simpa using P.reg.1, Or.inl (P144.before_zero b).symm⟩
      exact (P.tip 0 _ (k a)).trans (P.tip 0 _ (k a')).symm
  obtain ⟨H, k1, k2⟩ := exists_match hφ hψ h1 h2 (by
    rintro (x | x) (y | y)
    · exact h3 _ _ _ x.2 _ y.2
    · exact h3 _ _ _ x.2 _ y.2
    · exact h3 _ _ _ x.2 _ y.2
    · exact h3 _ _ _ x.2 _ y.2)
  refine ⟨H, k1, fun a u hu => ?_⟩
  cases a
  · exact k2 (Sum.inl ⟨u, hu⟩)
  · exact k2 (Sum.inr ⟨u, hu⟩)

/-- The map of one disk. -/
theorem inner {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, ‖H z‖ = ‖z‖) ∧ ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t),
      H ((pl P.reg h a u - tangentCenter v (model P.reg h) n) / ((R n / 2 : ℝ) : ℂ)) = ℓ n u := by
  have ht := (P144.jump_time P.reg hn).2
  have hR : 0 < R n / 2 := half_pos (h n _ hn).1
  have hR' : ((R n / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let φ : Icc (contourBefore v a t) (contourAfter v a t) → ℂ := fun u =>
    (pl P.reg h a u - tangentCenter v (model P.reg h) n) / ((R n / 2 : ℝ) : ℂ)
  have hφ : Continuous φ := (((pl_cont P.reg h a).comp continuous_subtype_val).sub continuous_const).div_const _
  have hψ := (P.lab_cont n t a hn).domRestrict
  obtain ⟨H, k1, k2⟩ := exists_match hφ hψ (by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨u, rfl⟩
      show ‖_ / _‖ = 1
      rw [norm_div, rim_on P.reg h hn u.2, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    · intro hz
      obtain ⟨u, hu, e⟩ := rim_all P.reg h hn (z := tangentCenter v (model P.reg h) n + ((R n / 2 : ℝ) : ℂ) * z) (by
        rw [add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le])
      refine ⟨⟨u, hu⟩, ?_⟩
      show (pl P.reg h a u - _) / _ = z
      rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hR']) (by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨u, rfl⟩; exact P.lab_unit n t a hn u u.2
    · intro hz
      obtain ⟨u, hu, e⟩ := P.lab_all n t a hn z hz
      exact ⟨⟨u, hu⟩, e⟩) (by
    intro x y
    show (_ - _) / _ = (_ - _) / _ ↔ ℓ n x = ℓ n y
    rw [div_left_inj' hR', sub_left_inj, rim_eq P.reg h ht x.2 y.2]
    refine ⟨?_, P.lab_eq n t a hn x x.2 y y.2⟩
    have e := P.lab_end n t a hn
    rintro (e1 | ⟨e1 | e1, e2 | e2⟩)
    · rw [e1]
    · rw [e1, e2]
    · rw [e1, e2, e]
    · rw [e1, e2, e]
    · rw [e1, e2])
  exact ⟨H, k1, fun u hu => k2 ⟨u, hu⟩⟩

end Phys
end CriticalFK.P472
