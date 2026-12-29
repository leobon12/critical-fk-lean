import CriticalFK.P182Equiv
import CriticalFK.P73SplitPeriods

/-! The mirror image of a disk, rooted anywhere on the boundary: the order of the
boundary is reversed, vertices stay the same. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open Equiv Function P73 P182

theorem app_inv {D : Type} (f : Perm D) (a : D) : f ((f⁻¹ : Perm D) a) = a := f.apply_symm_apply a
theorem inv_app {D : Type} (f : Perm D) (a : D) : (f⁻¹ : Perm D) (f a) = a := f.symm_apply_apply a

theorem period_inv {D : Type} (f : Perm D) (a : D) :
    minimalPeriod (f⁻¹ : Perm D) a = minimalPeriod f a := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change (f⁻¹ : Perm D)^[n] a = a ↔ f^[n] a = a
  rw [← Perm.coe_pow, ← Perm.coe_pow, inv_pow, Perm.inv_eq_iff_eq, eq_comm]

variable {D : Type} (M : Raw D)

/-- The point before the boundary occurrence `N`. -/
def before (N : ℕ) : D := (M.f⁻¹ : Perm D) (M.f^[N] M.r)

def mirror (N : ℕ) : Raw D where
  f := M.e * M.f⁻¹ * M.e
  e := M.e
  A := M.A
  r := M.e (before M N)
  ee := M.ee
  ne := M.ne
  Ae := M.Ae

theorem mirror_f (N : ℕ) (a : D) : (mirror M N).f (M.e a) = M.e ((M.f⁻¹ : Perm D) a) := by
  change M.e ((M.f⁻¹ : Perm D) (M.e (M.e a))) = _
  rw [M.ee]

theorem mirror_v (N : ℕ) : (mirror M N).v = M.v⁻¹ := by
  ext1 a
  rw [Raw.v_apply, Perm.eq_inv_iff_eq, Raw.v_apply]
  change M.f (M.e (M.e ((M.f⁻¹ : Perm D) (M.e (M.e a))))) = a
  rw [M.ee, M.ee, app_inv]

theorem mirror_iter (N s : ℕ) :
    (mirror M N).f^[s] (mirror M N).r = M.e ((M.f⁻¹ : Perm D)^[s] (before M N)) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iterate_succ_apply', iterate_succ_apply', ih, mirror_f]

theorem inv_iter {f : Perm D} (N s : ℕ) (h : s ≤ N) (a : D) :
    (f⁻¹ : Perm D)^[s] (f^[N] a) = f^[N - s] a := by
  rw [← Perm.coe_pow, inv_pow, Perm.inv_eq_iff_eq, Perm.coe_pow, ← iterate_add_apply]
  congr 1; omega

theorem flip_same (a : D) : M.v.SameCycle (M.e a) (M.f a) := by
  have h : M.v (M.e a) = M.f a := by rw [Raw.v_apply, M.ee]
  rw [← h]; exact Perm.SameCycle.rfl.apply_right

/-- The occurrence `s` of the mirror image is the occurrence `N - s`. -/
theorem mirror_vertex [Finite D] (N s : ℕ) (h : s ≤ N) :
    M.v.SameCycle ((mirror M N).f^[s] (mirror M N).r) (M.f^[N - s] M.r) := by
  rw [mirror_iter, ← inv_iter N s h]
  have h2 := flip_same M ((M.f⁻¹ : Perm D)^[s] (before M N))
  have h3 : M.f ((M.f⁻¹ : Perm D)^[s] (before M N)) = (M.f⁻¹ : Perm D)^[s] (M.f^[N] M.r) := by
    rw [before, ← iterate_succ_apply, iterate_succ_apply', app_inv]
  rwa [h3] at h2

theorem mirror_beq [Finite D] (N s t : ℕ) (hs : s ≤ N) (ht : t ≤ N) :
    (mirror M N).beq s t ↔ M.beq (N - s) (N - t) := by
  unfold Raw.beq
  rw [mirror_v, Perm.sameCycle_inv]
  exact ⟨fun h => (mirror_vertex M N s hs).symm.trans (h.trans (mirror_vertex M N t ht)),
    fun h => (mirror_vertex M N s hs).trans (h.trans (mirror_vertex M N t ht).symm)⟩

theorem before_same [Finite D] (N : ℕ) : M.f.SameCycle M.r (before M N) := by
  refine (sameCycle_iterate M.f M.r N).trans (Perm.SameCycle.symm ?_)
  have h : M.f.SameCycle (before M N) (M.f (before M N)) := Perm.SameCycle.rfl.apply_right
  rwa [before, app_inv] at h

theorem mirror_same [Finite D] (N : ℕ) (a : D) :
    (mirror M N).f.SameCycle (mirror M N).r (M.e a) ↔ M.f.SameCycle M.r a := by
  have h : (mirror M N).f = M.e * M.f⁻¹ * M.e⁻¹ := by
    have : M.e⁻¹ = M.e := by ext1 a; rw [Perm.inv_eq_iff_eq, M.ee]
    rw [this]; rfl
  have h1 : (mirror M N).f.SameCycle (M.e (before M N)) (M.e a) ↔
      M.f.SameCycle (before M N) a := by
    rw [h, Perm.sameCycle_conj, inv_app, inv_app, Perm.sameCycle_inv]
  exact h1.trans ⟨(before_same M N).trans, (before_same M N).symm.trans⟩

theorem mirror_isDisk [Finite D] {p : ℕ} (h : M.IsDisk p) (N : ℕ) : (mirror M N).IsDisk p where
  conn := by
    intro S hr hf he
    have hb : ∀ a, S a → S ((M.f⁻¹ : Perm D) a) := by
      intro a ha
      have h1 := he _ (hf _ (he _ ha))
      change S (M.e ((mirror M N).f (M.e a))) at h1
      rwa [mirror_f, M.ee] at h1
    have hc : ∀ {a b}, M.f.SameCycle a b → S a → S b := fun hab ha =>
      closed_sameCycle M.f⁻¹ S hb (Perm.sameCycle_inv.mpr hab) ha
    refine h.conn S ?_ (fun a ha => hc Perm.SameCycle.rfl.apply_right ha) he
    have h1 := he _ hr
    change S (M.e (M.e _)) at h1
    rw [M.ee] at h1
    exact hc (before_same M N).symm h1
  euler := by
    rw [mirror_v, P73.cycleCount_inv,
      ← cycleCount_congr (M.f⁻¹) (mirror M N).f M.e (fun a => (mirror_f M N a).symm), P73.cycleCount_inv]
    exact h.euler
  per := by
    refine (minimalPeriod_congr (M.f⁻¹) (mirror M N).f M.e
      (fun a => (mirror_f M N a).symm) (before M N)).trans ?_
    rw [period_inv, ← h.per, ← cycleSize_eq_period, ← cycleSize_eq_period]
    exact cycleSize_sameCycle M.f (before_same M N).symm
  bd a ha := by
    rw [← M.ee a, mirror_same] at ha
    exact fun h1 => h.bd _ ha ((M.Ae a).mpr h1)
  tri a ha := by
    rw [← M.ee a, mirror_same] at ha
    obtain ⟨h1, h2⟩ := h.tri _ ha
    have e1 : (M.f⁻¹ : Perm D) (M.e a) = M.f (M.f (M.e a)) := by
      rw [Perm.inv_eq_iff_eq, h1]
    have e2 : (M.f⁻¹ : Perm D) (M.f (M.f (M.e a))) = M.f (M.e a) := inv_app _ _
    have g1 : (mirror M N).f a = M.e (M.f (M.f (M.e a))) := by
      have := mirror_f M N (M.e a); rwa [M.ee, e1] at this
    have g2 : (mirror M N).f ((mirror M N).f a) = M.e (M.f (M.e a)) := by
      rw [g1, mirror_f, e2]
    have g3 : (mirror M N).f ((mirror M N).f ((mirror M N).f a)) = a := by
      rw [g2, mirror_f, inv_app, M.ee]
    refine ⟨g3, ?_⟩
    rw [g2, g1]
    change (M.A a ∧ M.A (M.e _) ∧ ¬ M.A (M.e _)) ∨ (M.A a ∧ ¬ M.A (M.e _) ∧ M.A (M.e _)) ∨
      (¬ M.A a ∧ M.A (M.e _) ∧ M.A (M.e _))
    rw [M.Ae, M.Ae]
    rw [M.Ae] at h2
    tauto
  col := by
    obtain ⟨c, hc⟩ := h.col
    have h1 : ∀ a, c ((M.v⁻¹ : Perm D) a) = c a := by
      intro a
      have := hc.1 ((M.v⁻¹ : Perm D) a)
      rw [app_inv] at this; exact this.symm
    refine ⟨c, ?_, hc.2.1, ?_⟩
    · intro a; rw [mirror_v]; exact h1 a
    · change c (M.e (before M N)) = true
      have h2 := hc.1 (M.e (before M N))
      rw [Raw.v_apply, M.ee, before, app_inv, M.color_boundary h hc] at h2
      exact h2.symm

/-- Reversal of the boundary order. -/
theorem exists_mirror {p : ℕ} (D : S03.Disk p) (N : ℕ) : ∃ D' : S03.Disk p, ∀ s ≤ N, ∀ t ≤ N,
    (S09.boundaryEqual D' s t ↔ S09.boundaryEqual D (N - s) (N - t)) := by
  cases D with
  | inl u => exact ⟨.inl u, fun _ _ _ _ => Iff.rfl⟩
  | inr T =>
    obtain ⟨E, ⟨i⟩⟩ := rawD_surjective _ (mirror_isDisk (rawD T) (rawD_isDisk T) N)
    refine ⟨.inr E, fun s hs t ht => ?_⟩
    rw [← rawD_beq, ← rawD_beq, ← i.beq_iff]
    exact mirror_beq _ N s t hs ht

theorem separation_symm {p i j : ℕ} (hi : i < p) (hj : j < p) :
    S09.cyclicSeparation p i j = S09.cyclicSeparation p j i := by
  unfold S09.cyclicSeparation
  simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  rcases lt_trichotomy i j with h | h | h
  · rw [show j + p - i = (j - i) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j - i < p by omega), Nat.mod_eq_of_lt (show i + p - j < p by omega)]
    omega
  · subst h; rfl
  · rw [show i + p - j = (i - j) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - j < p by omega), Nat.mod_eq_of_lt (show j + p - i < p by omega)]
    omega

theorem mod_reflect {p k s : ℕ} (hs : s < p) :
    (k + p - s) % p = if s ≤ k % p then k % p - s else k % p + p - s := by
  have hk := Nat.div_add_mod k p
  have hk' : k % p < p := Nat.mod_lt _ (by omega)
  set q := k / p
  set m := k % p
  split_ifs with h
  · rw [show k + p - s = (m - s) + p * (q + 1) by rw [Nat.mul_add]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [show k + p - s = (m + p - s) + p * q by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem separation_reflect {p k s t : ℕ} (hs : s < p) (ht : t < p) :
    S09.cyclicSeparation p ((k + p - s) % p) ((k + p - t) % p) = S09.cyclicSeparation p s t := by
  have hm : k % p < p := Nat.mod_lt _ (by omega)
  rw [mod_reflect hs, mod_reflect ht]
  generalize k % p = m at hm
  have key : ∀ u v, u < p → v < p → S09.cyclicSeparation p u v =
      if u ≤ v then min (v - u) (p - (v - u)) else min (v + p - u) (u - v) := by
    intro u v hu hv
    unfold S09.cyclicSeparation
    simp only [Nat.mod_eq_of_lt hu]
    split_ifs with h
    · rw [show v + p - u = v - u + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show v + p - u < p by omega)]
      congr 1; omega
  rw [key _ _ (by split_ifs <;> omega) (by split_ifs <;> omega), key _ _ hs ht]
  split_ifs <;> omega

/-- The mirror image rooted at the occurrence `k` has no larger pinch. -/
theorem exists_reflect {p : ℕ} (D : S03.Disk p) (k : ℕ) : ∃ D' : S03.Disk p,
    (∀ s < p, ∀ t < p, (S09.boundaryEqual D' s t ↔
      S09.boundaryEqual D ((k + p - s) % p) ((k + p - t) % p))) ∧
    ∀ ε : ℝ, D' ∈ S09.pinchEvent p ε → D ∈ S09.pinchEvent p ε := by
  obtain ⟨D', h⟩ := exists_mirror D (k + p)
  have h1 : ∀ s < p, ∀ t < p, (S09.boundaryEqual D' s t ↔
      S09.boundaryEqual D ((k + p - s) % p) ((k + p - t) % p)) := by
    intro s hs t ht
    rw [h s (by omega) t (by omega)]
    exact P182.boundaryEqual_mod _ _ _
  refine ⟨D', h1, fun ε hε => ?_⟩
  refine le_trans (α := ℝ) hε ?_
  have h2 : S09.maximalPinch D' ≤ S09.maximalPinch D := by
    refine Finset.sup_le fun ij hij => ?_
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    split_ifs with hb
    · have hp : 0 < p := by omega
      have h3 := Finset.le_sup (s := (Finset.range p).product (Finset.range p))
        (f := fun ij : ℕ × ℕ => if S09.boundaryEqual D ij.1 ij.2 then
          S09.cyclicSeparation p ij.1 ij.2 else 0)
        (b := ((k + p - ij.1) % p, (k + p - ij.2) % p))
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hp),
          Finset.mem_range.2 (Nat.mod_lt _ hp)⟩)
      simp only [(h1 _ hi _ hj).1 hb, ite_true, separation_reflect hi hj] at h3
      exact h3
    · exact Nat.zero_le _
  exact_mod_cast h2

#print axioms exists_reflect
end CriticalFK.P487
