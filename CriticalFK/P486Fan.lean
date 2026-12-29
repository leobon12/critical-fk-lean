import CriticalFK.P84Triangle
import CriticalFK.P84Region

/-! P486: two surfaces glued from triangles, which contain the same disk with a collar. The collar of the first may have
additional wedges at the vertices of the disk. The relation `Rel` sends a point of the first collared disk to its place in the second. -/
noncomputable section
open Set Topology
namespace CriticalFK.P486
open ST1

abbrev II := unitInterval

/-- Triangles glued along sides. -/
structure Sheet (T X : Type) [TopologicalSpace X] where
  acr : Fin 3 → T → T
  inv : ∀ i t, acr i (acr i t) = t
  inc : T → Triangle → X
  cont : ∀ t, Continuous (inc t)
  glue : ∀ i t p, barycentric p i = 0 → inc (acr i t) p = inc t p
  lift : ∀ {Z : Type} (f : T → Triangle → Z), (∀ i t p, barycentric p i = 0 → f (acr i t) p = f t p) →
    ∀ {t p t' p'}, inc t p = inc t' p' → f t p = f t' p'

/-- Point of the cone in a triangle on the disk (base side `λ_f = 0`). -/
def tr (σ ρ : II) : Triangle := ⟨(2 * ρ.1 * σ.1 / 3, ρ.1 / 3), by
  have := σ.2.1; have := σ.2.2; have := ρ.2.1; have := ρ.2.2
  have h1 := mul_nonneg ρ.2.1 σ.2.1
  have h2 : ρ.1 * σ.1 ≤ 1 := by nlinarith
  change 0 ≤ 2 * ρ.1 * σ.1 / 3 ∧ 0 ≤ ρ.1 / 3 ∧ 2 * ρ.1 * σ.1 / 3 + ρ.1 / 3 ≤ 1
  refine ⟨by linarith, by linarith, by linarith⟩⟩
/-- Point of the cone in a wedge. -/
def we (σ ρ : II) : Triangle := ⟨(ρ.1 * σ.1 / 3, ρ.1 * (1 - σ.1) / 3), by
  have := σ.2.1; have := σ.2.2; have := ρ.2.1; have := ρ.2.2
  have h1 := mul_nonneg ρ.2.1 σ.2.1
  have h2 := mul_nonneg ρ.2.1 (sub_nonneg.2 σ.2.2)
  change 0 ≤ ρ.1 * σ.1 / 3 ∧ 0 ≤ ρ.1 * (1 - σ.1) / 3 ∧ ρ.1 * σ.1 / 3 + ρ.1 * (1 - σ.1) / 3 ≤ 1
  refine ⟨by linarith, by linarith, by linarith⟩⟩

theorem tr_cont : Continuous fun q : II × II => tr q.1 q.2 := by unfold tr; fun_prop
theorem we_cont : Continuous fun q : II × II => we q.1 q.2 := by unfold we; fun_prop

def ori (j : ℕ) (σ : II) : II := if Even j then unitInterval.symm σ else σ
theorem ori_cont (j : ℕ) : Continuous (ori j) := by
  unfold ori; split_ifs <;> fun_prop

/-- The triangle number `j` of a fan with last number `L`, passed from one end of the fan to the other. -/
def cpt (L j : ℕ) (σ ρ : II) : Triangle := if j = 0 ∨ j = L then tr (ori j σ) ρ else we (ori j σ) ρ

theorem cpt_cont (L j : ℕ) : Continuous fun q : II × II => cpt L j q.1 q.2 := by
  unfold cpt
  split_ifs
  · exact tr_cont.comp (((ori_cont j).comp continuous_fst).prodMk continuous_snd)
  · exact we_cont.comp (((ori_cont j).comp continuous_fst).prodMk continuous_snd)

theorem cpt_apex (L j : ℕ) (σ : II) : cpt L j σ 0 = triangleCorner 0 := by
  unfold cpt
  split_ifs <;> exact Subtype.ext (Prod.ext (by simp [tr, we, triangleCorner]) (by simp [tr, we, triangleCorner]))

/-- Concatenation of finitely many squares. -/
theorem concat {Z : Type} [TopologicalSpace Z] (c : ℕ → II → II → Z) (hc : ∀ j, Continuous fun q : II × II => c j q.1 q.2)
    (n : ℕ) (h : ∀ j < n, ∀ ρ, c j 1 ρ = c (j+1) 0 ρ) :
    ∃ C : ℝ → II → Z, (Continuous fun q : ℝ × II => C q.1 q.2) ∧ ∀ j ≤ n, ∀ σ ρ : II, C (j + σ.1) ρ = c j σ ρ := by
  induction n with
  | zero =>
    refine ⟨fun s ρ => c 0 (projIcc 0 1 zero_le_one s) ρ,
      (hc 0).comp (f := fun q : ℝ × II => (projIcc 0 1 zero_le_one q.1, q.2))
        ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd), fun j hj σ ρ => ?_⟩
    obtain rfl : j = 0 := by omega
    simp only [Nat.cast_zero, zero_add]
    rw [projIcc_val]
  | succ n ih =>
    obtain ⟨C, h1, h2⟩ := ih fun j hj => h j (by omega)
    have h3 : ∀ ρ, C (n+1) ρ = c (n+1) 0 ρ := fun ρ => by
      have := h2 n le_rfl 1 ρ
      rw [h n (by omega)] at this
      exact this
    classical
    refine ⟨fun s ρ => if s ≤ n+1 then C s ρ else c (n+1) (projIcc 0 1 zero_le_one (s - (n+1))) ρ, ?_,
      fun j hj σ ρ => ?_⟩
    · refine Continuous.if_le h1 ((hc (n+1)).comp
        (f := fun q : ℝ × II => (projIcc 0 1 zero_le_one (q.1 - (n+1)), q.2)) ((continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd))
        continuous_fst continuous_const ?_
      rintro ⟨s, ρ⟩ hs
      simp only at hs ⊢
      rw [hs, sub_self, h3]
      congr 1
      exact (projIcc_left (h := zero_le_one (α := ℝ))).symm
    · rcases Nat.lt_or_ge n j with hj' | hj'
      · obtain rfl : j = n+1 := by omega
        have hσ := σ.2.1
        push_cast
        by_cases h0 : σ.1 = 0
        · rw [h0, add_zero, ite_eq_left le_rfl, h3]
          congr 1; exact Subtype.ext h0.symm
        · have : ¬ ((n:ℝ)+1+σ.1 ≤ n+1) := by
            have := lt_of_le_of_ne hσ (Ne.symm h0); linarith
          rw [ite_eq_right this, add_sub_cancel_left, projIcc_val]
      · have : ((j:ℝ)+σ.1 ≤ n+1) := by
          have := σ.2.2; have : (j:ℝ) ≤ n := by exact_mod_cast hj'
          linarith
        simp only [ite_eq_left this]
        exact h2 j hj' σ ρ

/-- The disk with its collar in a sheet: the flags `inl a` of the disk, the two flags `inr (b, _)` of the triangle on the boundary
dart `b`, and the fan from the triangle at `b` to the triangle at `nx b`. -/
structure Fan {T X : Type} [TopologicalSpace X] (S : Sheet T X) (K B : Type) (nx : B → B)
    (st : Fin 3 → K ⊕ (B × Bool) → K ⊕ (B × Bool)) where
  fl : K ⊕ (B × Bool) → T
  inj : Function.Injective fl
  step : ∀ i q, (i = 1 → q.isLeft) → S.acr i (fl q) = fl (st i q)
  m : B → ℕ
  arc : B → ℕ → T
  first : ∀ b, arc b 0 = fl (.inr (b, true))
  last : ∀ b, arc b (2 * m b + 1) = fl (.inr (nx b, false))
  next : ∀ b j, j ≤ 2 * m b → arc b (j+1) = S.acr (if Even j then 1 else 2) (arc b j)
  new : ∀ b j q, 1 ≤ j → j ≤ 2 * m b → arc b j ≠ fl q
  arc_inj : ∀ b j b' j', 1 ≤ j → j ≤ 2 * m b → 1 ≤ j' → j' ≤ 2 * m b' → arc b j = arc b' j' → b = b' ∧ j = j'

/-- The common structure of the disk. -/
structure Core {K B : Type} (nx : B → B) (st : Fin 3 → K ⊕ (B × Bool) → K ⊕ (B × Bool)) : Prop where
  nx_inj : Function.Injective nx
  nx_surj : Function.Surjective nx
  zero : ∀ b x, st 0 (.inr (b, x)) = .inr (b, !x)
  base : ∀ i a y, st i (.inl a) = .inr y → i = 2

variable {T X T' Y K B : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Sheet T X} {S' : Sheet T' Y}
  {nx : B → B} {st : Fin 3 → K ⊕ (B × Bool) → K ⊕ (B × Bool)}

namespace Fan

theorem cpt_link (L j : ℕ) (hL : ¬ Even L) (hj : j < L) (ρ : II) :
    barycentric (cpt L j 1 ρ) (if Even j then 1 else 2) = 0 ∧ cpt L (j+1) 0 ρ = cpt L j 1 ρ := by
  have he : Even (j+1) ↔ ¬ Even j := by simp [Nat.even_add_one]
  by_cases h : Even j
  · have h1 : j + 1 ≠ 0 := by omega
    have h2 : j ≠ L := by omega
    have key : ∀ σ : II, σ.1 = 0 → we σ ρ = tr σ ρ := fun σ hσ => Subtype.ext (Prod.ext
      (by simp [tr, we, hσ]) (by simp [tr, we, hσ]))
    have e1 : ori j 1 = 0 := by simp [ori, h]
    have e2 : ori (j+1) 0 = 0 := by simp [ori, he, h]
    have e3 : cpt L j 1 ρ = tr 0 ρ := by
      unfold cpt; rw [e1]; split_ifs <;> first | rfl | exact key 0 rfl
    have e4 : cpt L (j+1) 0 ρ = tr 0 ρ := by
      unfold cpt; rw [e2]; split_ifs <;> first | rfl | exact key 0 rfl
    refine ⟨?_, e4.trans e3.symm⟩
    rw [e3, ite_eq_left h]
    simp [tr, P84.bary_one]
  · have h0 : j ≠ 0 := by rintro rfl; exact h (by simp)
    have h1 : ¬ (j + 1 = 0 ∨ j + 1 = L) := by
      rintro (h1 | h1)
      · omega
      · exact hL (h1 ▸ he.2 h)
    have h2 : ¬ (j = 0 ∨ j = L) := by omega
    have e1 : ori j 1 = 1 := by simp [ori, h]
    have e2 : ori (j+1) 0 = 1 := by simp [ori, he, h]
    unfold cpt
    rw [ite_eq_right h1, ite_eq_right h2, e1, e2, ite_eq_right h]
    exact ⟨by simp [we, P84.bary_two], rfl⟩

theorem odd_last (m : ℕ) : ¬ Even (2 * m + 1) := by simp

/-- The whole fan at a vertex as a continuous square. -/
theorem exists_sweep (F : Fan S K B nx st) (b : B) : ∃ C : ℝ → II → X, (Continuous fun q : ℝ × II => C q.1 q.2) ∧
    ∀ j ≤ 2 * F.m b + 1, ∀ σ ρ : II, C ((j + σ.1) / (2 * F.m b + 2)) ρ = S.inc (F.arc b j) (cpt (2 * F.m b + 1) j σ ρ) := by
  obtain ⟨C, h1, h2⟩ := concat (fun j σ ρ => S.inc (F.arc b j) (cpt (2 * F.m b + 1) j σ ρ))
    (fun j => (S.cont _).comp (cpt_cont _ j)) (2 * F.m b + 1) (fun j hj ρ => by
      obtain ⟨h3, h4⟩ := cpt_link (2 * F.m b + 1) j (odd_last _) hj ρ
      rw [h4, F.next b j (by omega), S.glue _ _ _ h3])
  refine ⟨fun s ρ => C (s * (2 * F.m b + 2)) ρ, h1.comp
    (f := fun q : ℝ × II => (q.1 * (2 * F.m b + 2), q.2)) (by fun_prop), fun j hj σ ρ => ?_⟩
  have : (0:ℝ) < 2 * F.m b + 2 := by positivity
  simp only
  rw [div_mul_cancel₀ _ this.ne', h2 j hj]

def sweep (F : Fan S K B nx st) (b : B) : ℝ → II → X := (F.exists_sweep b).choose
theorem sweep_cont (F : Fan S K B nx st) (b : B) : Continuous fun q : ℝ × II => F.sweep b q.1 q.2 :=
  (F.exists_sweep b).choose_spec.1
theorem sweep_eq (F : Fan S K B nx st) (b : B) {j : ℕ} (hj : j ≤ 2 * F.m b + 1) (σ ρ : II) :
    F.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ = S.inc (F.arc b j) (cpt (2 * F.m b + 1) j σ ρ) :=
  (F.exists_sweep b).choose_spec.2 j hj σ ρ

/-- Every point of the sweep is in one of the triangles. -/
theorem sweep_cell (F : Fan S K B nx st) (b : B) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ j ≤ 2 * F.m b + 1, ∃ σ : II, s = (j + σ.1) / (2 * F.m b + 2) := by
  have hp : (0:ℝ) < 2 * F.m b + 2 := by positivity
  have hs : 0 ≤ s * (2 * F.m b + 2) := by positivity
  have hs1 : s * (2 * F.m b + 2) ≤ 2 * F.m b + 2 := by nlinarith
  rcases Nat.lt_or_ge ⌊s * (2 * F.m b + 2)⌋₊ (2 * F.m b + 2) with h | h
  · refine ⟨⌊s * (2 * F.m b + 2)⌋₊, by omega, ⟨s * (2 * F.m b + 2) - ⌊s * (2 * F.m b + 2)⌋₊, ?_, ?_⟩, ?_⟩
    · linarith [Nat.floor_le hs]
    · linarith [Nat.lt_floor_add_one (s * (2 * F.m b + 2))]
    · rw [eq_div_iff hp.ne']; simp
  · refine ⟨2 * F.m b + 1, le_rfl, 1, ?_⟩
    have h2 : (2 * F.m b + 2 : ℝ) ≤ s * (2 * F.m b + 2) := by
      have := Nat.floor_le hs
      have h3 : ((2 * F.m b + 2 : ℕ) : ℝ) ≤ ⌊s * (2 * F.m b + 2)⌋₊ := by exact_mod_cast h
      push_cast at h3; linarith
    rw [eq_div_iff hp.ne']
    push_cast
    have h3 : ((1 : II) : ℝ) = 1 := rfl
    linarith

theorem sweep_zero (F : Fan S K B nx st) (b : B) (ρ : II) : F.sweep b 0 ρ = S.inc (F.fl (.inr (b, true))) (tr 1 ρ) := by
  have h := F.sweep_eq b (Nat.zero_le _) 0 ρ
  have h3 : ((0 : II) : ℝ) = 0 := rfl
  rw [h3, Nat.cast_zero, add_zero, zero_div] at h
  rw [h, F.first]
  simp [cpt, ori]

theorem sweep_one (F : Fan S K B nx st) (b : B) (ρ : II) : F.sweep b 1 ρ = S.inc (F.fl (.inr (nx b, false))) (tr 1 ρ) := by
  have h := F.sweep_eq b le_rfl 1 ρ
  have hp : (0:ℝ) < 2 * F.m b + 2 := by positivity
  have e : (((2 * F.m b + 1 : ℕ) : ℝ) + (1 : II).1) / (2 * F.m b + 2) = 1 := by
    rw [div_eq_one_iff_eq hp.ne']; push_cast
    have h3 : ((1 : II) : ℝ) = 1 := rfl
    linarith
  rw [e] at h
  rw [h, F.last]
  simp [cpt, ori]

/-- The apex. -/
theorem sweep_apex (F : Fan S K B nx st) (b : B) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    F.sweep b s 0 = S.inc (F.fl (.inr (b, true))) (triangleCorner 0) := by
  have h2 : ∀ j ≤ 2 * F.m b + 1, S.inc (F.arc b j) (triangleCorner 0) = S.inc (F.fl (.inr (b, true))) (triangleCorner 0) := by
    intro j hj
    induction j with
    | zero => rw [F.first]
    | succ j ih =>
      rw [F.next b j (by omega), S.glue _ _ _ ?_, ih (by omega)]
      split_ifs <;> simp [triangleCorner, P84.bary_one, P84.bary_two]
  obtain ⟨j, hj, σ, rfl⟩ := F.sweep_cell b h0 h1
  rw [F.sweep_eq b hj, cpt_apex, h2 j hj]

end Fan

/-- The point `p` of the triangle `t` of the first collared disk goes to `z` in the second. -/
inductive Rel (F : Fan S K B nx st) (F' : Fan S' K B nx st) : T → Triangle → Y → Prop
  | core (a : K) (p : Triangle) : Rel F F' (F.fl (.inl a)) p (S'.inc (F'.fl (.inl a)) p)
  | side (b : B) (x : Bool) (p : Triangle) (hp : 2 * p.val.2 ≤ p.val.1) :
      Rel F F' (F.fl (.inr (b, x))) p (S'.inc (F'.fl (.inr (b, x))) p)
  | fan (b : B) (j : ℕ) (hj : j ≤ 2 * F.m b + 1) (σ ρ : II) :
      Rel F F' (F.arc b j) (cpt (2 * F.m b + 1) j σ ρ) (F'.sweep b ((j + σ.1) / (2 * F.m b + 2)) ρ)

end CriticalFK.P486
