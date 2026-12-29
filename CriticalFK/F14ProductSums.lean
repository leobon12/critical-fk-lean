import CriticalFK.F14Rebuild
import CriticalFK.F14DiskWeights

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def tupleWeight {A B : Type*} (f : A → B → ℝ≥0∞) : List A → List B → ℝ≥0∞
  | [], [] => 1
  | a :: as, b :: bs => f a b * tupleWeight f as bs
  | _, _ => 0

theorem tsum_list_cons {B : Type*} (f : List B → ℝ≥0∞) (h : f [] = 0) :
    ∑' bs, f bs = ∑' b, ∑' bs, f (b :: bs) := by
  have hi : Function.Injective (fun x : B × List B => x.1 :: x.2) := by
    intro x y hxy
    exact Prod.ext (List.cons.inj hxy).1 (List.cons.inj hxy).2
  rw [← ENNReal.tsum_prod]
  symm
  apply hi.tsum_eq
  intro bs hbs
  cases bs with
  | nil => exact (hbs h).elim
  | cons b bs => exact ⟨(b, bs), rfl⟩

theorem tsum_tupleWeight {A B : Type*} (f : A → B → ℝ≥0∞) (as : List A) :
    ∑' bs, tupleWeight f as bs = (as.map (fun a => ∑' b, f a b)).prod := by
  induction as with
  | nil =>
    rw [tsum_eq_single ([] : List B)]
    · rfl
    · intro bs hbs
      cases bs with
      | nil => exact (hbs rfl).elim
      | cons b bs => rfl
  | cons a as ih =>
    rw [tsum_list_cons _ rfl]
    simp only [tupleWeight, ENNReal.tsum_mul_left, ih,
      ENNReal.tsum_mul_right, List.map_cons, List.prod_cons]

noncomputable def perimeterWeight (p : ℕ) (d : DiskCode) : ℝ≥0∞ :=
  if d.perimeter = p then diskWeight d else 0

theorem perimeterWeight_ne_zero (p : ℕ) (d : DiskCode) :
    perimeterWeight p d ≠ 0 ↔ d.WellFormed ∧ d.perimeter = p := by
  have hx : ENNReal.ofReal criticalX ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold criticalX
    positivity
  by_cases hd : d.WellFormed <;> by_cases hp : d.perimeter = p <;>
    simp [perimeterWeight, diskWeight, hd, hp, pow_ne_zero _ hx]

theorem tupleWeight_compatible (qs : List ℕ) (ds : List DiskCode) :
    tupleWeight perimeterWeight qs ds ≠ 0 ↔ CompatibleFillings qs ds := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [tupleWeight, CompatibleFillings]
  | cons q qs ih =>
    cases ds with
    | nil => simp [tupleWeight, CompatibleFillings]
    | cons d ds =>
      simp [tupleWeight, mul_ne_zero_iff, perimeterWeight_ne_zero, ih,
        CompatibleFillings]

theorem tupleWeight_of_compatible {qs : List ℕ} {ds : List DiskCode}
    (hf : CompatibleFillings qs ds) :
    tupleWeight perimeterWeight qs ds = (ds.map diskWeight).prod := by
  induction hf with
  | nil => rfl
  | cons hd ht ih =>
    simp [tupleWeight, perimeterWeight, hd.2, ih]

theorem tupleWeight_finite (qs : List ℕ) (ds : List DiskCode) :
    tupleWeight perimeterWeight qs ds ≠ ⊤ := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [tupleWeight]
  | cons q qs ih =>
    cases ds with
    | nil => simp [tupleWeight]
    | cons d ds =>
      apply ENNReal.mul_ne_top
      · unfold perimeterWeight diskWeight
        split_ifs <;> simp
      · exact ih ds

theorem partitionProduct_ne_zero (qs : List ℕ) : (qs.map partition).prod ≠ 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    exact mul_ne_zero (ne_of_gt (partition_positive q)) ih

theorem fillingProduct_eq_div (qs : List ℕ) (ds : List DiskCode) :
    fillingProduct qs ds =
      tupleWeight perimeterWeight qs ds / (qs.map partition).prod := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [fillingProduct, tupleWeight]
  | cons q qs ih =>
    cases ds with
    | nil => simp [fillingProduct, tupleWeight]
    | cons d ds =>
      simp only [fillingProduct, tupleWeight, List.map_cons, List.prod_cons, ih,
        diskMass, perimeterWeight]
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (.inl (ne_of_gt (partition_positive q)))
        (.inr (partitionProduct_ne_zero qs))]
      ac_rfl

theorem tsum_tupleWeight_one {A B : Type*} (f : A → B → ℝ≥0∞) (as : List A)
    (hn : ∀ a ∈ as, ∑' b, f a b = 1) : ∑' bs, tupleWeight f as bs = 1 := by
  rw [tsum_tupleWeight]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, hn a (by simp)]
    rw [ih (fun a ha => hn a (by simp [ha])), one_mul]

theorem tupleWeight_moment {A B : Type*} (f : A → B → ℝ≥0∞)
    (v : B → ℝ≥0∞) (as : List A) (hn : ∀ a ∈ as, ∑' b, f a b = 1) :
    (∑' bs, tupleWeight f as bs * (bs.map v).sum) =
      (as.map (fun a => ∑' b, f a b * v b)).sum := by
  induction as with
  | nil =>
    apply ENNReal.tsum_eq_zero.mpr
    intro bs
    cases bs <;> simp [tupleWeight]
  | cons a as ih =>
    have ht : ∀ a ∈ as, ∑' b, f a b = 1 := fun a ha => hn a (by simp [ha])
    rw [tsum_list_cons _ (by simp [tupleWeight])]
    simp only [tupleWeight, List.map_cons, List.sum_cons, mul_add,
      ENNReal.tsum_add]
    have hfirst (b : B) : (∑' bs, f a b * tupleWeight f as bs * v b) =
        f a b * v b := by
      simp_rw [mul_right_comm (f a b), ENNReal.tsum_mul_left,
        tsum_tupleWeight_one f as ht, mul_one]
    have hsecond (b : B) : (∑' bs, f a b * tupleWeight f as bs * (bs.map v).sum) =
        f a b * (as.map (fun a => ∑' b, f a b * v b)).sum := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left, ih ht]
    simp_rw [hfirst, hsecond, ENNReal.tsum_mul_right, hn a (by simp), one_mul]

theorem tsum_pushforward {A B : Type*} [DecidableEq B] (f : A → ℝ≥0∞) (g : A → B)
    (h : B → ℝ≥0∞) :
    (∑' b, (∑' a, if g a = b then f a else 0) * h b) = ∑' a, f a * h (g a) := by
  classical
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [Ne.symm hb]

end CriticalFK.F14
