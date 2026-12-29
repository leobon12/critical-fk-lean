import CriticalFK.P266Moves
import CriticalFK.P266Close
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-! P266: a polygon whose sides are glued in pairs with reversed orientation, and which then has
`m/2 + 1` corners, is the sphere: some corner is alone in its class, so two neighbouring sides are glued
to each other; fold them. -/
noncomputable section
open Set Topology Metric Relation
namespace CriticalFK.P266
open F01 (Interval)

/-! Quotients in two steps. -/

theorem descend {X Y : Type*} {R : X → X → Prop} {R' : Y → Y → Prop} {F : X → Y}
    (hF : Function.Surjective F) (h1 : ∀ x y, R x y → EqvGen R' (F x) (F y))
    (h2 : ∀ x y, F x = F y → EqvGen R x y)
    (h3 : ∀ a b, R' a b → ∃ x y, F x = a ∧ F y = b ∧ EqvGen R x y) (x y : X) :
    EqvGen R x y ↔ EqvGen R' (F x) (F y) := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact h1 x y h
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  · have key : ∀ a b, EqvGen R' a b → ∀ x y, F x = a → F y = b → EqvGen R x y := by
      intro a b h
      induction h with
      | rel a b h =>
        intro x y hx hy
        obtain ⟨x', y', hx', hy', h'⟩ := h3 a b h
        exact .trans _ _ _ (h2 _ _ (hx.trans hx'.symm)) (.trans _ _ _ h' (h2 _ _ (hy'.trans hy.symm)))
      | refl a => intro x y hx hy; exact h2 _ _ (hx.trans hy.symm)
      | symm a b _ ih => intro x y hx hy; exact .symm _ _ (ih y x hy hx)
      | trans a b c _ _ ih ih' =>
        intro x y hx hy
        obtain ⟨w, hw⟩ := hF b
        exact .trans _ _ _ (ih x w hx hw) (ih' w y hw hy)
    exact fun h => key _ _ h x y rfl rfl

/-- Classes met by a set. -/
def classes {X : Type*} (R : X → X → Prop) (C : Set X) : Set (Quot (EqvGen R)) := Quot.mk _ '' C

theorem mk_eq {X : Type*} {R : X → X → Prop} {x y : X} :
    Quot.mk (EqvGen R) x = Quot.mk (EqvGen R) y ↔ EqvGen R x y :=
  ⟨fun h => (EqvGen.is_equivalence R).eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem classes_ncard {X Y : Type*} {R : X → X → Prop} {R' : Y → Y → Prop} {F : X → Y}
    (h : ∀ x y, EqvGen R x y ↔ EqvGen R' (F x) (F y)) (C : Set X) :
    (classes R C).ncard = (classes R' (F '' C)).ncard := by
  let φ : Quot (EqvGen R) → Quot (EqvGen R') := Quot.map F fun x y hxy => (h x y).mp hxy
  have hφ : Function.Injective φ := by
    intro a b hab
    induction a using Quot.ind with | mk x =>
    induction b using Quot.ind with | mk y =>
    exact mk_eq.mpr ((h x y).mpr (mk_eq.mp hab))
  rw [← ncard_image_of_injective _ hφ]
  congr 1
  unfold classes
  rw [image_image, image_image]; rfl

/-! Polygons. -/

/-- The point with parameter `t` of the side `j` of the `m`-gon. -/
def sd (m : ℕ) (j : ZMod m) (t : ℝ) : Dsk := bd ((j.val + t) / m)

def PR (m : ℕ) (τ : ZMod m → ZMod m) (x y : Dsk) : Prop :=
  ∃ (j : ZMod m) (t : Interval), x = sd m j t ∧ y = sd m (τ j) (1 - t)

def crn (m : ℕ) : Set Dsk := range fun j : ZMod m => sd m j 0

theorem sd_cast {m : ℕ} [NeZero m] {j : ZMod m} {k : ℕ} (h : (k : ZMod m) = j) (t : ℝ) :
    sd m j t = bd ((k + t) / m) := by
  subst h
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold sd
  rw [ZMod.val_natCast, bd_eq_iff]
  refine ⟨-((k / m : ℕ) : ℤ), ?_⟩
  have : ((k % m : ℕ) : ℝ) + m * ((k / m : ℕ) : ℝ) = k := by exact_mod_cast Nat.mod_add_div k m
  rw [Int.cast_neg, Int.cast_natCast]
  field_simp
  linarith

theorem sd_one {m : ℕ} [NeZero m] (j : ZMod m) : sd m j 1 = sd m (j + 1) 0 := by
  rw [sd_cast (j := j + 1) (k := j.val + 1) (by push_cast; rw [ZMod.natCast_zmod_val])]
  unfold sd; push_cast; rw [add_zero]

theorem sd_inj {m : ℕ} [NeZero m] {i j : ZMod m} (h : sd m i 0 = sd m j 0) : i = j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  unfold sd at h
  rw [add_zero, add_zero] at h
  have hb : ∀ i : ZMod m, (i.val : ℝ) / m ∈ Ico (0 : ℝ) 1 := fun i =>
    ⟨by positivity, by rw [div_lt_one hm]; exact_mod_cast ZMod.val_lt i⟩
  have h1 := ex_injOn (hb i) (hb j) (congrArg Subtype.val h)
  have h2 : (i.val : ℝ) = j.val := by field_simp at h1; exact h1
  exact ZMod.val_injective m (by exact_mod_cast h2)

/-- Turning the polygon. -/
def turn (c : ℝ) : Dsk ≃ₜ Dsk where
  toFun z := ⟨ex c * z, by
    rw [mem_closedBall_zero_iff, norm_mul, ex_norm, one_mul]; exact mem_closedBall_zero_iff.mp z.2⟩
  invFun z := ⟨ex (-c) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, ex_norm, one_mul]; exact mem_closedBall_zero_iff.mp z.2⟩
  left_inv z := Subtype.ext (by
    change ex (-c) * (ex c * z) = z
    rw [← mul_assoc, ← ex_add, neg_add_cancel, ex_zero, one_mul])
  right_inv z := Subtype.ext (by
    change ex c * (ex (-c) * z) = z
    rw [← mul_assoc, ← ex_add, add_neg_cancel, ex_zero, one_mul])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem turn_sd {m : ℕ} [NeZero m] (c j : ZMod m) (t : ℝ) :
    turn (c.val / m) (sd m j t) = sd m (c + j) t := by
  rw [sd_cast (j := c + j) (k := c.val + j.val) (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])]
  apply Subtype.ext
  change ex _ * ex _ = ex _
  rw [← ex_add]; congr 1; push_cast; ring

/-- The conclusion of the folding theorem. -/
def Closes (m : ℕ) (τ : ZMod m → ZMod m) : Prop :=
  ∃ G : Dsk → OnePoint ℂ, Continuous G ∧ Function.Surjective G ∧ ∀ x y, G x = G y ↔ EqvGen (PR m τ) x y

theorem closes_two (τ : ZMod 2 → ZMod 2) (hτ : ∀ j, τ j ≠ j) : Closes 2 τ := by
  have h0 : ∀ j : ZMod 2, τ j = j + 1 := by
    intro j
    have h1 := hτ j
    revert h1
    generalize τ j = k
    revert j k; decide
  have refl_side : ∀ (j : ZMod 2) (t : ℝ), ∃ x : ℝ, sd 2 j t = bd x ∧ sd 2 (j + 1) (1 - t) = bd (-x) := by
    intro j t
    refine ⟨(j.val + t) / 2, rfl, ?_⟩
    rw [sd_cast (j := j + 1) (k := j.val + 1) (by push_cast; rw [ZMod.natCast_zmod_val]), bd_eq_iff]
    exact ⟨j.val + 1, by push_cast; ring⟩
  refine ⟨closing, closing_continuous, closing_surjective, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases closing_eq h with rfl | ⟨a, rfl, rfl⟩
    · exact .refl _
    · have hf0 := Int.fract_nonneg a
      have hf1 := Int.fract_lt_one a
      have ha : bd a = bd (Int.fract a) := bd_eq_iff.mpr ⟨⌊a⌋, by rw [add_comm]; exact (Int.floor_add_fract a).symm⟩
      have ha' : bd (-a) = bd (-Int.fract a) :=
        bd_eq_iff.mpr ⟨-⌊a⌋, by have := Int.floor_add_fract a; push_cast; linarith⟩
      have side : ∀ (j : ZMod 2) (t : Interval), ((j.val : ℝ) + t) / 2 = Int.fract a →
          EqvGen (PR 2 τ) (bd a) (bd (-a)) := by
        intro j t h
        refine .rel _ _ ⟨j, t, ?_, ?_⟩
        · rw [ha, ← h]; rfl
        · rw [ha', h0, sd_cast (j := j + 1) (k := j.val + 1) (by push_cast; rw [ZMod.natCast_zmod_val]), bd_eq_iff, ← h]
          exact ⟨-(j.val + 1), by push_cast; ring⟩
      rcases le_or_gt (Int.fract a) (1 / 2) with h1 | h1
      · refine side 0 ⟨2 * Int.fract a, by constructor <;> linarith⟩ ?_
        change ((0 : ℕ) + 2 * Int.fract a) / 2 = _
        push_cast; ring
      · refine side 1 ⟨2 * Int.fract a - 1, by constructor <;> linarith⟩ ?_
        change ((1 : ℕ) + (2 * Int.fract a - 1)) / 2 = _
        push_cast; ring
  · induction h with
    | rel x y h =>
      obtain ⟨j, t, rfl, rfl⟩ := h
      obtain ⟨x, h1, h2⟩ := refl_side j t
      rw [h0, h1, h2, closing_bd]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem closes_turn {m : ℕ} [NeZero m] (τ : ZMod m → ZMod m) (c : ZMod m) :
    (∀ x y, EqvGen (PR m fun j => τ (c + j) - c) x y ↔
      EqvGen (PR m τ) (turn (c.val / m) x) (turn (c.val / m) y)) ∧
    (classes (PR m fun j => τ (c + j) - c) (crn m)).ncard = (classes (PR m τ) (crn m)).ncard ∧
    (Closes m (fun j => τ (c + j) - c) → Closes m τ) := by
  have h : ∀ x y, EqvGen (PR m fun j => τ (c + j) - c) x y ↔
      EqvGen (PR m τ) (turn (c.val / m) x) (turn (c.val / m) y) := by
    apply descend (turn (c.val / m)).surjective
    · rintro _ _ ⟨j, t, rfl, rfl⟩
      rw [turn_sd, turn_sd, add_sub_cancel]
      exact .rel _ _ ⟨_, t, rfl, rfl⟩
    · intro x y h; rw [(turn (c.val / m)).injective h]; exact .refl _
    · rintro _ _ ⟨j, t, rfl, rfl⟩
      refine ⟨sd m (j - c) t, sd m (τ j - c) (1 - t), ?_, ?_, .rel _ _ ⟨j - c, t, rfl, ?_⟩⟩
      · rw [turn_sd, add_sub_cancel]
      · rw [turn_sd, add_sub_cancel]
      · simp only; rw [add_sub_cancel]
  refine ⟨h, ?_, ?_⟩
  · rw [classes_ncard h]
    congr 2
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨c + j, (turn_sd c j 0).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j - c, rfl⟩, by simp only; rw [turn_sd, add_sub_cancel]⟩
  · rintro ⟨G, h1, h2, h3⟩
    refine ⟨G ∘ (turn (c.val / m)).symm, h1.comp (Homeomorph.continuous _), h2.comp (Homeomorph.surjective _), fun x y => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, h3, h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- With at least `m/2+1` classes of corners one corner is alone. -/
theorem exists_adjacent {m : ℕ} [NeZero m] (τ : ZMod m → ZMod m)
    (hV : m < 2 * (classes (PR m τ) (crn m)).ncard) : ∃ j, τ j + 1 = j := by
  classical
  by_contra hn
  push Not at hn
  let g : ZMod m → Quot (EqvGen (PR m τ)) := fun j => Quot.mk _ (sd m j 0)
  have h1 : classes (PR m τ) (crn m) = ((Finset.univ.image g : Finset _) : Set _) := by
    unfold classes crn; rw [← range_comp]; ext z; simp [g]
  have h2 : ∀ j, g (τ j + 1) = g j := by
    intro j
    refine (mk_eq.mpr (.rel _ _ ⟨j, ⟨0, by constructor <;> norm_num⟩, rfl, ?_⟩)).symm
    rw [← sd_one]; simp
  have h3 : 2 * (Finset.univ.image g).card ≤ (Finset.univ : Finset (ZMod m)).card := by
    apply Finset.mul_card_image_le_card
    intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.one_lt_card.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ (τ j + 1), h2 j⟩, j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, hn j⟩
  rw [h1, ncard_coe_finset] at hV
  rw [Finset.card_univ, ZMod.card] at h3
  omega

/-- Folding the last two sides. -/
theorem fold_last {q : ℕ} (hq : 0 < q) (τ : ZMod (q + 2) → ZMod (q + 2)) (hi : Function.Involutive τ)
    (hf : ∀ j, τ j ≠ j) (hl : τ (q : ZMod (q + 2)) = ((q + 1 : ℕ) : ZMod (q + 2))) :
    ∃ τ' : ZMod q → ZMod q, Function.Involutive τ' ∧ (∀ j, τ' j ≠ j) ∧
      (classes (PR (q + 2) τ) (crn (q + 2))).ncard = (classes (PR q τ') (crn q)).ncard + 1 ∧
      (Closes q τ' → Closes (q + 2) τ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨F, hFc, hFs, hF1, hF2, hF3, hF4⟩ := exists_fold hq'
  have cq : (((q + 2 : ℕ) : ℕ) : ℝ) = (q : ℝ) + 2 := by push_cast; ring
  have val_q : ((q : ℕ) : ZMod (q + 2)).val = q := ZMod.val_natCast_of_lt (by omega)
  have val_q1 : ((q + 1 : ℕ) : ZMod (q + 2)).val = q + 1 := ZMod.val_natCast_of_lt (by omega)
  let ι : ZMod q → ZMod (q + 2) := fun x => (x.val : ZMod (q + 2))
  have val_ι : ∀ x, (ι x).val = x.val := fun x => ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)
  have hl' : τ ((q + 1 : ℕ) : ZMod (q + 2)) = (q : ZMod (q + 2)) := by rw [← hl, hi]
  have cases3 : ∀ j : ZMod (q + 2), (∃ x, j = ι x) ∨ j = (q : ZMod (q + 2)) ∨ j = ((q + 1 : ℕ) : ZMod (q + 2)) := by
    intro j
    have hj := ZMod.val_lt j
    rcases lt_or_ge j.val q with h | h
    · refine Or.inl ⟨(j.val : ZMod q), ZMod.val_injective _ ?_⟩
      rw [val_ι, ZMod.val_natCast_of_lt h]
    rcases h.eq_or_lt with h | h
    · exact Or.inr (Or.inl (ZMod.val_injective _ (by rw [val_q, ← h])))
    · exact Or.inr (Or.inr (ZMod.val_injective _ (by rw [val_q1]; omega)))
  have ι_inj : Function.Injective ι := fun x y h => ZMod.val_injective _ (by rw [← val_ι, h, val_ι])
  have ι_ne : ∀ x, ι x ≠ (q : ZMod (q + 2)) ∧ ι x ≠ ((q + 1 : ℕ) : ZMod (q + 2)) := by
    intro x
    have hx := ZMod.val_lt x
    constructor <;> intro h <;> have h1 := congrArg ZMod.val h
    · rw [val_ι, val_q] at h1; omega
    · rw [val_ι, val_q1] at h1; omega
  have keep : ∀ x, ∃ y, τ (ι x) = ι y := by
    intro x
    rcases cases3 (τ (ι x)) with h | h | h
    · exact h
    · exact ((ι_ne x).2 (by rw [← hi (ι x), h, hl])).elim
    · exact ((ι_ne x).1 (by rw [← hi (ι x), h, hl'])).elim
  choose τ' hτ' using keep
  have Fsd : ∀ (x : ZMod q) (t : ℝ), 0 ≤ t → t ≤ 1 → F (sd (q + 2) (ι x) t) = sd q x t := by
    intro x t h0 h1
    unfold sd
    rw [val_ι, cq]
    have hx : ((x.val + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast ZMod.val_lt x
    push_cast at hx
    exact hF1 _ ⟨by positivity, by linarith⟩
  have sq0 : ∀ t : ℝ, sd (q + 2) (q : ZMod (q + 2)) t = bd ((q + t) / (q + 2)) := by
    intro t; unfold sd; rw [val_q, cq]
  have sq1 : ∀ t : ℝ, sd (q + 2) ((q + 1 : ℕ) : ZMod (q + 2)) t = bd ((q + 1 + t) / (q + 2)) := by
    intro t; unfold sd; rw [val_q1, cq]; push_cast; rfl
  have desc : ∀ x y, EqvGen (PR (q + 2) τ) x y ↔ EqvGen (PR q τ') (F x) (F y) := by
    apply descend hFs
    · rintro _ _ ⟨j, t, rfl, rfl⟩
      rcases cases3 j with ⟨x, rfl⟩ | rfl | rfl
      · rw [hτ', Fsd _ _ t.2.1 t.2.2, Fsd _ _ (by linarith [t.2.2]) (by linarith [t.2.1])]
        exact .rel _ _ ⟨x, t, rfl, rfl⟩
      · rw [hl, sq0, sq1, hF2 t]; exact .refl _
      · rw [hl', sq0, sq1]
        have := hF2 ⟨1 - t, by constructor <;> linarith [t.2.1, t.2.2]⟩
        simp only [sub_sub_cancel] at this
        rw [this]; exact .refl _
    · intro x y h
      have h5 : ∀ t : Interval, EqvGen (PR (q + 2) τ) (bd ((q + t) / (q + 2))) (bd ((q + 1 + (1 - t)) / (q + 2))) :=
        fun t => .rel _ _ ⟨(q : ZMod (q + 2)), t, (sq0 _).symm, by rw [hl, sq1]⟩
      rcases hF3 x y h with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .refl _
      · exact h5 t
      · exact .symm _ _ (h5 t)
    · rintro _ _ ⟨x, t, rfl, rfl⟩
      exact ⟨sd (q + 2) (ι x) t, sd (q + 2) (ι (τ' x)) (1 - t), Fsd _ _ t.2.1 t.2.2,
        Fsd _ _ (by linarith [t.2.2]) (by linarith [t.2.1]), .rel _ _ ⟨ι x, t, rfl, by rw [hτ']⟩⟩
  refine ⟨τ', ?_, ?_, ?_, ?_⟩
  · intro x; exact ι_inj (by rw [← hτ', ← hτ', hi])
  · intro x h; exact hf (ι x) (by rw [hτ', h])
  · have img : F '' crn (q + 2) = insert (F (bd ((q + 1) / (q + 2)))) (crn q) := by
      have hlast : F (sd (q + 2) ((q + 1 : ℕ) : ZMod (q + 2)) 0) = F (bd ((q + 1) / (q + 2))) := by
        rw [sq1, add_zero]
      have hend : F (sd (q + 2) (q : ZMod (q + 2)) 0) = sd q 0 0 := by
        rw [sq0, add_zero, hF1 q ⟨hq'.le, le_rfl⟩, sd, ZMod.val_zero, div_self hq'.ne', bd_eq_iff]
        exact ⟨1, by simp⟩
      ext z
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        rcases cases3 j with ⟨x, rfl⟩ | rfl | rfl
        · exact Or.inr ⟨x, (Fsd x 0 le_rfl zero_le_one).symm⟩
        · exact Or.inr ⟨0, hend.symm⟩
        · exact Or.inl hlast
      · rintro (rfl | ⟨x, rfl⟩)
        · exact ⟨_, ⟨((q + 1 : ℕ) : ZMod (q + 2)), rfl⟩, hlast⟩
        · exact ⟨_, ⟨ι x, rfl⟩, Fsd x 0 le_rfl zero_le_one⟩
    have alone : ∀ x y, EqvGen (PR q τ') x y → x = y ∨ ((∃ a, x = bd a) ∧ ∃ b, y = bd b) := by
      intro x y h
      induction h with
      | rel x y h => obtain ⟨j, t, rfl, rfl⟩ := h; exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | refl x => exact Or.inl rfl
      | symm x y _ ih => exact ih.imp Eq.symm And.symm
      | trans x y z _ _ ih ih' =>
        rcases ih with rfl | ⟨h1, h2⟩
        · exact ih'
        rcases ih' with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
    rw [classes_ncard desc, img]
    unfold classes
    have : Finite (Quot.mk (EqvGen (PR q τ')) '' crn q) := ((finite_range _).image _).to_subtype
    rw [image_insert_eq, ncard_insert_of_notMem]
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      rcases alone _ _ (mk_eq.mp h) with h | ⟨-, b, hb⟩
      · exact hF4 _ h.symm
      · exact hF4 b hb
  · rintro ⟨G, h1, h2, h3⟩
    exact ⟨G ∘ F, h1.comp hFc, h2.comp hFs, fun x y => (h3 _ _).trans (desc x y).symm⟩

/-- Folding theorem. -/
theorem polygon_closes : ∀ (m : ℕ) [NeZero m] (τ : ZMod m → ZMod m), Function.Involutive τ → (∀ j, τ j ≠ j) →
    2 * (classes (PR m τ) (crn m)).ncard = m + 2 → Closes m τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ τ hi hf hV
  rcases m with _ | _ | _ | q
  · exact (NeZero.ne 0 rfl).elim
  · exact (hf 0 (Subsingleton.elim (α := ZMod 1) _ _)).elim
  · exact closes_two τ hf
  · change ZMod (q + 3) → ZMod (q + 3) at τ
    have hV' : 2 * (classes (PR (q + 3) τ) (crn (q + 3))).ncard = q + 3 + 2 := hV
    obtain ⟨j, hj⟩ := exists_adjacent (m := q + 3) τ (by omega)
    -- turn so that the pair becomes the last two sides
    have hz : (((q + 1 : ℕ) + 2 : ℕ) : ZMod (q + 3)) = 0 := ZMod.natCast_self (q + 3)
    have hz1 : ((q + 1 : ℕ) : ZMod (q + 3)) = -2 := by
      rw [Nat.cast_add] at hz; exact eq_neg_of_add_eq_zero_left (by exact_mod_cast hz)
    have hz2 : ((q + 1 + 1 : ℕ) : ZMod (q + 3)) = -1 := by
      rw [Nat.cast_add, hz1]; push_cast; ring
    obtain ⟨-, h2, h3⟩ := closes_turn τ (j + 1)
    set τ1 : ZMod (q + 1 + 2) → ZMod (q + 1 + 2) := fun i => τ (j + 1 + i) - (j + 1) with hτ1
    have i1 : Function.Involutive τ1 := by
      intro i; simp only [hτ1]; rw [add_sub_cancel, hi, add_sub_cancel_left]
    have f1 : ∀ i, τ1 i ≠ i := by
      intro i h; exact hf (j + 1 + i) (by rw [← sub_eq_iff_eq_add']; exact h)
    have l1' : τ1 ((q + 1 + 1 : ℕ) : ZMod (q + 1 + 2)) = ((q + 1 : ℕ) : ZMod (q + 1 + 2)) := by
      change τ (j + 1 + ((q + 1 + 1 : ℕ) : ZMod (q + 3))) - (j + 1) = ((q + 1 : ℕ) : ZMod (q + 3))
      rw [hz2, hz1, add_neg_cancel_right]
      linear_combination hj
    have l1 : τ1 ((q + 1 : ℕ) : ZMod (q + 1 + 2)) = ((q + 1 + 1 : ℕ) : ZMod (q + 1 + 2)) := by
      rw [← l1', i1]
    obtain ⟨τ', a1, a2, a3, a4⟩ := fold_last (q := q + 1) (by omega) τ1 i1 f1 l1
    refine h3 (a4 (ih (q + 1) (by omega) τ' a1 a2 ?_))
    have h4 : (classes (PR (q + 1 + 2) τ1) (crn (q + 1 + 2))).ncard = (classes (PR (q + 3) τ) (crn (q + 3))).ncard := h2
    omega

#print axioms polygon_closes
end CriticalFK.P266
