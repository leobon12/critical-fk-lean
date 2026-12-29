import CriticalFK.P393
import CriticalFK.P574Raw

/-! Offsets of the raw walk over inner gaps at several scales: the product of the
normalized densities has an exponential moment, one constant for each scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P1398
open S08 P574

/-- The value depends only on the letters in `I`. -/
def Reads {β : Type*} (I : Set ℕ) (F : (ℕ → RawMove) → β) : Prop :=
  ∀ x y : ℕ → RawMove, (∀ i ∈ I, x i = y i) → F x = F y

lemma Reads.mono {β : Type*} {I J : Set ℕ} {F : (ℕ → RawMove) → β} (h : Reads I F)
    (hIJ : I ⊆ J) : Reads J F := fun x y hxy => h x y fun i hi => hxy i (hIJ hi)

def extend (I : Finset ℕ) (w : I → RawMove) (i : ℕ) : RawMove :=
  if h : i ∈ I then w ⟨i,h⟩ else (.left,0)

lemma Reads.factor {β : Type*} {I : Finset ℕ} {F : (ℕ → RawMove) → β}
    (h : Reads (I : Set ℕ) F) (x : ℕ → RawMove) : F x = F (extend I fun i => x i) :=
  h _ _ fun i hi => by
    have hi' : i ∈ I := hi
    simp [extend, hi']

lemma Reads.measurable {β : Type*} [MeasurableSpace β] {I : Finset ℕ} {F : (ℕ → RawMove) → β}
    (h : Reads (I : Set ℕ) F) : Measurable F := by
  have h1 : F = (fun w : I → RawMove => F (extend I w)) ∘ fun (x : ℕ → RawMove) (i : I) => x i :=
    funext h.factor
  rw [h1]
  exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)

/-- Independence of a function of the letters in `I` and one of the letters in `J`. -/
lemma lintegral_reads_mul {I J : Finset ℕ} (hIJ : Disjoint I J) {F G : (ℕ → RawMove) → ℝ≥0∞}
    (hF : Reads (I : Set ℕ) F) (hG : Reads (J : Set ℕ) G) :
    ∫⁻ y, F y * G y ∂raw = (∫⁻ y, F y ∂raw) * ∫⁻ y, G y ∂raw := by
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → RawMove) => x i) raw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rho) (X := fun _ x => x) (fun _ => measurable_id)
  have h := (hi.indepFun_finset I J hIJ fun i => measurable_pi_apply i).comp
    (measurable_of_countable fun w : I → RawMove => F (extend I w))
    (measurable_of_countable fun w : J → RawMove => G (extend J w))
  have hF' : F = (fun w : I → RawMove => F (extend I w)) ∘ fun (x : ℕ → RawMove) (i : I) => x i :=
    funext hF.factor
  have hG' : G = (fun w : J → RawMove => G (extend J w)) ∘ fun (x : ℕ → RawMove) (i : J) => x i :=
    funext hG.factor
  have h2 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF.measurable hG.measurable
    (by rw [hF', hG']; exact h)
  simpa only [Pi.mul_apply] using h2

/-- Increment over the letters `u, ..., v-1`. -/
def inc (y : ℕ → RawMove) (u v : ℕ) (a : Fin 2) : ℤ := ∑ i ∈ Finset.Ico u v, moveCoord (y i) a

lemma inc_split (y : ℕ → RawMove) {u v w : ℕ} (h1 : u ≤ v) (h2 : v ≤ w) (a : Fin 2) :
    inc y u w a = inc y u v a + inc y v w a := (Finset.sum_Ico_consecutive _ h1 h2).symm

lemma inc_reads (u v : ℕ) : Reads (Finset.Ico u v : Finset ℕ) fun y => inc y u v :=
  fun x y h => funext fun a => Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- No increment over the gap has mass more than `β`. -/
def GapMass (u v : ℕ) (β : ℝ≥0∞) : Prop := ∀ z : Fin 2 → ℤ, raw {y | inc y u v = z} ≤ β

lemma gap_sum {u v : ℕ} {β : ℝ≥0∞} (hβ : GapMass u v β) {J : Finset ℕ}
    (hJ : Disjoint (Finset.Ico u v) J) (H : (ℕ → RawMove) → (Fin 2 → ℤ) → ℝ≥0∞)
    (hH : ∀ z, Reads (J : Set ℕ) fun y => H y z) :
    ∫⁻ y, H y (inc y u v) ∂raw ≤ β * ∑' z, ∫⁻ y, H y z ∂raw := by
  let F : (Fin 2 → ℤ) → (ℕ → RawMove) → ℝ≥0∞ := fun z y => if inc y u v = z then 1 else 0
  have hF : ∀ z, Reads (Finset.Ico u v : Finset ℕ) (F z) := fun z x y h => by
    simp only [F, inc_reads u v x y h]
  have hs : ∀ y, H y (inc y u v) = ∑' z, F z y * H y z := fun y => by
    rw [tsum_eq_single (inc y u v) fun z hz => by simp [F, hz.symm]]
    simp [F]
  simp_rw [hs]
  rw [lintegral_tsum (f := fun z y => F z y * H y z)
      fun z => ((hF z).measurable.mul (hH z).measurable).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [lintegral_reads_mul hJ (hF z) (hH z)]
  refine mul_le_mul_left ?_ _
  refine le_trans (le_of_eq ?_) (hβ z)
  have hm : MeasurableSet {y : ℕ → RawMove | inc y u v = z} :=
    (inc_reads u v).measurable (measurableSet_singleton z)
  rw [← lintegral_indicator_one hm]
  exact lintegral_congr fun y => by simp [F, indicator_apply]

abbrev Words := List RawMove × List RawMove
abbrev Offsets := Fin 2 → Fin 2 → ℤ

/-- Primitive words of the two retained blocks around `t`. -/
def wordsAt (t q ob oa : ℕ) (y : ℕ → RawMove) : Words :=
  ((List.range (ob-q)).map (fun i => y (t-ob+i)), (List.range (oa-q)).map fun i => y (t+q+i))

def pair (z w : Fin 2 → ℤ) : Offsets := fun j => if j = 0 then z else w

/-- The two offsets of the inner cuts relative to the centre. -/
def offsetsAt (t q : ℕ) (y : ℕ → RawMove) : Offsets :=
  pair (fun a => - inc y (t-q) t a) (inc y t (t+q))

lemma pair_injective : Function.Injective fun z : (Fin 2 → ℤ) × (Fin 2 → ℤ) => pair z.1 z.2 := by
  intro z w h
  refine Prod.ext ?_ ?_
  · simpa [pair] using congrFun h 0
  · simpa [pair] using congrFun h 1

lemma shifted_sum (f : Offsets → ℝ≥0∞) (c d : Fin 2 → ℤ) :
    ∑' z : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, f (pair (fun a => -(w a + c a)) fun a => d a + z a) ≤
      ∑' o, f o := by
  rw [← ENNReal.tsum_prod (f := fun z w : Fin 2 → ℤ =>
    f (pair (fun a => -(w a + c a)) fun a => d a + z a))]
  refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
    pair (fun a => -(x.2 a + c a)) fun a => d a + x.1 a) ?_ f
  intro x y h
  have h1 := pair_injective (a₁ := (fun a => -(x.2 a + c a), fun a => d a + x.1 a))
    (a₂ := (fun a => -(y.2 a + c a), fun a => d a + y.1 a)) h
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · have := congrFun (congrArg Prod.snd h1) a; simp only at this; omega
  · have := congrFun (congrArg Prod.fst h1) a; simp only at this; omega

/-- One scale. The factor `G` reads only the letters nearer to `t` than the gap. -/
theorem one_scale {t q g ob oa : ℕ} (hgq : g ≤ q) (hqb : q ≤ ob) (hbt : ob ≤ t) {β : ℝ≥0∞}
    (h0 : GapMass (t-q) (t-g) β) (h1 : GapMass (t+g) (t+q) β)
    (G : (ℕ → RawMove) → ℝ≥0∞) (hG : Reads (Finset.Ico (t-g) (t+g) : Finset ℕ) G)
    (f : Words → Offsets → ℝ≥0∞) {B : ℝ≥0∞} (hB : ∀ w, ∑' o, f w o ≤ B) :
    ∫⁻ y, G y * f (wordsAt t q ob oa y) (offsetsAt t q y) ∂raw ≤ β^2 * B * ∫⁻ y, G y ∂raw := by
  let c : (ℕ → RawMove) → Fin 2 → ℤ := fun y => inc y (t-g) t
  let d : (ℕ → RawMove) → Fin 2 → ℤ := fun y => inc y t (t+g)
  let W := wordsAt t q ob oa
  let T : Finset ℕ := Finset.range (t+q+oa)
  have hWr : ∀ {J : Set ℕ}, (∀ i, i < t-q → i ∈ J) → (∀ i, t+q ≤ i → i < t+q+oa → i ∈ J) →
      ∀ x y : ℕ → RawMove, (∀ i ∈ J, x i = y i) → W x = W y := by
    intro J ha hb x y h
    refine Prod.ext (List.map_congr_left fun i hi => h _ (ha _ ?_))
      (List.map_congr_left fun i hi => h _ (hb _ ?_ ?_)) <;>
    · have := List.mem_range.mp hi; omega
  have hcr : ∀ {J : Set ℕ}, (∀ i, t-g ≤ i → i < t+g → i ∈ J) →
      ∀ x y : ℕ → RawMove, (∀ i ∈ J, x i = y i) → c x = c y ∧ d x = d y ∧ G x = G y := by
    intro J ha x y h
    refine ⟨inc_reads _ _ x y fun i hi => h i ?_, inc_reads _ _ x y fun i hi => h i ?_,
      hG x y fun i hi => h i ?_⟩ <;>
    · have := Finset.mem_Ico.mp hi; exact ha i (by omega) (by omega)
  have ho : ∀ y, offsetsAt t q y =
      pair (fun a => -(inc y (t-q) (t-g) a + c y a)) fun a => d y a + inc y (t+g) (t+q) a := by
    intro y
    unfold offsetsAt
    congr 1
    · funext a; rw [inc_split y (show t-q ≤ t-g by omega) (Nat.sub_le _ _)]
    · funext a; rw [inc_split y (show t ≤ t+g by omega) (show t+g ≤ t+q by omega)]
  simp_rw [ho]
  have s1 := gap_sum h1 (J := T \ Finset.Ico (t+g) (t+q)) Finset.disjoint_sdiff
    (fun y z => G y * f (W y) (pair (fun a => -(inc y (t-q) (t-g) a + c y a)) fun a => d y a + z a))
    (fun z x y h => by
      obtain ⟨e1,e2,e3⟩ := hcr (J := ((T \ Finset.Ico (t+g) (t+q) : Finset ℕ) : Set ℕ))
        (fun i hi hi' => by simp [T]; omega) x y h
      have e4 := hWr (J := ((T \ Finset.Ico (t+g) (t+q) : Finset ℕ) : Set ℕ))
        (fun i hi => by simp [T]; omega) (fun i hi hi' => by simp [T]; omega) x y h
      have e5 := inc_reads (t-q) (t-g) x y fun i hi => h i (by
        have := Finset.mem_Ico.mp hi; simp [T]; omega)
      simp only at e5 ⊢
      rw [e1, e2, e3, e4, e5])
  have s2 : ∀ z : Fin 2 → ℤ, ∫⁻ y, G y * f (W y)
      (pair (fun a => -(inc y (t-q) (t-g) a + c y a)) fun a => d y a + z a) ∂raw ≤
      β * ∑' w : Fin 2 → ℤ, ∫⁻ y, G y * f (W y)
        (pair (fun a => -(w a + c y a)) fun a => d y a + z a) ∂raw := fun z =>
    gap_sum h0 (J := T \ Finset.Ico (t-q) (t-g)) Finset.disjoint_sdiff
      (fun y w => G y * f (W y) (pair (fun a => -(w a + c y a)) fun a => d y a + z a))
      (fun w x y h => by
        obtain ⟨e1,e2,e3⟩ := hcr (J := ((T \ Finset.Ico (t-q) (t-g) : Finset ℕ) : Set ℕ))
          (fun i hi hi' => by simp [T]; omega) x y h
        have e4 := hWr (J := ((T \ Finset.Ico (t-q) (t-g) : Finset ℕ) : Set ℕ))
          (fun i hi => by simp [T]; omega) (fun i hi hi' => by simp [T]; omega) x y h
        beta_reduce
        rw [e1, e2, e3, e4])
  have hmeas : ∀ z w : Fin 2 → ℤ, Measurable fun y => G y * f (W y)
      (pair (fun a => -(w a + c y a)) fun a => d y a + z a) := fun z w =>
    Reads.measurable (I := T) fun x y h => by
      obtain ⟨e1,e2,e3⟩ := hcr (J := (T : Set ℕ)) (fun i hi hi' => by simp [T]; omega) x y h
      have e4 := hWr (J := (T : Set ℕ)) (fun i hi => by simp [T]; omega)
        (fun i hi hi' => by simp [T]; omega) x y h
      rw [e1, e2, e3, e4]
  refine s1.trans ((mul_le_mul_right (ENNReal.tsum_le_tsum s2) β).trans ?_)
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hsw : ∑' z : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, ∫⁻ y, G y * f (W y)
      (pair (fun a => -(w a + c y a)) fun a => d y a + z a) ∂raw =
      ∫⁻ y, ∑' z : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, G y * f (W y)
        (pair (fun a => -(w a + c y a)) fun a => d y a + z a) ∂raw := by
    rw [lintegral_tsum fun z => (Measurable.tsum fun w => hmeas z w).aemeasurable]
    exact tsum_congr fun z => (lintegral_tsum fun w => (hmeas z w).aemeasurable).symm
  rw [hsw, ← lintegral_const_mul _ hG.measurable]
  refine lintegral_mono fun y => ?_
  simp only
  simp_rw [ENNReal.tsum_mul_left]
  rw [mul_comm B]
  exact mul_le_mul_right ((shifted_sum (f (W y)) (c y) (d y)).trans (hB _)) _

lemma factor_reads {t q ob oa m : ℕ} (hqb : q ≤ ob) (hqa : q ≤ oa) (hbt : ob ≤ t) (hb : ob ≤ m) (ha : oa ≤ m)
    (f : Words → Offsets → ℝ≥0∞) :
    Reads (Finset.Ico (t-m) (t+m) : Finset ℕ)
      fun y => 1 + f (wordsAt t q ob oa y) (offsetsAt t q y) := by
  intro x y h
  have hh : ∀ i, t-m ≤ i → i < t+m → x i = y i := fun i h1 h2 =>
    h i (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h1,h2⟩))
  have e1 : wordsAt t q ob oa x = wordsAt t q ob oa y := by
    refine Prod.ext (List.map_congr_left fun i hi => hh _ ?_ ?_)
      (List.map_congr_left fun i hi => hh _ ?_ ?_) <;>
    · have := List.mem_range.mp hi; omega
  have e2 : offsetsAt t q x = offsetsAt t q y := by
    unfold offsetsAt
    have e3 : inc x (t-q) t = inc y (t-q) t := inc_reads _ _ x y fun i hi => hh i
      (by have := Finset.mem_Ico.mp hi; omega) (by have := Finset.mem_Ico.mp hi; omega)
    have e4 : inc x t (t+q) = inc y t (t+q) := inc_reads _ _ x y fun i hi => hh i
      (by have := Finset.mem_Ico.mp hi; omega) (by have := Finset.mem_Ico.mp hi; omega)
    rw [e3, e4]
  simp only [e1, e2]

/-- All scales of one spaced list, from the smallest to the largest unit. -/
theorem all_scales (S : Finset ℤ) (t : ℕ) (q g ob oa : ℤ → ℕ) (f : ℤ → Words → Offsets → ℝ≥0∞)
    (β B : ℤ → ℝ≥0∞) (D : ℝ≥0∞)
    (hgq : ∀ i ∈ S, g i ≤ q i) (hqb : ∀ i ∈ S, q i ≤ ob i) (hqa : ∀ i ∈ S, q i ≤ oa i)
    (hbt : ∀ i ∈ S, ob i ≤ t)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → ob j ≤ g i ∧ oa j ≤ g i)
    (h0 : ∀ i ∈ S, GapMass (t-q i) (t-g i) (β i)) (h1 : ∀ i ∈ S, GapMass (t+g i) (t+q i) (β i))
    (hB : ∀ i ∈ S, ∀ w, ∑' o, f i w o ≤ B i) (hD : ∀ i ∈ S, β i ^ 2 * B i ≤ D) :
    ∫⁻ y, ∏ i ∈ S, (1 + f i (wordsAt t (q i) (ob i) (oa i) y) (offsetsAt t (q i) y)) ∂raw ≤
      (1 + D) ^ S.card := by
  induction hn : S.card generalizing S with
  | zero => rw [Finset.card_eq_zero.mp hn]; simp
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set k := S.min' hne with hk
    have hkS : k ∈ S := S.min'_mem hne
    have hsub : ∀ i ∈ S.erase k, i ∈ S := fun i h => Finset.mem_of_mem_erase h
    have hlt : ∀ i ∈ S.erase k, k < i := fun i h =>
      lt_of_le_of_ne (S.min'_le i (hsub i h)) (Finset.ne_of_mem_erase h).symm
    let Φ : ℤ → (ℕ → RawMove) → ℝ≥0∞ := fun i y =>
      1 + f i (wordsAt t (q i) (ob i) (oa i) y) (offsetsAt t (q i) y)
    let G : (ℕ → RawMove) → ℝ≥0∞ := fun y => ∏ i ∈ S.erase k, Φ i y
    have hG : Reads (Finset.Ico (t-g k) (t+g k) : Finset ℕ) G := fun x y h =>
      Finset.prod_congr rfl fun i hi => factor_reads (hqb i (hsub i hi)) (hqa i (hsub i hi))
        (hbt i (hsub i hi)) (hsep k hkS i (hsub i hi) (hlt i hi)).1
        (hsep k hkS i (hsub i hi) (hlt i hi)).2 (f i) x y h
    have hi := ih (S.erase k) (fun i h => hgq i (hsub i h)) (fun i h => hqb i (hsub i h))
      (fun i h => hqa i (hsub i h)) (fun i h => hbt i (hsub i h))
      (fun i h j h' => hsep i (hsub i h) j (hsub j h')) (fun i h => h0 i (hsub i h))
      (fun i h => h1 i (hsub i h)) (fun i h => hB i (hsub i h)) (fun i h => hD i (hsub i h))
      (by rw [Finset.card_erase_of_mem hkS, hn]; rfl)
    have he : ∀ y, ∏ i ∈ S, Φ i y = G y + G y * f k (wordsAt t (q k) (ob k) (oa k) y)
        (offsetsAt t (q k) y) := fun y => by
      rw [← Finset.prod_erase_mul S (fun i => Φ i y) hkS]
      simp only [Φ, G, mul_add, mul_one]
    change ∫⁻ y, ∏ i ∈ S, Φ i y ∂raw ≤ _
    simp_rw [he]
    rw [lintegral_add_left hG.measurable, pow_succ', add_mul, one_mul]
    refine add_le_add hi ?_
    refine (one_scale (hgq k hkS) (hqb k hkS) (hbt k hkS) (h0 k hkS) (h1 k hkS) G hG (f k)
      (hB k hkS)).trans ?_
    exact mul_le_mul' (hD k hkS) hi

end CriticalFK.P1398
