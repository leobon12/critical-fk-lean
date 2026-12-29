import CriticalFK.P574Raw
import CriticalFK.P393

/-! P1400: exponential moments of functions of a block of raw moves and of the position of
the raw walk at the start of the block, at several separated scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open S08 P574

/-- The first `T` letters of `x`, then `y`. -/
def join (T : ℕ) (x y : ℕ → RawMove) (i : ℕ) : RawMove := if i < T then x i else y (i-T)

lemma measurable_join (T : ℕ) :
    Measurable fun z : (ℕ → RawMove) × (ℕ → RawMove) => join T z.1 z.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold join
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply (i-T)).comp measurable_snd

lemma join_law (T : ℕ) : (raw.prod raw).map (fun z => join T z.1 z.2) = raw := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hms : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply (measurable_join T) hms]
  set s₁ := s.filter (· < T) with h1
  set s₂ := (s.filter fun i => ¬ i < T).image (· - T) with h2
  have hset : (fun z : (ℕ → RawMove) × (ℕ → RawMove) => join T z.1 z.2) ⁻¹' (Set.pi (s : Set ℕ) t) =
      Set.pi (s₁ : Set ℕ) t ×ˢ Set.pi (s₂ : Set ℕ) (fun j => t (j+T)) := by
    ext ⟨x,y⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, h1, h2, Finset.mem_filter,
      Finset.mem_image, join]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi.2] using h i hi.1, ?_⟩
      rintro j ⟨i,hi,rfl⟩
      have := h i hi.1
      rw [ite_eq_right hi.2] at this
      rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨hx,hy⟩ i hi
      by_cases hT : i < T
      · simpa [hT] using hx i ⟨hi,hT⟩
      · rw [ite_eq_right hT]
        have := hy (i-T) ⟨i,⟨hi,hT⟩,rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.1 hT)] at this
  rw [hset, Measure.prod_prod]
  have e : ∀ (u : Finset ℕ) (v : ℕ → Set RawMove), (∀ i, MeasurableSet (v i)) →
      raw (Set.pi (u : Set ℕ) v) = ∏ i ∈ u, rho (v i) := fun u v hv =>
    Measure.infinitePi_pi _ fun i _ => hv i
  rw [e s₁ t ht, e s₂ _ fun j => ht (j+T), Finset.prod_image]
  · rw [← Finset.prod_filter_mul_prod_filter_not s (· < T)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hi).2)]
  · intro a ha b hb hab
    have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
    dsimp only at hab
    omega

lemma lintegral_join (T : ℕ) {F : (ℕ → RawMove) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂raw = ∫⁻ x, ∫⁻ y, F (join T x y) ∂raw ∂raw := by
  conv_lhs => rw [← join_law T]
  rw [lintegral_map hF (measurable_join T),
    lintegral_prod (fun z : (ℕ → RawMove) × (ℕ → RawMove) => F (join T z.1 z.2))
      (hF.comp (measurable_join T)).aemeasurable]

/-- The block of `n` letters from `lo`. -/
def blockAt (lo n : ℕ) (x : ℕ → RawMove) : List RawMove := List.ofFn fun j : Fin n => x (lo+j)

lemma block_join {T lo n : ℕ} (h : T ≤ lo) (x y : ℕ → RawMove) :
    blockAt lo n (join T x y) = blockAt (lo-T) n y := by
  unfold blockAt join
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [ite_eq_right (by omega)]
  congr 1; omega

lemma walk_join {T lo : ℕ} (h : T ≤ lo) (x y : ℕ → RawMove) (a : Fin 2) :
    walk (join T x y) lo a = walk x T a + walk y (lo-T) a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold walk
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [join, Finset.mem_range.1 hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [join]

lemma measurable_walk (k : ℕ) : Measurable fun (x : ℕ → RawMove) => walk x k :=
  measurable_pi_iff.mpr fun a => Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun m : RawMove => moveCoord m a)).comp (measurable_pi_apply i)

lemma measurable_block (lo n : ℕ) : @Measurable _ _ _ ⊤ (blockAt lo n) := by
  let _ : MeasurableSpace (List RawMove) := ⊤
  exact (measurable_of_countable (List.ofFn : (Fin n → RawMove) → List RawMove)).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply _)

lemma measurable_read (g : List RawMove → (Fin 2 → ℤ) → ℝ≥0∞) (lo n k : ℕ) :
    Measurable fun x => g (blockAt lo n x) (walk x k) := by
  let _ : MeasurableSpace (List RawMove) := ⊤
  have : DiscreteMeasurableSpace (List RawMove) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (fun p : List RawMove × (Fin 2 → ℤ) => g p.1 p.2)).comp
    ((measurable_block lo n).prodMk (measurable_walk k))

/-- One block: the position before it is smoothed by a gap of `m` letters. -/
lemma one_block (g : List RawMove → (Fin 2 → ℤ) → ℝ≥0∞) (m n : ℕ) (c : Fin 2 → ℤ) {κ : ℝ≥0∞}
    (hκ : ∀ z, raw {x | walk x m = z} ≤ κ) :
    ∫⁻ y, g (blockAt m n y) (c + walk y m) ∂raw ≤
      κ * ∑' z, ∫⁻ y, g (blockAt 0 n y) z ∂raw := by
  have hg : Measurable fun y => g (blockAt m n y) (c + walk y m) :=
    measurable_read (fun l z => g l (c+z)) m n m
  have h0 : ∀ z, Measurable fun y => g (blockAt 0 n y) z := fun z =>
    measurable_read (fun l _ => g l z) 0 n 0
  rw [lintegral_join m hg]
  have h1 : ∀ x y, g (blockAt m n (join m x y)) (c + walk (join m x y) m) =
      g (blockAt 0 n y) (c + walk x m) := by
    intro x y
    rw [block_join le_rfl, Nat.sub_self]
    congr 2
    funext a
    rw [walk_join le_rfl, Nat.sub_self]
    simp [walk]
  simp_rw [h1]
  let H : (Fin 2 → ℤ) → ℝ≥0∞ := fun z => ∫⁻ y, g (blockAt 0 n y) (c+z) ∂raw
  have hH : Measurable H := measurable_of_countable _
  calc ∫⁻ x, H (walk x m) ∂raw = ∫⁻ z, H z ∂(raw.map fun x => walk x m) :=
        (lintegral_map hH (measurable_walk m)).symm
    _ = ∑' z, H z * raw {x | walk x m = z} := by
        rw [lintegral_countable']
        refine tsum_congr fun z => ?_
        rw [Measure.map_apply (measurable_walk m) (measurableSet_singleton z)]
        rfl
    _ ≤ ∑' z, H z * κ := ENNReal.tsum_le_tsum fun z => by gcongr; exact hκ z
    _ = κ * ∑' z, H z := by rw [ENNReal.tsum_mul_right, mul_comm]
    _ = _ := by
        congr 1
        exact (Equiv.addLeft c).tsum_eq fun z => ∫⁻ y, g (blockAt 0 n y) z ∂raw

/-- Several separated blocks; larger indices have smaller times. -/
theorem blocks_bound (S : Finset ℤ) (lo n : ℤ → ℕ)
    (g : ℤ → List RawMove → (Fin 2 → ℤ) → ℝ≥0∞) (κ : ℤ → ℝ≥0∞) {K : ℝ≥0∞}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * (lo j + n j) ≤ lo i)
    (hκ : ∀ i ∈ S, ∀ T, 2 * T ≤ lo i → ∀ z, raw {x | walk x (lo i - T) = z} ≤ κ i)
    (hg : ∀ i ∈ S, κ i * ∑' z, ∫⁻ y, g i (blockAt 0 (n i) y) z ∂raw ≤ K) :
    ∫⁻ x, ∏ i ∈ S, (1 + g i (blockAt (lo i) (n i) x) (walk x (lo i))) ∂raw ≤ (1+K)^S.card := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert i S hi ih =>
    have hiS : i ∉ S := fun h => lt_irrefl _ (hi i h)
    have hmem : i ∈ insert i S := Finset.mem_insert_self _ _
    have ih' := ih (fun a ha b hb => hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun a ha => hκ a (Finset.mem_insert_of_mem ha)) (fun a ha => hg a (Finset.mem_insert_of_mem ha))
    set T := S.sup fun j => lo j + n j with hT
    have hTi : 2 * T ≤ lo i := by
      have : T ≤ lo i / 2 := Finset.sup_le fun j hj => by
        have := hsep i hmem j (Finset.mem_insert_of_mem hj) (hi j hj); omega
      omega
    set F : (ℕ → RawMove) → ℝ≥0∞ := fun x =>
      ∏ j ∈ S, (1 + g j (blockAt (lo j) (n j) x) (walk x (lo j))) with hF
    have hFm : Measurable F := Finset.measurable_prod _ fun j _ =>
      measurable_const.add (measurable_read _ _ _ _)
    have hFT : ∀ x y, F (join T x y) = F x := by
      intro x y
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : lo j + n j ≤ T := Finset.le_sup (f := fun j => lo j + n j) hj
      congr 2
      · refine congrArg List.ofFn (funext fun l => ?_)
        have := l.2
        simp only [join]; rw [ite_eq_left (by omega)]
      · funext a
        refine Finset.sum_congr rfl fun l hl => ?_
        have := Finset.mem_range.1 hl
        simp only [join]; rw [ite_eq_left (by omega)]
    have hgm := measurable_read (g i) (lo i) (n i) (lo i)
    simp only [Finset.prod_insert hiS]
    rw [lintegral_join T (F := fun x => (1 + g i (blockAt (lo i) (n i) x) (walk x (lo i))) * F x)
      ((measurable_const.add hgm).mul hFm)]
    have hin : ∀ x, ∫⁻ y, (1 + g i (blockAt (lo i) (n i) (join T x y)) (walk (join T x y) (lo i))) *
        F (join T x y) ∂raw ≤ (1+K) * F x := by
      intro x
      simp_rw [hFT]
      have hm : Measurable fun y => g i (blockAt (lo i) (n i) (join T x y)) (walk (join T x y) (lo i)) :=
        hgm.comp ((measurable_join T).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_mul_const _ (hm.const_add 1), lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      gcongr
      refine le_trans (le_of_eq ?_) ((one_block (g i) (lo i - T) (n i) (walk x T)
        (hκ i hmem T hTi)).trans (hg i hmem))
      refine lintegral_congr fun y => ?_
      rw [block_join (by omega)]
      congr 1
      funext a
      exact walk_join (by omega) x y a
    calc _ ≤ ∫⁻ x, (1+K) * F x ∂raw := lintegral_mono hin
      _ = (1+K) * ∫⁻ x, F x ∂raw := lintegral_const_mul _ hFm
      _ ≤ (1+K) * (1+K)^S.card := by gcongr
      _ = _ := by rw [Finset.card_insert_of_notMem hiS, pow_succ, mul_comm]

/-- The upper lattice estimate, in terms of the infinite raw walk. -/
theorem walk_mass {lam Λ : ℝ} (hl : 0 < lam) (hL : lam ≤ Λ) : ∃ C r₀ : ℝ, 0 < C ∧ 1 < r₀ ∧
    ∀ r ≥ r₀, ∀ n : ℕ, lam * r ≤ n → (n:ℝ) ≤ Λ * r → ∀ z,
      raw {x | walk x n = z} ≤ ENNReal.ofReal (C / ((2 / Real.pi^2) * r * Real.log r) ^ 2) := by
  obtain ⟨C,r₀,hC,hr₀,h⟩ := P393.RawJointUpperMass_of P73.E3_3_of lam Λ hl hL
  refine ⟨C,r₀,hC,hr₀,fun r hr n h1 h2 z => ?_⟩
  refine le_trans (le_of_eq ?_) (h r hr n h1 h2 z)
  have hr' : raw.map (fun (x : ℕ → RawMove) (i : Fin n) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde n := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  rw [← hr', Measure.map_apply (by fun_prop) .of_discrete]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, funext_iff]
  refine forall_congr' fun a => ?_
  have : walk x n a = S20.integerHeight (fun i : Fin n => x i.val) n a := by
    unfold walk S20.integerHeight
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold moveCoord
    fin_cases a <;> simp [i.2]
  rw [this]

end CriticalFK.P1400
