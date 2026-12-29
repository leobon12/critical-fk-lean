import CriticalFK.P2116Use

/-! P2286: **transports as lists of signs and orders** (`signature_fixed`). If the common labels of two interfaces form finitely many arcs, whose ends and offsets lie in a class of numbers with settled comparisons, then the whole
transport (orientation, order of the branches along the source, their relative order and their signs) is constant along the filter. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 P965
open P2115 (Settles Fixed)
open P2116 (Common Arc OnArc Straight mem_values values_nodup)

/-! ### One stage -/

/-- `dedup` keeps last occurrences: later values have later last keys. -/
theorem dedup_last {κ : Type*} (r : κ → κ → Prop) : ∀ W : List (κ × ℤ), W.Pairwise (fun a b => r a.1 b.1) →
    (W.map Prod.snd).dedup.Pairwise fun u v => ∃ k, (k, v) ∈ W ∧ ∀ k', (k', u) ∈ W → r k' k
  | [], _ => by simp
  | a :: W, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := dedup_last r W h2
    rw [List.map_cons]
    by_cases ha : a.2 ∈ W.map Prod.snd
    · rw [List.dedup_cons_of_mem ha]
      refine ih.imp ?_
      rintro u v ⟨k, k1, k2⟩
      refine ⟨k, List.mem_cons_of_mem _ k1, fun k' hk => ?_⟩
      rcases List.mem_cons.1 hk with hk | hk
      · have := h1 _ k1; rw [← hk] at this; exact this
      · exact k2 k' hk
    · rw [List.dedup_cons_of_notMem ha, List.pairwise_cons]
      constructor
      · intro v hv
        obtain ⟨⟨k, v'⟩, k1, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
        refine ⟨k, List.mem_cons_of_mem _ k1, fun k' hk => ?_⟩
        rcases List.mem_cons.1 hk with hk | hk
        · have := h1 _ k1; rw [← hk] at this; exact this
        · exact (ha (List.mem_map.2 ⟨_, hk, rfl⟩)).elim
      · refine ih.imp_of_mem ?_
        rintro u v hu - ⟨k, k1, k2⟩
        refine ⟨k, List.mem_cons_of_mem _ k1, fun k' hk => ?_⟩
        rcases List.mem_cons.1 hk with hk | hk
        · exact (ha (by rw [← hk]; exact List.mem_dedup.1 hu)).elim
        · exact k2 k' hk

/-- The numbers of the source go up, the numbers of one label in the consumer go up. -/
def Rising (S T : List (ℕ × ℕ)) : Prop := S.Pairwise (fun a b => a.2 < b.2) ∧ T.Pairwise fun a b => a.1 = b.1 → a.2 ≤ b.2

/-- The branches in the order of their last common labels. -/
theorem values_last {S T : List (ℕ × ℕ)} (h : Rising S T) (rev : Bool) : (transportValues S T rev).Pairwise fun u v =>
    ∃ d b, Common S T d b ∧ v = b - (if rev then -1 else 1) * d ∧ ∀ d' b', Common S T d' b' → u = b' - (if rev then -1 else 1) * d' → d' < d ∨ d' = d ∧ b' < b := by
  let s : ℤ := if rev then -1 else 1
  let W : List ((ℤ × ℤ) × ℤ) := S.flatMap fun a => (T.filter fun b => b.1 = a.1).map fun b => (((a.2 : ℤ), (b.2 : ℤ)), (b.2 : ℤ) - s * (a.2 : ℤ))
  let r : ℤ × ℤ → ℤ × ℤ → Prop := fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2
  have e : transportValues S T rev = (W.map Prod.snd).dedup := by
    simp only [W, List.map_flatMap, List.map_map]; rfl
  have mW : ∀ d b z, ((d, b), z) ∈ W ↔ Common S T d b ∧ z = b - s * d := by
    intro d b z
    simp only [W, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨v, d', h1, v', b', ⟨h2, h3⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨⟨v, d', b', h1, by rw [← h3]; exact h2, rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨v, d', b', h1, h2, rfl, rfl⟩, rfl⟩
      exact ⟨v, d', h1, v, b', ⟨h2, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  have hW : W.Pairwise fun a b => r a.1 b.1 := by
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, h.1.imp fun {a b} hab x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      refine (h.2.filter _).imp_of_mem fun {b c} hb hc hbc => .inr ⟨rfl, ?_⟩
      have h1 := of_decide_eq_true (List.mem_filter.1 hb).2
      have h2 := of_decide_eq_true (List.mem_filter.1 hc).2
      exact Int.ofNat_le.2 (hbc (h1.trans h2.symm))
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact .inl (Int.ofNat_lt.2 hab)
  rw [e]
  refine ((dedup_last r W hW).and (List.nodup_dedup _)).imp ?_
  rintro u v ⟨⟨⟨d, b⟩, k1, k2⟩, huv⟩
  obtain ⟨h1, h2⟩ := (mW _ _ _).1 k1
  exact ⟨d, b, h1, h2, fun d' b' h3 h4 => (k2 (d', b') ((mW _ _ _).2 ⟨h3, h4⟩)).imp_right fun h5 => ⟨h5.1, h5.2.lt_of_ne fun h6 => huv (by have e1 : d' = d := h5.1; have e2 : b' = b := h6; rw [h4, h2, e1, e2])⟩⟩

/-- Order of the values u, v of finitely many items with the last keys D. -/
def Prec {κ : Type*} (A : List κ) (z D : κ → ℤ) (u v : ℤ) : Prop := ∃ r ∈ A, z r = v ∧ ∀ q ∈ A, z q = u → D q < D r ∨ D q = D r ∧ u < v

/-- **The signature depends only on the comparisons of the items.** -/
theorem signature_same {κ : Type*} {A : List κ} {z D z' D' : κ → ℤ} (h1 : ∀ q ∈ A, ∀ r ∈ A, (z q < z r ↔ z' q < z' r)) (h2 : ∀ q ∈ A, ∀ r ∈ A, (D q < D r ↔ D' q < D' r)) (h3 : ∀ q ∈ A, Int.sign (z q) = Int.sign (z' q))
    {l l' : List ℤ} (n : l.Nodup) (n' : l'.Nodup) (m : ∀ u, u ∈ l ↔ ∃ q ∈ A, z q = u) (m' : ∀ u, u ∈ l' ↔ ∃ q ∈ A, z' q = u) (o : l.Pairwise (Prec A z D)) (o' : l'.Pairwise (Prec A z' D')) :
    (l.map fun u => ((l.filter (· < u)).length, Int.sign u)) = l'.map fun u => ((l'.filter (· < u)).length, Int.sign u) := by
  have e1 : ∀ q ∈ A, ∀ r ∈ A, (z q = z r ↔ z' q = z' r) := fun q hq r hr => by
    have a := h1 q hq r hr; have b := h1 r hr q hq; omega
  have e2 : ∀ q ∈ A, ∀ r ∈ A, (D q = D r ↔ D' q = D' r) := fun q hq r hr => by
    have a := h2 q hq r hr; have b := h2 r hr q hq; omega
  let f : ℤ → ℤ := fun u => if h : ∃ q ∈ A, z q = u then z' h.choose else 0
  have hf : ∀ q ∈ A, f (z q) = z' q := fun q hq => by
    have h : ∃ p ∈ A, z p = z q := ⟨q, hq, rfl⟩
    simp only [f, dite_eq_left h]
    exact (e1 _ h.choose_spec.1 _ hq).1 h.choose_spec.2
  have key : l' = l.map f := by
    have p : l'.Perm (l.map f) := by
      refine (List.perm_ext_iff_of_nodup n' ?_).2 fun u => ?_
      · refine (List.nodup_map_iff_inj_on n).2 fun u hu v hv huv => ?_
        obtain ⟨q, hq, rfl⟩ := (m u).1 hu
        obtain ⟨r, hr, rfl⟩ := (m v).1 hv
        rw [hf q hq, hf r hr] at huv
        exact (e1 q hq r hr).2 huv
      · rw [m', List.mem_map]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨z q, (m _).2 ⟨q, hq, rfl⟩, hf q hq⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨q, hq, rfl⟩ := (m v).1 hv
          exact ⟨q, hq, (hf q hq).symm⟩
    refine List.Perm.eq_of_pairwise (le := Prec A z' D') ?_ o' ?_ p
    · rintro u v - - ⟨r, hr, rfl, k⟩ ⟨q, hq, rfl, k'⟩
      have a := k q hq rfl; have b := k' r hr rfl
      omega
    · rw [List.pairwise_map]
      refine o.imp_of_mem fun {u v} hu hv ⟨r, hr, k1, k2⟩ => ?_
      obtain ⟨p, hp, rfl⟩ := (m u).1 hu
      subst k1
      refine ⟨r, hr, (hf r hr).symm, fun q hq h => ?_⟩
      rw [hf p hp] at h
      rw [hf p hp, hf r hr, ← h2 q hq r hr, ← e2 q hq r hr, ← h1 p hp r hr]
      exact k2 q hq ((e1 q hq p hp).2 h)
  subst key
  rw [List.map_map]
  refine List.map_congr_left fun u hu => ?_
  obtain ⟨q, hq, rfl⟩ := (m u).1 hu
  refine Prod.ext ?_ ?_
  · simp only [Function.comp, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr fun v hv => ?_)
    obtain ⟨r, hr, rfl⟩ := (m v).1 hv
    simp only [Function.comp, hf q hq, hf r hr, decide_eq_decide]
    exact h1 r hr q hq
  · simp only [Function.comp, hf q hq]; exact h3 q hq

/-! ### Along a filter -/

variable {ι : Type} {F : Filter ι}

/-- A class of numbers whose comparisons settle. -/
structure Cl (F : Filter ι) (K : Set (ι → ℤ)) : Prop where
  const : ∀ c : ℤ, (fun _ => c) ∈ K
  sub : ∀ {y y' : ι → ℤ}, y ∈ K → y' ∈ K → (fun j => y j - y' j) ∈ K
  congr : ∀ {y y' : ι → ℤ}, y ∈ K → (∀ᶠ j in F, y' j = y j) → y' ∈ K
  lt : ∀ {y y' : ι → ℤ}, y ∈ K → y' ∈ K → Settles F fun j => y j < y' j

namespace Cl
variable {K : Set (ι → ℤ)} {y y' : ι → ℤ} (C : Cl F K)
include C

theorem neg (h : y ∈ K) : (fun j => - y j) ∈ K := C.congr (C.sub (C.const 0) h) (.of_forall fun j => (zero_sub _).symm)
theorem add (h : y ∈ K) (h' : y' ∈ K) : (fun j => y j + y' j) ∈ K := C.congr (C.sub h (C.neg h')) (.of_forall fun j => (sub_neg_eq_add _ _).symm)
theorem unit {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (h : y ∈ K) : (fun j => σ * y j) ∈ K := by
  rcases hσ with rfl | rfl
  · exact C.congr h (.of_forall fun j => one_mul _)
  · exact C.congr (C.neg h) (.of_forall fun j => neg_one_mul _)
theorem le (h : y ∈ K) (h' : y' ∈ K) : Settles F fun j => y j ≤ y' j := (C.lt h' h).not.congr (.of_forall fun _ => not_lt.symm)
theorem eq (h : y ∈ K) (h' : y' ∈ K) : Settles F fun j => y j = y' j := ((C.le h h').and (C.le h' h)).congr (.of_forall fun _ => le_antisymm_iff)

theorem sign [F.NeBot] (h : y ∈ K) : Fixed F fun j => Int.sign (y j) := by
  rcases C.lt h (C.const 0) with a | a
  · exact ⟨-1, a.mono fun _ h => Int.sign_eq_neg_one_of_neg h⟩
  rcases C.lt (C.const 0) h with b | b
  · exact ⟨1, b.mono fun _ h => Int.sign_eq_one_of_pos h⟩
  · exact ⟨0, (a.and b).mono fun j ⟨h, h'⟩ => by
      have : y j = 0 := le_antisymm (not_lt.1 h') (not_lt.1 h)
      exact (congrArg Int.sign this).trans rfl⟩
end Cl

/-- The whole transport. -/
def carry3 (S T : List (ℕ × ℕ)) : Bool × List (ℕ × ℤ) := (transportReversed S T, transportSignature S T (transportReversed S T))

/-- The arcs in the numbers b of the consumer: d = V + σ b for lo ≤ b < hi. -/
def Pieces (F : Filter ι) (K : Set (ι → ℤ)) (σ : ℤ) (S T : ι → List (ℕ × ℕ)) : Prop :=
  ∃ A : List (Arc ι), (∀ q ∈ A, q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2 ∈ K ∧ ∀ᶠ j in F, q.1 j < q.2.1 j) ∧ ∀ᶠ j in F, ∀ d b, Common (S j) (T j) d b ↔ OnArc σ A j b d

variable {K : Set (ι → ℤ)} {σ : ℤ} {S T : ι → List (ℕ × ℕ)}

/-- One orientation, in which the values are constant on the arcs. -/
theorem straight_fixed [F.NeBot] (C : Cl F K) (hσ : σ = 1 ∨ σ = -1) (H : Pieces F K σ S T) (hR : ∀ᶠ j in F, Rising (S j) (T j)) (hr : ∀ᶠ j in F, transportReversed (S j) (T j) = decide (σ = -1)) :
    Fixed F fun j => carry3 (S j) (T j) := by
  obtain ⟨A, a1, a2⟩ := H
  let z : Arc ι → ι → ℤ := fun q j => - (σ * q.2.2 j)
  let D : Arc ι → ι → ℤ := fun q j => q.2.2 j + σ * (if σ = 1 then q.2.1 j - 1 else q.1 j)
  have kz : ∀ q ∈ A, z q ∈ K := fun q hq => C.neg (C.unit hσ (a1 q hq).2.2.1)
  have kD : ∀ q ∈ A, D q ∈ K := fun q hq => by
    obtain ⟨k1, k2, k3, -⟩ := a1 q hq
    refine C.add k3 (C.unit hσ ?_)
    by_cases h : σ = 1
    · simpa only [ite_eq_left h] using C.sub k2 (C.const 1)
    · simpa only [ite_eq_right h] using k1
  have hs : (if decide (σ = -1) = true then (-1 : ℤ) else 1) = σ := by rcases hσ with rfl | rfl <;> simp
  have sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨t, ht⟩ : Fixed F fun j => A.map fun q => (A.map fun r => (z q j < z r j, D q j < D r j), Int.sign (z q j)) :=
    .list A fun q hq => (Fixed.list A fun r hr => (C.lt (kz q hq) (kz r hr)).fixed.prod (C.lt (kD q hq) (kD r hr)).fixed).prod (C.sign (kz q hq))
  have good : ∀ᶠ j in F, transportReversed (S j) (T j) = decide (σ = -1) ∧ (∀ u, u ∈ transportValues (S j) (T j) (decide (σ = -1)) ↔ ∃ q ∈ A, z q j = u) ∧
      (transportValues (S j) (T j) (decide (σ = -1))).Pairwise (Prec A (z · j) (D · j)) := by
    filter_upwards [hR, hr, a2, P2116.all_list fun q hq => (a1 q hq).2.2.2] with j h1 h2 h3 h4
    have val : ∀ (q : Arc ι) (b : ℤ), b - σ * (q.2.2 j + σ * b) = z q j := fun q b => by simp only [z]; linear_combination (-b) * sq
    refine ⟨h2, fun u => ?_, ?_⟩
    · rw [mem_values, hs]
      constructor
      · rintro ⟨v, d, b, k1, k2, rfl⟩
        obtain ⟨q, hq, k3, k4, k5⟩ := (h3 d b).1 ⟨v, d, b, k1, k2, rfl, rfl⟩
        exact ⟨q, hq, by rw [k5, val]⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨v, d, b, k1, k2, k3, k4⟩ := (h3 _ (q.1 j)).2 ⟨q, hq, le_rfl, h4 q hq, rfl⟩
        exact ⟨v, d, b, k1, k2, by rw [k3, k4, val]⟩
    · have := values_last h1 (decide (σ = -1))
      rw [hs] at this
      refine this.imp ?_
      rintro u v ⟨d, b, k1, rfl, k2⟩
      obtain ⟨r, hr, k3, k4, rfl⟩ := (h3 d b).1 k1
      refine ⟨r, hr, (val r b).symm, fun q hq hu => ?_⟩
      have h5 := h4 q hq
      have top : ∃ b', q.1 j ≤ b' ∧ b' < q.2.1 j ∧ D q j = q.2.2 j + σ * b' := by
        by_cases h : σ = 1
        · exact ⟨q.2.1 j - 1, by omega, by omega, by simp only [D, ite_eq_left h]⟩
        · exact ⟨q.1 j, le_rfl, h5, by simp only [D, ite_eq_right h]⟩
      obtain ⟨b', k5, k6, k7⟩ := top
      have k8 := k2 (D q j) b' ((h3 _ _).2 ⟨q, hq, k5, k6, k7⟩) (by rw [← hu, k7, val])
      have k9 : r.2.2 j + σ * b ≤ D r j := by
        rcases hσ with h | h
        · simp only [D, h, ite_true]; omega
        · simp only [D, h, show ¬ ((-1 : ℤ) = 1) by norm_num, ite_false]; omega
      rw [← hu, val]
      have v1 := val q b'; have v2 := val r b
      rw [← k7] at v1
      rcases hσ with h | h <;> simp only [h] at v1 v2 k8 k9 ⊢ <;> omega
  obtain ⟨j₀, h0, g0⟩ := (ht.and good).exists
  refine ⟨carry3 (S j₀) (T j₀), (ht.and good).mono fun j ⟨h, g⟩ => ?_⟩
  have e := h.trans h0.symm
  have e1 := fun q hq => Prod.ext_iff.1 (List.map_inj_left.1 e q hq)
  have e2 := fun q hq r hr => Prod.ext_iff.1 (List.map_inj_left.1 (e1 q hq).1 r hr)
  change (transportReversed (S j) (T j), transportSignature (S j) (T j) (transportReversed (S j) (T j))) = (transportReversed (S j₀) (T j₀), transportSignature (S j₀) (T j₀) (transportReversed (S j₀) (T j₀)))
  rw [g.1, g0.1]
  refine Prod.ext rfl ?_
  exact signature_same (A := A) (z := (z · j)) (D := (D · j)) (z' := (z · j₀)) (D' := (D · j₀)) (fun q hq r hr => iff_of_eq (e2 q hq r hr).1) (fun q hq r hr => iff_of_eq (e2 q hq r hr).2)
    (fun q hq => (e1 q hq).2) values_nodup values_nodup g.2.1 g0.2.1 g.2.2 g0.2.2

/-- **Transports settle.** -/
theorem pieces_fixed [F.NeBot] (C : Cl F K) (hσ : σ = 1 ∨ σ = -1) (H : Pieces F K σ S T) (hR : ∀ᶠ j in F, Rising (S j) (T j)) (hD : Straight F σ S T) : Fixed F fun j => carry3 (S j) (T j) := by
  obtain ⟨A, a1, a2⟩ := id H
  -- only the number 0 in the consumer
  have hz : Settles F fun j => ∃ q ∈ A, ¬ (q.1 j = 0 ∧ q.2.1 j = 1) := P2116.settles_list A fun q hq => ((C.eq (a1 q hq).1 (C.const 0)).and (C.eq (a1 q hq).2.1 (C.const 1))).not
  rcases hz with hz | hz
  · refine straight_fixed C hσ H hR ?_
    filter_upwards [hz, a2, hD, P2116.all_list fun q hq => (a1 q hq).2.2.2] with j ⟨q, hq, h1⟩ h2 h3 h4
    refine h3.resolve_right fun h3 => h1 ?_
    have h5 := h4 q hq
    have k1 := h3 _ _ ((h2 _ (q.1 j)).2 ⟨q, hq, le_rfl, h5, rfl⟩)
    have k2 := h3 _ _ ((h2 _ (q.2.1 j - 1)).2 ⟨q, hq, by omega, by omega, rfl⟩)
    omega
  · have z0 : ∀ᶠ j in F, ∀ d b, Common (S j) (T j) d b → b = 0 := by
      filter_upwards [hz, a2] with j h1 h2 d b h3
      obtain ⟨q, hq, h4, h5, -⟩ := (h2 d b).1 h3
      push Not at h1
      have := h1 q hq; omega
    refine straight_fixed (σ := 1) C (.inl rfl) ⟨A, a1, ?_⟩ hR ?_
    · filter_upwards [a2, z0, hz] with j h1 h2 h3 d b
      push Not at h3
      rw [h1]
      refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun h4 => and_congr_right fun h5 => ?_
      have := h3 q hq
      rw [show b = 0 by omega]; simp
    · filter_upwards [z0] with j h
      have := P2116.flat_values (S := S j) (T := T j) fun v d b h1 h2 => by exact_mod_cast h d b ⟨v, d, b, h1, h2, rfl, rfl⟩
      simp [transportReversed, transportSignature, this]

end CriticalFK.P2286
#print axioms CriticalFK.P2286.pieces_fixed
