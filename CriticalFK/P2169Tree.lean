import CriticalFK.P2151Plan
import CriticalFK.P2110Births
import CriticalFK.P2135Cuts
import CriticalFK.P2111

/-! P2169, part 1: the names of a tiling, in the tree of the input. Nothing finite occurs. `Known`: every request asks for a part, every part is asked for, the parts cover all births.
Results: every caller of the list has a tree address (`caller_name`), equal addresses have equal names (`names`), a child of the list has its jump (`has_jump`), and behind every jump there is a caller (`behind`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2169
open I01 P873 P865 P1995 P598 P1548
open P1302 (callers)
open P2151 (blank)
open P1598 (rq pc)

/-- What the proof uses of a tiling. -/
structure Known (v : SurfaceInput) (h : ℕ) (u : MosaicMarks) (Λ : List Part) : Prop where
  read : ∀ i r, (mosaicRequests h)[i]? = some r → ∃ P ∈ Λ, Reads v (mosaicRequests h) u i P
  shown : ∀ P ∈ Λ, ∃ i, Reads v (mosaicRequests h) u i P
  proper : ∀ P ∈ Λ, Proper v P
  apart : ∀ P ∈ Λ, ∀ Q ∈ Λ, P ≠ Q → Apart v P Q
  births : ∀ a i k τ, BornAt v a i k τ → ∃ P ∈ Λ, CoversBirth v P a τ
  jumps : ∀ a i, (∃ P ∈ Λ, ∃ c, P.home = some (below' (kid a i) c)) → ∃ P ∈ Λ, P = .bridge a i ∨ ∃ e f, P = .slice a i e f
  names : ∀ q ∈ mosaicRequests h, ∀ q' ∈ mosaicRequests h, ∀ i ≤ q.address.length, ∀ j ≤ q'.address.length, ∀ b,
    TreeName v (q.address.take i) b → TreeName v (q'.address.take j) b → q.address.take i = q'.address.take j
  bands : ∀ q ∈ mosaicRequests h, ∀ t ∈ q.times, t.Interior u
  normal : P1629.NormalQ (mosaicRequests h)

theorem apart_symm {v : SurfaceInput} {P Q : Part} (h : Apart v P Q) : Apart v Q P :=
  ⟨h.2.1,h.1,fun a i e e' => h.2.2.1 a i e' e,fun b e f e' f' h1 h2 => (h.2.2.2 b e' f' e f h2 h1).symm⟩

theorem known_of {r : Full} {h : ℕ} {u : MosaicMarks} {J : List ℕ} {π : List Part} (hπ : Fits r π) (T : Tiles r h u J π) : ∃ Λ, Known r.1.1 h u Λ := by
  obtain ⟨ρ,J',t,hp,hr⟩ := T.others
  have hall : List.Forall₂ (Reads r.1.1 (mosaicRequests h) u) (J ++ J') (π ++ ρ) := List.rel_append T.block hr
  have hlen := hall.length_eq
  refine ⟨π ++ ρ,?_,?_,?_,?_,t.births,fun a i H => t.jumps a i (.inr H),T.names,T.bands,T.normal⟩
  · intro i q hi
    have hm : i ∈ J ++ J' := hp.mem_iff.2 (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
    obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hm
    exact ⟨_,List.getElem_mem (hlen ▸ hn),(List.forall₂_iff_get.1 hall).2 n hn (hlen ▸ hn)⟩
  · intro P hP
    obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hP
    exact ⟨_,(List.forall₂_iff_get.1 hall).2 n (hlen ▸ hn) hn⟩
  · intro P hP
    exact (List.mem_append.1 hP).elim (hπ.proper P) (t.proper P)
  · intro P hP Q hQ hne
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hP
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hQ
    rcases lt_trichotomy i j with l | rfl | l
    · exact List.pairwise_iff_getElem.1 t.apart i j hi hj l
    · exact absurd rfl hne
    · exact apart_symm (List.pairwise_iff_getElem.1 t.apart j i hj hi l)

/-! ### Addresses -/

theorem below_nil (a : S12.Address) : below' a [] = a := by unfold below'; split_ifs with h <;> simp [h]

theorem below_ne {a : S12.Address} (ha : a ≠ []) (b : S12.Address) : below' a b = a ++ b := by unfold below'; rw [ite_eq_right ha]

theorem below_snoc (c : S12.Address) (i : ℕ) (d : S12.Address) : below' d (c ++ [i]) = kid (below' d c) i := by
  rcases eq_or_ne d [] with rfl | hd
  · cases c with
    | nil => rfl
    | cons j c =>
      change (j+1) :: (c ++ [i]) = below' ((j+1) :: c) [i]
      rw [below_ne (by simp)]; rfl
  · rw [below_ne hd, below_ne hd, P598.kid, below_ne (by simp [hd]), List.append_assoc]

theorem below_cons (d : S12.Address) (i : ℕ) (c : S12.Address) : below' (kid d i) c = below' d (i :: c) := by
  rw [below_ne (P2110.child_ne d i).1]
  rcases eq_or_ne d [] with rfl | hd
  · rfl
  · rw [P598.kid, below_ne hd, below_ne hd]; simp

/-- Nothing below the blue root begins with 0. -/
theorem below_blue (c : S12.Address) : (below' [] c).head? ≠ some 0 := by cases c <;> simp [below']


theorem kid_child (a : S12.Address) (i : ℕ) : kid a i = P873.child a i := P1860.kid_child a i

theorem kid_left {a b : S12.Address} {i j : ℕ} (h : P598.kid a i = P598.kid b j) : a = b := by
  rw [kid_child, kid_child] at h
  rw [← P1596.child_drop a i, h, P1596.child_drop]

theorem take_of_under {a b : S12.Address} (h : Under a b) : a.length ≤ b.length ∧ b.take a.length = a := by
  have := (P1596.mem_ancestors.1 (P1597.mem_ancestors.2 h)).1
  exact ⟨this.length_le,(List.prefix_iff_eq_take.1 this).symm⟩

variable {v : SurfaceInput} {h : ℕ} {u : MosaicMarks} {Λ : List Part}

/-- A name of a child in the tree. -/
theorem name_up {A b : S12.Address} {s : ℕ} (H : TreeName v (child A s) b) : ∃ a i, TreeName v A a ∧ b = kid a i := by
  obtain ⟨a,h1,f,κ,ρ,n,-,-,-,h2⟩ := P2136.name_last H
  exact ⟨a,n,h1,h2⟩

/-- The part of a name above. -/
theorem name_under {N B : S12.Address} (H : Under N B) : ∀ b, TreeName v B b → ∃ d c, TreeName v N d ∧ b = below' d c := by
  induction H with
  | refl => exact fun b hb => ⟨b,[],hb,(below_nil b).symm⟩
  | tail _ hs ih =>
    rintro b hb
    obtain ⟨s,rfl⟩ := hs
    obtain ⟨a,i,h1,rfl⟩ := name_up hb
    obtain ⟨d,c,h2,rfl⟩ := ih a h1
    exact ⟨d,c ++ [i],h2,(below_snoc c i d).symm⟩

/-- A name of an address below a child passes through a name of the child. -/
theorem name_through {a : S12.Address} {i : ℕ} (B : S12.Address) : ∀ c, TreeName v B (below' (kid a i) c) → ∃ A s, TreeName v A a ∧ TreeName v (child A s) (kid a i) ∧ Under (child A s) B := by
  have h0 : ∀ c, below' (kid a i) c = kid a i ++ c := fun c => by unfold below'; rw [ite_eq_right (P2110.child_ne a i).1]
  induction B using P964.name_induction with
  | h0 =>
    intro c hc
    have hc : below' (kid a i) c = [] := hc
    rw [h0] at hc
    exact absurd (List.append_eq_nil_iff.1 hc).1 (P2110.child_ne a i).1
  | h1 =>
    intro c hc
    have hc : below' (kid a i) c = [0] := hc
    rw [h0, List.append_eq_singleton_iff] at hc
    rcases hc with ⟨h1,-⟩ | ⟨h1,-⟩
    · exact absurd h1 (P2110.child_ne a i).1
    · exact absurd h1 (P2110.child_ne a i).2
  | h2 n s ih =>
    intro c hc
    obtain ⟨a',m,h1,h2⟩ := name_up hc
    rcases List.eq_nil_or_concat c with rfl | ⟨c',m',rfl⟩
    · rw [below_nil] at h2 hc
      have e : a' = a := (kid_left h2).symm
      exact ⟨n,s,e ▸ h1,hc,.refl⟩
    · rw [List.concat_eq_append, below_snoc] at h2
      have e : a' = below' (kid a i) c' := (kid_left h2).symm
      obtain ⟨A,s',h3,h4,h5⟩ := ih c' (e ▸ h1)
      exact ⟨A,s',h3,h4,h5.tail ⟨s,rfl⟩⟩

/-- The name of a part with a home. -/
theorem home_name {n : ℕ} {P : Part} {b : S12.Address} (hR : Reads v (mosaicRequests h) u n P) (hP : P.home = some b) : ∃ r, (mosaicRequests h)[n]? = some r ∧ ¬ IsCentral r ∧ TreeName v r.address b := by
  cases P <;> simp only [Part.home, Option.some.injEq, reduceCtorEq] at hP <;> subst hP
  · obtain ⟨A,t,t',h1,h2,-⟩ := hR; exact ⟨_,h1,(by rintro ⟨_,_,h⟩; cases h),h2⟩
  · obtain ⟨A,t,h1,h2,-⟩ := hR; exact ⟨_,h1,(by rintro ⟨_,_,h⟩; cases h),h2⟩
  · obtain ⟨A,ε,h1,h2,-⟩ := hR; exact ⟨_,h1,(by rintro ⟨_,_,h⟩; cases h),h2⟩
  · obtain ⟨A,ε,t,t',h1,h2,-⟩ := hR; exact ⟨_,h1,(by rintro ⟨_,_,h⟩; cases h),h2⟩

/-- A request without a home is a slice of the central ring. -/
theorem home_of {n : ℕ} {P : Part} {r : MosaicRequest} (hR : Reads v (mosaicRequests h) u n P) (hr : (mosaicRequests h)[n]? = some r) : (∃ b, P.home = some b ∧ TreeName v r.address b) ∨ r.address = [] := by
  cases hh : P.home with
  | some b =>
    obtain ⟨r',h1,-,h2⟩ := home_name hR hh
    cases hr.symm.trans h1
    exact .inl ⟨b,rfl,h2⟩
  | none =>
    cases P <;> simp only [Part.home, reduceCtorEq] at hh
    obtain ⟨t,t',h1,-⟩ := hR
    cases hr.symm.trans h1
    exact .inr rfl

namespace Known
variable (K : Known v h u Λ)
include K

/-- Every caller of the list has an address in the tree. -/
theorem caller_name {A : S12.Address} (hA : A ∈ callers (blank h)) : ∃ a, TreeName v A a := by
  obtain ⟨r,hr,hu⟩ := P1597.mem_callers.1 hA
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨P,-,hP⟩ := K.read n r hn
  rcases home_of hP hn with ⟨b,-,hb⟩ | hb
  · obtain ⟨d,_,hd,-⟩ := name_under hu b hb
    exact ⟨d,hd⟩
  · obtain ⟨d,_,hd,-⟩ := name_under hu [] (by rw [hb]; rfl)
    exact ⟨d,hd⟩

/-- One name for each caller. -/
theorem same_name {A A' b : S12.Address} (hA : A ∈ callers (blank h)) (hA' : A' ∈ callers (blank h)) (hb : TreeName v A b) (hb' : TreeName v A' b) : A = A' := by
  obtain ⟨r,hr,hu⟩ := P1597.mem_callers.1 hA
  obtain ⟨r',hr',hu'⟩ := P1597.mem_callers.1 hA'
  obtain ⟨l,e⟩ := take_of_under hu
  obtain ⟨l',e'⟩ := take_of_under hu'
  have := K.names r hr r' hr' _ l _ l' b (by rwa [e]) (by rwa [e'])
  rwa [e, e'] at this

/-- **The jump behind which a named child lies**, and its request. -/
theorem has_jump {A : S12.Address} {s : ℕ} (hA : child A s ∈ callers (blank h)) : ∃ a i, TreeName v A a ∧ TreeName v (child A s) (kid a i) ∧ ∃ P ∈ Λ, P = .bridge a i ∨ ∃ e f, P = .slice a i e f := by
  obtain ⟨r,hr,hu⟩ := P1597.mem_callers.1 hA
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨P,hP,hR⟩ := K.read n r hn
  rcases home_of hR hn with ⟨b,h1,hb⟩ | hb
  · obtain ⟨d,c,hd,rfl⟩ := name_under hu b hb
    obtain ⟨a,i,ha,rfl⟩ := name_up hd
    exact ⟨a,i,ha,hd,K.jumps a i ⟨P,hP,c,h1⟩⟩
  · have := (take_of_under hu).1
    rw [show r.address = [] from hb] at this
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 this)) (P1596.child_ne A s).1

/-- A part at a birth of the caller d, whose home lies below d. -/
theorem covers {d : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt v d i k τ) : ∃ P ∈ Λ, (∃ c, P.home = some (below' d c)) ∨ ∃ a₀ i₀ k₀ σ c, BornAt v a₀ i₀ k₀ σ ∧ WorksAt v P a₀ σ ∧ d = below' (kid a₀ i₀) c := by
  obtain ⟨P,hP,H⟩ := K.births d i k τ hb
  refine ⟨P,hP,H.imp_left fun H => ?_⟩
  rcases H with H | ⟨i',-,-,H⟩ | ⟨i',-,b,c,-,h1,h2⟩
  · refine ⟨[],?_⟩
    rw [below_nil]
    cases P <;> first | exact H.elim | exact congrArg some H.1.symm
  · refine ⟨[],?_⟩
    rw [below_nil]
    rcases H with rfl | ⟨_,_,rfl⟩ <;> rfl
  · exact ⟨i' :: c,by rw [h1, h2, below_cons]⟩

/-- **Behind every jump there is a caller of the list.** -/
theorem behind (hB : ∀ d, ∃ i k τ, BornAt v d i k τ) {Q : Part} (hQ : Q ∈ Λ) {a : S12.Address} {i : ℕ} (hj : Q = .bridge a i ∨ ∃ e f, Q = .slice a i e f) :
    ∃ A s, child A s ∈ callers (blank h) ∧ TreeName v A a ∧ TreeName v (child A s) (kid a i) := by
  obtain ⟨i',k,τ,hb⟩ := hB (kid a i)
  obtain ⟨P,hP,⟨c,hc⟩ | ⟨a₀,i₀,k₀,σ,c,h1,h2,h3⟩⟩ := K.covers hb
  · obtain ⟨n,hn⟩ := K.shown P hP
    obtain ⟨r,h1,-,h2⟩ := home_name hn hc
    obtain ⟨A,s,h3,h4,h5⟩ := name_through _ c h2
    exact ⟨A,s,P1597.mem_callers.2 ⟨r,List.mem_of_getElem? h1,h5⟩,h3,h4⟩
  exfalso
  have hne : P ≠ Q := by
    rintro rfl
    rcases hj with rfl | ⟨_,_,rfl⟩ <;> exact h2
  refine (K.apart P hP Q hQ hne).1 a₀ σ h2 (.inr ?_)
  have hh : Q.home = some a := by rcases hj with rfl | ⟨_,_,rfl⟩ <;> rfl
  rcases List.eq_nil_or_concat c with rfl | ⟨c',m,rfl⟩
  · rw [below_nil] at h3
    obtain rfl := kid_left h3
    obtain rfl := P2067.kid_inj h3
    exact .inl ⟨i,k₀,h1,hj⟩
  · rw [List.concat_eq_append, below_snoc] at h3
    exact .inr ⟨i₀,k₀,a,c',h1,hh,kid_left h3⟩

/-- The two roots are callers, and some request works in their disks. -/
theorem root (hB : ∀ d, ∃ i k τ, BornAt v d i k τ) {d : S12.Address} (hd : d = [] ∨ d = [0]) : Occurs (mosaicRequests h) d := by
  obtain ⟨i',k,τ,hb⟩ := hB d
  obtain ⟨P,hP,⟨c,hc⟩ | ⟨a₀,i₀,k₀,σ,c,-,-,h3⟩⟩ := K.covers hb
  · obtain ⟨n,hn⟩ := K.shown P hP
    obtain ⟨r,h1,h0,h2⟩ := home_name hn hc
    refine ⟨r,List.mem_of_getElem? h1,h0,?_⟩
    have red : ∀ c, (below' [0] c).head? = some 0 := fun c => by rw [below_ne (by simp)]; rfl
    rcases P865.under_root r.address with g | g <;> obtain ⟨d',c',g1,g2⟩ := name_under g _ h2
    · obtain rfl : d' = [] := g1
      rcases hd with rfl | rfl
      · exact g
      · exact absurd (g2 ▸ red c) (below_blue c')
    · obtain rfl : d' = [0] := g1
      rcases hd with rfl | rfl
      · exact absurd (g2.symm ▸ red c') (below_blue c)
      · exact g
  · exfalso
    have : below' (kid a₀ i₀) c = kid a₀ i₀ ++ c := by unfold below'; rw [ite_eq_right (P2110.child_ne a₀ i₀).1]
    rw [this] at h3
    rcases hd with rfl | rfl
    · exact (P2110.child_ne a₀ i₀).1 (List.append_eq_nil_iff.1 h3.symm).1
    · rcases List.append_eq_singleton_iff.1 h3.symm with ⟨h1,-⟩ | ⟨h1,-⟩
      · exact (P2110.child_ne a₀ i₀).1 h1
      · exact (P2110.child_ne a₀ i₀).2 h1

end Known
end CriticalFK.P2169
