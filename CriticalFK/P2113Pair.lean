import CriticalFK.P2113Defs
import CriticalFK.P1680
import CriticalFK.P1983Read

/-! P2113: readings of two sequences of finite maps at the same time. `Both A B ring n n' y y'`: y is a reading of the run A at the caller n, y' the reading of the run B at the caller n' WITH THE SAME NAME (the same tree of
constructors as in `P1645.Seen`, for both runs). `Agree y y'`: both are eventually one constant. The aim (`P2113Algebra`): if y is eventually constant, then `Agree y y'`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645

/-! ## Pairs of constant sequences -/

/-- One constant for both. -/
def Agree (y y' : ℕ → ℤ) : Prop := ∃ c, (∀ᶠ j in atTop, y j = c) ∧ ∀ᶠ j in atTop, y' j = c

theorem Agree.fixed {y y'} (H : Agree y y') : Fixed y := H.imp fun _ h => h.1
theorem Agree.const (c : ℤ) : Agree (fun _ => c) fun _ => c := ⟨c, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
theorem Agree.symm {y y'} (H : Agree y y') : Agree y' y := H.imp fun _ h => h.symm

theorem Agree.congr {y y' z z' : ℕ → ℤ} (H : Agree y y') (h : y =ᶠ[atTop] z) (h' : y' =ᶠ[atTop] z') : Agree z z' := by
  obtain ⟨c, h1, h2⟩ := H
  exact ⟨c, by filter_upwards [h, h1] with j a b using a.symm.trans b, by filter_upwards [h', h2] with j a b using a.symm.trans b⟩

/-- The pairs which agree are a group. -/
def agreeGroup : AddSubgroup ((ℕ → ℤ) × (ℕ → ℤ)) where
  carrier := {z | Agree z.1 z.2}
  zero_mem' := .const 0
  add_mem' := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, h1, h2⟩ ⟨d, k1, k2⟩
    exact ⟨c + d, (h1.and k1).mono fun j h => congrArg₂ (· + ·) h.1 h.2, (h2.and k2).mono fun j h => congrArg₂ (· + ·) h.1 h.2⟩
  neg_mem' := by
    rintro ⟨a, a'⟩ ⟨c, h1, h2⟩
    exact ⟨-c, h1.mono fun j h => congrArg Neg.neg h, h2.mono fun j h => congrArg Neg.neg h⟩

theorem Agree.add {y y' z z'} (H : Agree y y') (K : Agree z z') : Agree (fun j => y j + z j) fun j => y' j + z' j := agreeGroup.add_mem (x := (y, y')) (y := (z, z')) H K
theorem Agree.sub {y y' z z'} (H : Agree y y') (K : Agree z z') : Agree (fun j => y j - z j) fun j => y' j - z' j := agreeGroup.sub_mem (x := (y, y')) (y := (z, z')) H K

/-- `P1680.cancel_side` in the quotient by any subgroup. -/
theorem cancel_side {M : Type} [AddCommGroup M] (H : AddSubgroup M) {N : ℕ} {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {t : F14.Side → ℝ} {d : ℤ} (hc : P1680.Cancels S e y t d)
    (u : Fin N → M) (v : F14.Side → M) (h0 : ∀ k, y k = 0 → u k ∈ H) (h1 : ∀ k k', S k = S k' → y k = y k' → u k - u k' ∈ H) (h2 : ∀ k, y k = t (S k) → u k - v (S k) ∈ H)
    (h3 : ∀ s, t s = 0 → v s ∈ H) (s : F14.Side) : (∑ k with S k = s, e k • u k) - d • v s ∈ H := by
  refine (QuotientAddGroup.eq_iff_sub_mem).1 ?_
  have mk_eq : ∀ {a b : M}, a - b ∈ H → (a : M ⧸ H) = b := fun h => (QuotientAddGroup.eq_iff_sub_mem).2 h
  let g : ℝ → M ⧸ H := fun x => if x = 0 then 0 else if x = t s then (v s : M ⧸ H) else if h : ∃ k, S k = s ∧ y k = x then (u h.choose : M ⧸ H) else 0
  have hg : ∀ k, S k = s → (u k : M ⧸ H) = g (y k) := fun k hk => by
    simp only [g]
    split_ifs with q1 q2 q3
    · exact (QuotientAddGroup.eq_zero_iff _).2 (h0 k q1)
    · subst hk; exact mk_eq (h2 k q2)
    · exact mk_eq (h1 _ _ (hk.trans q3.choose_spec.1.symm) q3.choose_spec.2.symm)
    · exact absurd ⟨k, hk, rfl⟩ q3
  have e1 : ((∑ k with S k = s, e k • u k : M) : M ⧸ H) = ∑ k with S k = s, e k • g (y k) := by
    rw [← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_zsmul, QuotientAddGroup.mk'_apply, hg k (Finset.mem_filter.1 hk).2]
  let T : Finset ℝ := insert (t s) (Finset.univ.image y)
  have e2 : ∀ x ∈ T, ∑ k ∈ (Finset.univ.filter fun k => S k = s) with y k = x, e k • g (y k) = if x = t s then d • (v s : M ⧸ H) else 0 := fun x _ => by
    have e3 : ∑ k ∈ (Finset.univ.filter fun k => S k = s) with y k = x, e k • g (y k) = (∑ k with S k = s ∧ y k = x, e k) • g x := by
      rw [Finset.filter_filter]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (map_sum (zmultiplesHom _ (g x)) e _).symm
      rw [(Finset.mem_filter.1 hk).2.2]; rfl
    rw [e3]
    by_cases hx : x = 0
    · have : g x = 0 := by simp only [g, ite_eq_left hx]
      rw [this, smul_zero]
      split_ifs with h4
      · rw [(QuotientAddGroup.eq_zero_iff _).2 (h3 s (h4.symm.trans hx)), smul_zero]
      · rfl
    · rw [hc s x hx]
      split_ifs with h4
      · simp only [g, ite_eq_right hx, ite_eq_left h4]
      · rw [zero_smul]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := y) (t := T) (fun k _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
    Finset.sum_congr rfl e2, Finset.sum_ite_eq' T (t s), ite_eq_left (Finset.mem_insert_self _ _)]
  rfl

theorem cancel_group {M : Type} [AddCommGroup M] (H : AddSubgroup M) {N : ℕ} {S : Fin N → F14.Side} {e : Fin N → ℤ} {y : Fin N → ℝ} {t : F14.Side → ℝ} {d : ℤ} (hc : P1680.Cancels S e y t d)
    (u : Fin N → M) (v : F14.Side → M) (h0 : ∀ k, y k = 0 → u k ∈ H) (h1 : ∀ k k', S k = S k' → y k = y k' → u k - u k' ∈ H) (h2 : ∀ k, y k = t (S k) → u k - v (S k) ∈ H)
    (h3 : ∀ s, t s = 0 → v s ∈ H) : (∑ k, e k • u k) - d • (v .left + v .right) ∈ H := by
  have e4 : (Finset.univ.filter fun k => ¬ S k = .left) = Finset.univ.filter fun k => S k = .right :=
    Finset.filter_congr fun k _ => by cases S k <;> simp
  have e3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => S k = .left) (fun k => e k • u k)
  rw [e4] at e3
  rw [← e3, smul_add]
  convert H.add_mem (cancel_side H hc u v h0 h1 h2 h3 .left) (cancel_side H hc u v h0 h1 h2 h3 .right) using 1
  abel

/-! ## Names of cuts -/

/-- One cut of the clocks of n and n', by its name. -/
inductive TwinCut (h h' : ℕ) (n n' : S12.Address) : MosaicTime → MosaicTime → Prop
  | start : TwinCut h h' n n' .start .start
  | first {i r r'} : (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' → r.address = n → r'.address = n' → P866.moves r = true → P866.moves r' = true →
      TwinCut h h' n n' (P1983.beg i r) (P1983.beg i r')
  | last {i r r'} : (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' → r.address = n → r'.address = n' → P866.moves r = true → P866.moves r' = true →
      TwinCut h h' n n' (P1983.en i r) (P1983.en i r')

theorem TwinCut.symm {h h' n n' t t'} (H : TwinCut h h' n n' t t') : TwinCut h' h n' n t' t := by
  cases H with
  | start => exact .start
  | first a b c d e f => exact .first b a d c f e
  | last a b c d e f => exact .last b a d c f e

theorem TwinCut.cut {h h' n n' t t'} (H : TwinCut h h' n n' t t') : IsCut h n t := by
  cases H with
  | start => exact .start
  | first a b c d e f => exact c ▸ (P1983.cuts a).1
  | last a b c d e f => exact c ▸ (P1983.cuts a).2

/-! ## Readings of two runs -/

/-- A sequence of finite maps with their scales, a list of requests and marks. -/
structure Run where
  X : ℕ → PalmSample
  P : ℕ → ℝ
  h : ℕ
  m : MosaicMarks

def run {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) : Run := ⟨fun j => p.finite j z.1, p.scale, h, z.2⟩

namespace Run
def low (A : Run) (n : S12.Address) (t u : MosaicTime) (s : F14.Side) : ℕ → ℤ := lowAt A.X A.P A.h A.m n t u s
def source (A : Run) (n : S12.Address) (j : ℕ) : ℤ := sourceAt (A.X j) n
def rim (A : Run) (n : S12.Address) (j : ℕ) : ℤ := rimLen (A.X j) n
def Seen (A : Run) (ring : Bool) : S12.Address → (ℕ → ℤ) → Prop := P1645.Seen ring A.X A.P A.h A.m
/-- n' is cut off from n by the bridge of the request i, from some size on. -/
def Bridge (A : Run) (i : ℕ) (n n' : S12.Address) : Prop :=
  (∃ r, (mosaicRequests A.h)[i]? = some r ∧ r.address = n ∧ r.isJump = true) ∧ ∀ᶠ j in atTop, ∃ z e s k, BornAt (A.X j) (A.P j) A.h A.m n n' i z e ∧ e.step = .bridge s k
/-- Begin or end of the slice number i. -/
def cut (A : Run) (i : ℕ) (e : Bool) : MosaicTime := match (mosaicRequests A.h)[i]? with
  | some (.central a b) | some (.chunk _ _ a b) => if e then b else a
  | _ => .start
/-- Outer (b = false) or inner number at the end e of the slice i. -/
def ring (A : Run) (b : Bool) (i : ℕ) (e : Bool) (j : ℕ) : ℤ := P1681.ringNum (A.X j) (A.P j) A.h A.m b i (A.cut i e)
end Run

/-- The pairs of readings with one name. The property L says which ring numbers are read at which callers. -/
inductive Both (A B : Run) (L : S12.Address → S12.Address → Bool → ℕ → Bool → Prop) : S12.Address → S12.Address → (ℕ → ℤ) → (ℕ → ℤ) → Prop
  | const (n n') (c : ℤ) : Both A B L n n' (fun _ => c) fun _ => c
  | low {n n' t t' u u'} (s) : TwinCut A.h B.h n n' t t' → TwinCut A.h B.h n n' u u' → Both A B L n n' (A.low n t u s) (B.low n' t' u' s)
  | source (n n') : Both A B L n n' (A.source n) (B.source n')
  | sub {n n' y y' z z'} : Both A B L n n' y y' → Both A B L n n' z z' → Both A B L n n' (fun j => y j - z j) fun j => y' j - z' j
  | congr {n n' y y' z z'} : Both A B L n n' y y' → y =ᶠ[atTop] z → y' =ᶠ[atTop] z' → Both A B L n n' z z'
  | up {n n' k k' i y y'} : Both A B L n n' y y' → A.Bridge i n k → B.Bridge i n' k' → Both A B L k k' y y'
  | ring {n n' b i e} : L n n' b i e → Both A B L n n' (A.ring b i e) (B.ring b i e)

/-- No ring numbers. -/
def NoRing : S12.Address → S12.Address → Bool → ℕ → Bool → Prop := fun _ _ _ _ _ => False

section closure
variable {A B : Run} {L : S12.Address → S12.Address → Bool → ℕ → Bool → Prop} {n n' : S12.Address} {y y' z z' : ℕ → ℤ}

theorem Both.symm (H : Both A B L n n' y y') : Both B A (fun n' n => L n n') n' n y' y := by
  induction H with
  | const n n' c => exact .const n' n c
  | low s a b => exact .low s a.symm b.symm
  | source n n' => exact .source n' n
  | sub _ _ i1 i2 => exact i1.sub i2
  | congr _ a b i => exact i.congr b a
  | up _ a b i => exact i.up b a
  | ring h => exact .ring h

theorem Both.add (h1 : Both A B L n n' y y') (h2 : Both A B L n n' z z') : Both A B L n n' (fun j => y j + z j) fun j => y' j + z' j :=
  (h1.sub ((Both.const n n' 0).sub h2)).congr (.of_forall fun j => by ring) (.of_forall fun j => by ring)

theorem Both.addc (h1 : Both A B L n n' y y') (c : ℤ) : Both A B L n n' (fun j => y j + c) fun j => y' j + c := h1.add (.const n n' c)

theorem Both.nsmul (h1 : Both A B L n n' y y') (k : ℕ) : Both A B L n n' (fun j => (k : ℤ) * y j) fun j => (k : ℤ) * y' j := by
  induction k with
  | zero => exact (Both.const n n' 0).congr (.of_forall fun j => by simp) (.of_forall fun j => by simp)
  | succ k ih => exact (ih.add h1).congr (.of_forall fun j => by push_cast; ring) (.of_forall fun j => by push_cast; ring)

theorem Both.zsmul (h1 : Both A B L n n' y y') (q : ℤ) : Both A B L n n' (fun j => q * y j) fun j => q * y' j := by
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact h1.nsmul k
  · exact ((Both.const n n' 0).sub (h1.nsmul k)).congr (.of_forall fun j => by push_cast; ring) (.of_forall fun j => by push_cast; ring)

/-- Without ring numbers y is a reading of A. -/
theorem Both.seen (H : Both A B NoRing n n' y y') : A.Seen false n y := by
  induction H with
  | const n n' c => exact P1645.Seen.const n c
  | low s a b => exact P1645.Seen.low a.cut b.cut
  | source n n' => exact P1645.Seen.source n
  | sub _ _ i1 i2 => exact P1645.Seen.sub i1 i2
  | congr _ a b i => exact P1645.Seen.congr i a
  | up _ a b i =>
    obtain ⟨⟨r, h1, h2, h3⟩, h4⟩ := a
    exact P1645.Seen.up h1 h2 h3 i h4
  | ring h => exact h.elim

theorem Both.mono {L' : S12.Address → S12.Address → Bool → ℕ → Bool → Prop} (hL : ∀ n n' b i e, L n n' b i e → L' n n' b i e) (H : Both A B L n n' y y') : Both A B L' n n' y y' := by
  induction H with
  | const n n' c => exact .const n n' c
  | low s a b => exact .low s a b
  | source n n' => exact .source n n'
  | sub _ _ i1 i2 => exact i1.sub i2
  | congr _ a b i => exact i.congr a b
  | up _ a b i => exact i.up a b
  | ring h => exact .ring (hL _ _ _ _ _ h)
end closure

end CriticalFK.P2113
