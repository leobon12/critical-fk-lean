import CriticalFK.P2140Pair

/-! P2140: THE FINITE STATEMENT. If slots near finitely many labels of an entry have the same fate as the labels at all listed callers which keep the
list, and the sides of these callers are long until the births of the listed children, then the table gives the same balls with these slots
as labels. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}
  {d : FanCaller (ST1.representative x.1.1)} {d' : FanCaller (ST1.representative y.1.1)} {N : ℕ} {σ Q : ℕ → ℕ}

/-- All callers from d down to a keep the list of d. -/
def Keeps (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (a : S12.Address) : Prop :=
  ∀ i ≤ a.length, ∀ c, descendCaller x d (a.take i) = some c → c.fresh = false

/-- What is used of the listed callers. -/
structure Table' (x : FiniteSample k) (T : Table) (d : FanCaller (ST1.representative x.1.1)) (N : ℕ) (σ Q : ℕ → ℕ) : Prop where
  root : ∃ w Bs, ([],w,Bs) ∈ T
  kid : ∀ a i w Bs c, (a ++ [i],w,Bs) ∈ T → descendCaller x d a = some c → ∃ j e, stepOf x c w = some j ∧ (callerTrace x c)[j]? = some e ∧
    descendCaller x d (a ++ [i]) = some (detachedCaller x c e)
  lead : ∀ a w Bs c, (a,w,Bs) ∈ T → descendCaller x d a = some c → Keeps x d a → Lead x d N σ Q c
  high : ∀ a i w Bs c j, (∃ w Bs, (a,w,Bs) ∈ T) → (a ++ [i],w,Bs) ∈ T → descendCaller x d a = some c → Keeps x d a → stepOf x c w = some j →
    ∀ l < N, ∀ t u, c.target x = some t → d.targetAt x (σ l) = some t → d.disk.boundary[Q l]? = some u →
      c.disk.boundary.idxOf u ≠ c.disk.boundary.idxOf t → ∀ n ≤ j + 1, heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u) <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u))

theorem Keeps.child {a : S12.Address} (h : Keeps x d a) {i : ℕ} {c} (hc : descendCaller x d (a ++ [i]) = some c) (hf : c.fresh = false) :
    Keeps x d (a ++ [i]) := by
  intro j hj c' hc'
  rcases Nat.lt_or_ge j (a ++ [i]).length with h1 | h1
  · rw [List.length_append, List.length_singleton] at h1
    rw [List.take_append_of_le_length (by omega)] at hc'
    exact h j (by omega) c' hc'
  · rw [List.take_of_length_le h1, hc] at hc'
    cases hc'; exact hf

/-- **The induction.** -/
theorem walk (F : P2139.Fair S) (hM : Marked S tw) {T : Table} (A : Aim x d N σ Q) (K : Copy S tw d d' N Q) (R : Table' x T d N σ Q) (n : ℕ) :
    ∀ a w Bs c c', (a,w,Bs) ∈ T → descendCaller x d a = some c → Keeps x d a → Pair S tw d d' c c' →
      ∀ {s s'}, S.rel s s' → ∀ B, At x T n c a s B ↔ At y T n c' a s' B := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  | succ n ih =>
    intro a w Bs c c' hr hc hk P s s' hs B
    obtain ⟨t, u, h1, h2, h3, l, hl, h4, h5⟩ := P.target A K (R.lead a w Bs c hr hc hk)
    have G : Along S tw T a c c' := along_of S h1 h2 P.disks P.blue fun i w' Bs' hr' => by
      obtain ⟨j, e, h6, -, -⟩ := R.kid a i w' Bs' c hr' hc
      rw [h3]
      exact ⟨j, h6, R.high a i w' Bs' c j ⟨w, Bs, hr⟩ hr' hc hk h6 l hl t u h1.target h4 h5⟩
    refine G.at F n (fun i w' Bs' j e e' hr' hj he he' {r r'} hrr B => ?_) hs B
    obtain ⟨j', e₀, h5, h6, h7⟩ := R.kid a i w' Bs' c hr' hc
    cases hj.symm.trans h5
    cases he.symm.trans h6
    obtain ⟨e₁, e₂, z, z', h8, h9, -, -, hsame⟩ := G.same j ⟨i, w', Bs', hr', hj⟩
    cases he.symm.trans h8
    cases he'.symm.trans h9
    have m1 := List.mem_of_getElem? he
    have m2 := List.mem_of_getElem? he'
    cases hf : (detachedCaller x c e).fresh with
    | true => exact P2139.at_iff F hM T n (P.fresh hM A K m1 m2 hsame hf) (P2139.good_detached P.good he) (P2139.good_detached P.good' he') _ hrr B
    | false =>
      have hk' := hk.child h7 hf
      exact ih _ w' Bs' _ _ hr' h7 hk' (P.child A K m1 m2 hsame hf (R.lead _ w' Bs' _ hr' h7 hk')) hrr B

theorem gives (F : P2139.Fair S) (hM : Marked S tw) {T : Table} (A : Aim x d N σ Q) (K : Copy S tw d d' N Q) (R : Table' x T d N σ Q)
    {s s'} (hs : S.rel s s') (B : RationalBall) : Gives x T d s B ↔ Gives y T d' s' B := by
  obtain ⟨w, Bs, hr⟩ := R.root
  refine exists_congr fun n => walk F hM A K R n [] w Bs d d' hr rfl (fun i hi c hc => ?_) (.root A K) hs B
  simp only [List.take_nil, descendCaller, Option.some.injEq] at hc
  rw [← hc]; exact A.old

end CriticalFK.P2140
#print axioms CriticalFK.P2140.gives
