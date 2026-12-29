import CriticalFK.P2070Kin

/-! P2070: calculus of `TwinOn`, and the matrices of two programs with the same expressions. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866 F07 S12

/-! ### Calculus -/
section calculus
variable {c c' : FiniteChartCode} {f f' g g' : Obs}

theorem TwinOn.congr (h : TwinOn c c' f f') (h1 : ∀ x P m, c.Realized x P m → g x P m = f x P m) (h2 : ∀ x P m, c'.Realized x P m → g' x P m = f' x P m) : TwinOn c c' g g' := by
  obtain ⟨e, e', h0, k1, k2⟩ := h
  exact ⟨e, e', h0, fun x P m hx => (h1 x P m hx).trans (k1 x P m hx), fun x P m hx => (h2 x P m hx).trans (k2 x P m hx)⟩

theorem TwinOn.const (n : ℤ) : TwinOn c c' (fun _ _ _ => n) fun _ _ _ => n := ⟨.unit n, .unit n, .unit n, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem TwinOn.add (h : TwinOn c c' f f') (h' : TwinOn c c' g g') : TwinOn c c' (fun x P m => f x P m + g x P m) fun x P m => f' x P m + g' x P m := by
  obtain ⟨e, e', h0, k1, k2⟩ := h
  obtain ⟨u, u', h0', l1, l2⟩ := h'
  exact ⟨.add e u, .add e' u', .add h0 h0', fun x P m hx => congrArg₂ (· + ·) (k1 x P m hx) (l1 x P m hx), fun x P m hx => congrArg₂ (· + ·) (k2 x P m hx) (l2 x P m hx)⟩

theorem TwinOn.neg (h : TwinOn c c' f f') : TwinOn c c' (fun x P m => -f x P m) fun x P m => -f' x P m := by
  obtain ⟨e, e', h0, k1, k2⟩ := h
  exact ⟨.neg e, .neg e', .neg h0, fun x P m hx => congrArg (- ·) (k1 x P m hx), fun x P m hx => congrArg (- ·) (k2 x P m hx)⟩

theorem TwinOn.sub (h : TwinOn c c' f f') (h' : TwinOn c c' g g') : TwinOn c c' (fun x P m => f x P m - g x P m) fun x P m => f' x P m - g' x P m :=
  (h.add h'.neg).congr (fun _ _ _ _ => sub_eq_add_neg _ _) fun _ _ _ _ => sub_eq_add_neg _ _

theorem TwinOn.sgn (h : TwinOn c c' f f') (k : ℕ) : TwinOn c c' (fun x P m => sgn k * f x P m) fun x P m => sgn k * f' x P m := by
  unfold P866.sgn
  split_ifs
  · exact h.congr (fun _ _ _ _ => one_mul _) fun _ _ _ _ => one_mul _
  · exact h.neg.congr (fun _ _ _ _ => by ring) fun _ _ _ _ => by ring

theorem TwinOn.sum {ι : Type} (s : Finset ι) (f f' : ι → Obs) (h : ∀ i ∈ s, TwinOn c c' (f i) (f' i)) : TwinOn c c' (fun x P m => ∑ i ∈ s, f i x P m) fun x P m => ∑ i ∈ s, f' i x P m := by
  induction s using Finset.induction_on with
  | empty => exact (TwinOn.const 0).congr (fun _ _ _ _ => by simp) fun _ _ _ _ => by simp
  | insert a s ha ih =>
    exact ((h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      (fun _ _ _ _ => Finset.sum_insert ha) fun _ _ _ _ => Finset.sum_insert ha

/-- The coordinates themselves. -/
theorem TwinOn.first {i i'} (h : Col c c' i i') : TwinOn c c' (fun x P m => (chartCoordinates c.key x P m).Y i) fun x P m => (chartCoordinates c'.key x P m).Y i' :=
  ⟨.first i, .first i', .first h, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem TwinOn.discrepancy {i : Fin c.key.schema.chunks} {i' : Fin c'.key.schema.chunks} (h : i.val = i'.val) :
    TwinOn c c' (fun x P m => (chartCoordinates c.key x P m).e i) fun x P m => (chartCoordinates c'.key x P m).e i' :=
  ⟨.discrepancy i, .discrepancy i', .discrepancy h, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Two keys which correspond. -/
theorem TwinOn.key {k k' : CoordinateKey} (h1 : k ∈ c.key.schema.first) (h2 : k' ∈ c'.key.schema.first) (h : MateKey c c' k k')
    (hf : ∀ x P m, c.Realized x P m → ∀ i, c.key.schema.first[i] = k → f x P m = (chartCoordinates c.key x P m).Y i)
    (hf' : ∀ x P m, c'.Realized x P m → ∀ i, c'.key.schema.first[i] = k' → f' x P m = (chartCoordinates c'.key x P m).Y i) : TwinOn c c' f f' := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h1
  obtain ⟨i', hi', e'⟩ := List.mem_iff_getElem.1 h2
  exact (TwinOn.first (i := ⟨i, hi⟩) (i' := ⟨i', hi'⟩) (by unfold Col; rw [show c.key.schema.first[(⟨i, hi⟩ : Fin _)] = k from e, show c'.key.schema.first[(⟨i', hi'⟩ : Fin _)] = k' from e']; exact h)).congr
    (fun x P m hx => hf x P m hx _ e) fun x P m hx => hf' x P m hx _ e'
end calculus

/-! ### Matrices -/
section matrix
variable {d d' r r' : ℕ} {K : Fin d → Fin d' → Prop} {e : SlotExpression d r} {e' : SlotExpression d' r'}

theorem SameExpr.symm (h : SameExpr K e e') : SameExpr (fun i' i => K i i') e' e := by
  induction h with
  | first h => exact .first h
  | discrepancy h => exact .discrepancy h.symm
  | unit z => exact .unit z
  | add _ _ h1 h2 => exact .add h1 h2
  | neg _ h => exact .neg h

theorem SameExpr.constant (h : SameExpr K e e') : e.compile.constant = e'.compile.constant := by
  induction h with
  | add _ _ h1 h2 => simp only [SlotExpression.compile, h1, h2]
  | neg _ h => simp only [SlotExpression.compile, h]
  | _ => rfl

theorem SameExpr.disc (h : SameExpr K e e') {j : Fin r} {j' : Fin r'} (hj : j.val = j'.val) : e.compile.discrepancy (Pi.single j 1) = e'.compile.discrepancy (Pi.single j' 1) := by
  induction h with
  | @discrepancy i i' h =>
    simp only [SlotExpression.compile, LinearMap.proj_apply, Pi.single_apply]
    have : i = j ↔ i' = j' := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    simp only [this]
  | add _ _ h1 h2 => simp only [SlotExpression.compile, LinearMap.add_apply, h1, h2]
  | neg _ h => simp only [SlotExpression.compile, LinearMap.neg_apply, h]
  | _ => rfl

theorem SameExpr.col (h : SameExpr K e e') (h1 : ∀ i i' j', K i i' → K i j' → i' = j') (h2 : ∀ i j i', K i i' → K j i' → i = j) {j j'} (hj : K j j') :
    e.compile.first (Pi.single j 1) = e'.compile.first (Pi.single j' 1) := by
  induction h with
  | @first i i' h =>
    simp only [SlotExpression.compile, LinearMap.proj_apply, Pi.single_apply]
    have : i = j ↔ i' = j' := ⟨by rintro rfl; exact h1 _ _ _ h hj, by rintro rfl; exact h2 _ _ _ h hj⟩
    simp only [this]
  | add _ _ h1 h2 => simp only [SlotExpression.compile, LinearMap.add_apply, h1, h2]
  | neg _ h => simp only [SlotExpression.compile, LinearMap.neg_apply, h]
  | _ => rfl

/-- A coordinate without partner is not read. -/
theorem SameExpr.off (h : SameExpr K e e') {j} (hj : ∀ j', ¬ K j j') : e.compile.first (Pi.single j 1) = 0 := by
  induction h with
  | @first i i' h =>
    simp only [SlotExpression.compile, LinearMap.proj_apply, Pi.single_apply]
    split_ifs with h3
    · exact (hj i' (h3 ▸ h)).elim
    · rfl
  | add _ _ h1 h2 => simp only [SlotExpression.compile, LinearMap.add_apply, h1, h2, add_zero]
  | neg _ h => simp only [SlotExpression.compile, LinearMap.neg_apply, h, neg_zero]
  | _ => rfl

theorem apply_sum {V : Type*} [AddCommGroup V] [Module ℤ V] (M : IntVec d →ₗ[ℤ] V) (y : IntVec d) : M y = ∑ i, y i • M (Pi.single i 1) := by
  conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : IntVec d) from by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul M (y i) _

/-- Equal columns up to columns which vanish give the same image. -/
theorem range_le {V : Type*} [AddCommGroup V] [Module ℤ V] (M : IntVec d →ₗ[ℤ] V) (M' : IntVec d' →ₗ[ℤ] V)
    (h1 : ∀ i i', K i i' → M (Pi.single i 1) = M' (Pi.single i' 1)) (h2 : ∀ i, (∀ i', ¬ K i i') → M (Pi.single i 1) = 0) : LinearMap.range M ≤ LinearMap.range M' := by
  rintro _ ⟨y, rfl⟩
  rw [apply_sum]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  by_cases h : ∃ i', K i i'
  · obtain ⟨i', h⟩ := h; rw [h1 i i' h]; exact ⟨_, rfl⟩
  · push Not at h; rw [h2 i h]; exact zero_mem _

variable {B : ℕ} {dim : Fin B → ℕ}

/-- **What the matrices of two programs with the same expressions share.** -/
structure SameProgram (p : ProjectionProgram d r B dim) (p' : ProjectionProgram d' r' B dim) : Prop where
  range : LinearMap.range p.compile.M = LinearMap.range p'.compile.M
  disc : ∀ (j : Fin r) (j' : Fin r'), j.val = j'.val → p.compile.C (Pi.single j 1) = p'.compile.C (Pi.single j' 1)
  constant : p.compile.c = p'.compile.c
  kind : p.compile.rowKind = p'.compile.rowKind

theorem sameProgram_of (p : ProjectionProgram d r B dim) (p' : ProjectionProgram d' r' B dim) (h1 : ∀ i i' j', K i i' → K i j' → i' = j') (h2 : ∀ i j i', K i i' → K j i' → i = j)
    (hk : p.kind = p'.kind) (h : ∀ b i, ∃ (e : SlotExpression d r) (e' : SlotExpression d' r'), SameExpr K e e' ∧ (p.row b i).compile = e.compile ∧ (p'.row b i).compile = e'.compile) : SameProgram p p' := by
  have M1 : ∀ y b i, p.compile.M y b i = (p.row b i).compile.first y := fun _ _ _ => rfl
  have M2 : ∀ y b i, p'.compile.M y b i = (p'.row b i).compile.first y := fun _ _ _ => rfl
  have C1 : ∀ y b i, p.compile.C y b i = (p.row b i).compile.discrepancy y := fun _ _ _ => rfl
  have C2 : ∀ y b i, p'.compile.C y b i = (p'.row b i).compile.discrepancy y := fun _ _ _ => rfl
  refine ⟨le_antisymm (range_le (K := K) _ _ (fun i i' hi => ?_) fun i hi => ?_) (range_le (K := fun i' i => K i i') _ _ (fun i' i hi => ?_) fun i' hi => ?_),
    fun j j' hj => ?_, ?_, hk⟩
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    rw [M1, M2, h4, h5]; exact h3.col h1 h2 hi
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    rw [M1, h4]; exact h3.off hi
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    rw [M1, M2, h4, h5]; exact (h3.col h1 h2 hi).symm
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    rw [M2, h5]; exact h3.symm.off hi
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    rw [C1, C2, h4, h5]; exact h3.disc hj
  · funext b k; obtain ⟨e, e', h3, h4, h5⟩ := h b k
    change (p.row b k).compile.constant = (p'.row b k).compile.constant
    rw [h4, h5]; exact h3.constant

variable {p : ProjectionProgram d r B dim} {p' : ProjectionProgram d' r' B dim}

theorem SameProgram.lattice (h : SameProgram p p') (b : Fin B) : p.compile.lattice b = p'.compile.lattice b := by
  unfold LocalProjection.lattice patchMap
  rw [LinearMap.range_comp, LinearMap.range_comp, h.range]

theorem SameProgram.split (h : SameProgram p p') (hs : SplitImage p.compile.M) : SplitImage p'.compile.M := by
  unfold SplitImage at hs ⊢
  rw [← h.range, hs]
  congr 1
  funext b
  exact h.lattice b

/-- **The same reference sampler.** -/
theorem recipe_same (hr : r = r') (h : SameProgram p p') (b : Fin B) {l : ReferenceLayout r} {l' : ReferenceLayout r'} (h1 : l.sweeps = l'.sweeps) (h2 : l.chunks.map (·.val) = l'.chunks.map (·.val))
    (h3 : l.terminals = l'.terminals) (h4 : l.heads.map (·.val) = l'.heads.map (·.val)) : HEq (localReferenceRecipe p b l) (localReferenceRecipe p' b l') := by
  subst hr
  have inj : Function.Injective fun l : List (Fin r) => l.map (·.val) := List.map_injective_iff.2 Fin.val_injective
  obtain ⟨s, ch, t, hd⟩ := l
  obtain ⟨s', ch', t', hd'⟩ := l'
  dsimp only at h1 h2 h3 h4
  obtain rfl := h1
  obtain rfl := h3
  obtain rfl := inj h2
  obtain rfl := inj h4
  have hC : p.compile.C = p'.compile.C := by
    refine LinearMap.ext fun y => ?_
    rw [apply_sum p.compile.C, apply_sum p'.compile.C]
    exact Finset.sum_congr rfl fun i _ => by rw [h.disc i i rfl]
  have hF : localReferenceFiber p.compile b ⟨s, ch, t, hd⟩ = localReferenceFiber p'.compile b ⟨s, ch, t, hd⟩ := by
    funext a
    unfold localReferenceFiber
    rw [hC, h.constant, h.lattice b, h.kind]
  have hD : terminalDegree p.compile b = terminalDegree p'.compile b := by
    have key : ∀ (q : LocalProjection d r B dim) (q' : LocalProjection d' r B dim), q.rowKind = q'.rowKind → terminalDegree q b = terminalDegree q' b := by
      rintro ⟨_, _, _, k, _, _⟩ ⟨_, _, _, k', _, _⟩ h
      obtain rfl : k = k' := h
      rfl
    exact key _ _ h.kind
  apply heq_of_eq
  unfold localReferenceRecipe
  rw [hF, hD]
end matrix

end CriticalFK.P2070
