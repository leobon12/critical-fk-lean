import CriticalFK.P887Twins
import CriticalFK.P598Reduce

/-! P1546: the reference recipe of a block is a function of finitely many bounded data: generators of the lattice, one
representative for every local column and for the constant, the chunks which begin at the marked link, and the places
of the retained rows. So the recipes with bounded data are finitely many. -/
noncomputable section
open Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1546
open CriticalFK.F07 I01

abbrev Recipe (s k n t : ℕ) :=
  S13.ReferenceRecipe (ReferenceRaw s k) (Fin n → ℤ) (Fin t → S13.TaggedDisk)

/-- Which retained coordinate a row is. -/
abbrev Mark (s k : ℕ) := Option (Fin k ⊕ (Fin s ⊕ Fin s))

/-- Generators, columns, constant, heads, marks of the rows, rows of the terminals. -/
abbrev Data (s k n t : ℕ) :=
  (Set (IntVec n) × (Fin k → IntVec n) × IntVec n) × ((Fin k → Prop) × (Fin n → Mark s k) × (Fin t → Option (Fin n)))

def markValue {s k : ℕ} (a : ReferenceRaw s k) : Mark s k → Option ℤ
  | none => none
  | some (.inl i) => some (a.2.1 i : ℤ)
  | some (.inr (.inl i)) => some (rawEndpoint a i).1
  | some (.inr (.inr i)) => some (rawEndpoint a i).2

def build {s k n t : ℕ} (D : Data s k n t) : Recipe s k n t :=
  { S13.finiteReferenceRecipe s k n t stepDecorationMass
      (fun a => {o : Fin n → ℤ | o - ((∑ i, rawDiscrepancy a i • D.1.2.1 i) + D.1.2.2) ∈ Submodule.span ℤ D.1.1 ∧
        ∀ i z, markValue a (D.2.2.1 i) = some z → o i = z})
      (fun o j => (D.2.2.2 j).bind fun i => if 0 ≤ o i then some (o i).toNat else none)
      (referenceCemetery s k) 0 1 with
    firstMass := fun P a => S13.rawReferenceMass stepDecorationMass P a *
      ∏ i, if D.2.1 i then (((a.2.2 i).headD 0 : ℝ≥0∞) + 1) / 2 else 1 }

/-- The size of a recipe together with the recipe. -/
abbrev Sized := Σ s k n t : ℕ, Recipe s k n t

def bounded (R s k n t : ℕ) : Set (Data s k n t) :=
  {D | D.1.1 ⊆ intBox n R ∧ (∀ i, D.1.2.1 i ∈ intBox n R) ∧ D.1.2.2 ∈ intBox n R}

theorem bounded_finite (R s k n t : ℕ) : (bounded R s k n t).Finite := by
  have hbox := intBox_finite n R
  have hcols : {C : Fin k → IntVec n | ∀ a, C a ∈ intBox n R}.Finite := Set.Finite.pi' fun _ => hbox
  refine ((hbox.powerset.prod (hcols.prod hbox)).prod (Set.finite_univ)).subset ?_
  rintro D ⟨h1, h2, h3⟩
  exact ⟨⟨h1, h2, h3⟩, mem_univ _⟩

/-- Recipes with sizes at most N and data at most R. -/
def sizedSet (N R : ℕ) : Set Sized :=
  {v | ∃ s ≤ N, ∃ k ≤ N, ∃ n ≤ N, ∃ t ≤ N, ∃ D ∈ bounded R s k n t, v = ⟨s,k,n,t,build D⟩}

theorem sizedSet_finite (N R : ℕ) : (sizedSet N R).Finite := by
  have : sizedSet N R = ⋃ s ∈ Iic N, ⋃ k ∈ Iic N, ⋃ n ∈ Iic N, ⋃ t ∈ Iic N,
      (fun D => (⟨s,k,n,t,build D⟩ : Sized)) '' bounded R s k n t := by
    ext v
    simp only [sizedSet, mem_ofPred_eq, mem_iUnion, mem_Iic, mem_image, exists_prop, eq_comm]
  rw [this]
  exact (finite_Iic N).biUnion fun s _ => (finite_Iic N).biUnion fun k _ => (finite_Iic N).biUnion fun n _ =>
    (finite_Iic N).biUnion fun t _ => (bounded_finite R s k n t).image _

/-- Equal sized recipes: equal sizes and, along them, equal recipes. -/
theorem sized_eq {s k n t s' k' n' t' : ℕ} {r : Recipe s k n t} {r' : Recipe s' k' n' t'}
    (h : (⟨s,k,n,t,r⟩ : Sized) = ⟨s',k',n',t',r'⟩) : s = s' ∧ k = k' ∧ t = t' ∧ HEq r r' := by
  cases h
  exact ⟨rfl, rfl, rfl, HEq.rfl⟩

section code
variable (c : FiniteChartCode) (b : Fin c.blocks)

def sized : Sized :=
  ⟨(compiledLayout c b).sweeps.length, (compiledLayout c b).chunks.length, c.dim b, (compiledLayout c b).terminals.length,
    chartReferenceRecipe c b⟩

/-- The mark of a row. -/
def rowMark (q : S12.LocalRowKind) : Mark (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
  match q with
  | .outerSize j => ((List.finRange (compiledLayout c b).chunks.length).find?
      (fun i => (compiledLayout c b).chunks[i].val = j)).map .inl
  | .sweepLeft j => ((List.finRange (compiledLayout c b).sweeps.length).find?
      (fun i => (compiledLayout c b).sweeps[i] = j)).map (.inr ∘ .inl)
  | .sweepRight j => ((List.finRange (compiledLayout c b).sweeps.length).find?
      (fun i => (compiledLayout c b).sweeps[i] = j)).map (.inr ∘ .inr)
  | _ => none

theorem rowMark_value (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    (q : S12.LocalRowKind) : localRetainedRow (compiledLayout c b) a q = markValue a (rowMark c b q) := by
  cases q <;> simp only [localRetainedRow, rowMark, markValue]
  all_goals
    generalize List.find? _ _ = w
    cases w <;> rfl

def terminalRow (t : ℕ) : Option (Fin (c.dim b)) :=
  if h : ∃! i, (compiledProgram c).compile.rowKind b i = .terminalSize t then some h.exists.choose else none

/-- The data of a block, for given generators and representatives. -/
def dataOf (S : Set (IntVec (c.dim b))) (C : Fin (compiledLayout c b).chunks.length → IntVec (c.dim b)) (v : IntVec (c.dim b)) :
    Data (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length (c.dim b) (compiledLayout c b).terminals.length :=
  ((S,C,v),(fun i => (compiledLayout c b).chunks[i] ∈ (compiledLayout c b).heads),
    (fun i => rowMark c b ((compiledProgram c).compile.rowKind b i)),fun j => terminalRow c b (compiledLayout c b).terminals[j])

theorem discrepancy_sum (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :
    (compiledProgram c).compile.C (localDiscrepancy (compiledLayout c b) a) b =
      ∑ i, rawDiscrepancy a i • (compiledProgram c).compile.column (compiledLayout c b).chunks[i] b := by
  have h : localDiscrepancy (compiledLayout c b) a =
      ∑ i, rawDiscrepancy a i • Pi.single (compiledLayout c b).chunks[i] (1 : ℤ) := by
    funext j
    simp only [localDiscrepancy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hj : (compiledLayout c b).chunks[i] = j
    · subst hj; simp
    · rw [ite_eq_right hj, Pi.single_eq_of_ne (fun h => hj h.symm), mul_zero]
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-- **The recipe of a block is built from its data.** -/
theorem recipe_build {S : Set (IntVec (c.dim b))} {C : Fin (compiledLayout c b).chunks.length → IntVec (c.dim b)}
    {v : IntVec (c.dim b)} (hS : Submodule.span ℤ S = (compiledProgram c).compile.lattice b)
    (hC : ∀ i, (compiledProgram c).compile.column (compiledLayout c b).chunks[i] b - C i ∈ (compiledProgram c).compile.lattice b)
    (hv : (compiledProgram c).compile.c b - v ∈ (compiledProgram c).compile.lattice b) :
    chartReferenceRecipe c b = build (dataOf c b S C v) := by
  have hf : localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) =
      fun a => {o : Fin (c.dim b) → ℤ | o - ((∑ i, rawDiscrepancy a i • C i) + v) ∈ Submodule.span ℤ S ∧
        ∀ i z, markValue a (rowMark c b ((compiledProgram c).compile.rowKind b i)) = some z → o i = z} := by
    funext a
    ext o
    simp only [localReferenceFiber, mem_ofPred_eq, rowMark_value, hS, discrepancy_sum]
    refine and_congr_left fun _ => ?_
    have h1 : (∑ i, rawDiscrepancy a i • (compiledProgram c).compile.column (compiledLayout c b).chunks[i] b +
        (compiledProgram c).compile.c b) - ((∑ i, rawDiscrepancy a i • C i) + v) ∈ (compiledProgram c).compile.lattice b := by
      have : (∑ i, rawDiscrepancy a i • (compiledProgram c).compile.column (compiledLayout c b).chunks[i] b +
          (compiledProgram c).compile.c b) - ((∑ i, rawDiscrepancy a i • C i) + v) =
          ∑ i, rawDiscrepancy a i • ((compiledProgram c).compile.column (compiledLayout c b).chunks[i] b - C i) +
            ((compiledProgram c).compile.c b - v) := by
        simp only [smul_sub, Finset.sum_sub_distrib]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hC i)) hv
    constructor
    · intro h
      have := Submodule.add_mem _ h h1
      rwa [sub_add_sub_cancel] at this
    · intro h
      have := Submodule.sub_mem _ h h1
      rwa [sub_sub_sub_cancel_right] at this
  have ht : (fun (o : IntVec (c.dim b)) (j : Fin (compiledLayout c b).terminals.length) =>
      terminalDegree (compiledProgram c).compile b o (compiledLayout c b).terminals[j]) =
      fun o j => (terminalRow c b (compiledLayout c b).terminals[j]).bind
        fun i => if 0 ≤ o i then some (o i).toNat else none := by
    funext o j
    unfold terminalDegree terminalRow
    split <;> rfl
  have hb : ∀ a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length,
      headBias (compiledLayout c b) a = ∏ i, if (dataOf c b S C v).2.1 i then (((a.2.2 i).headD 0 : ℝ≥0∞) + 1) / 2 else 1 :=
    fun a => Finset.prod_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  unfold chartReferenceRecipe localReferenceRecipe build
  rw [hf, ht]
  simp only [hb]
  rfl

theorem chunks_le : (compiledLayout c b).chunks.length ≤ c.dim b := by
  have hn : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  have hsub : ((compiledLayout c b).chunks.map fun j => SlotRowQuery.outer j.val) ⊆ c.rows[b] := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have := of_decide_eq_true (List.mem_filter.1 hj).2
    exact (Finset.mem_filter.1 this).2
  have h2 : ((compiledLayout c b).chunks.map fun j => SlotRowQuery.outer j.val).Nodup :=
    hn.map fun i j h => by injection h with h; exact Fin.ext h
  have := (h2.subperm hsub).length_le
  rwa [List.length_map] at this

theorem sweeps_le : (compiledLayout c b).sweeps.length ≤ c.dim b :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

theorem terminals_le : (compiledLayout c b).terminals.length ≤ c.dim b :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

/-- A block with bounded generators and representatives has one of finitely many recipes. -/
theorem sized_mem {N R : ℕ} (hN : c.dim b ≤ N) {S : Set (IntVec (c.dim b))} (hSR : S ⊆ intBox (c.dim b) R)
    (hS : Submodule.span ℤ S = (compiledProgram c).compile.lattice b)
    (hC : ∀ a ∈ c.localChunks b, ∃ v ∈ intBox (c.dim b) R, (compiledProgram c).compile.column a b - v ∈ (compiledProgram c).compile.lattice b)
    (hv : ∃ v ∈ intBox (c.dim b) R, (compiledProgram c).compile.c b - v ∈ (compiledProgram c).compile.lattice b) :
    sized c b ∈ sizedSet N R := by
  have hC' : ∀ i : Fin (compiledLayout c b).chunks.length, ∃ v ∈ intBox (c.dim b) R,
      (compiledProgram c).compile.column (compiledLayout c b).chunks[i] b - v ∈ (compiledProgram c).compile.lattice b :=
    fun i => hC _ (of_decide_eq_true (List.mem_filter.1 (List.getElem_mem i.isLt)).2)
  choose C h1 h2 using hC'
  obtain ⟨v, h3, h4⟩ := hv
  refine ⟨_, (sweeps_le c b).trans hN, _, (chunks_le c b).trans hN, _, hN, _, (terminals_le c b).trans hN,
    dataOf c b S C v, ⟨hSR, h1, h3⟩, ?_⟩
  rw [← recipe_build c b hS h2 h4]
  rfl

end code

/-- The number of the local type depends on the type only. -/
theorem localNumber_congr {q q' : LocalChartType} (h : SameLocal q q') : localNumber q = localNumber q' := by
  unfold localNumber
  congr 1
  ext n
  exact exists_congr fun r => and_congr_right fun _ => ⟨P887.same_trans (P887.same_symm h), P887.same_trans h⟩

theorem same_of_sized {q q' : LocalChartType} (h : P598.kindCode q = P598.kindCode q') (h' : sized q.1 q.2 = sized q'.1 q'.2)
    (hw : blockWiring q = blockWiring q') : SameLocal q q' := by
  have h1 := Encodable.encode_injective h
  obtain ⟨h2, h3, h4, h5⟩ := sized_eq h'
  exact ⟨hw, congrArg Prod.fst h1, congrArg Prod.snd h1, h2, h3, h4, h5⟩

end CriticalFK.P1546
#print axioms CriticalFK.P1546.recipe_build
#print axioms CriticalFK.P1546.sized_mem
