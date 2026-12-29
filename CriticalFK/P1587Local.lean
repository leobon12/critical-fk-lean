import CriticalFK.I01DefsActualSurface
import CriticalFK.I01DefsProjections
import CriticalFK.K16Disk

/-! P1587: all blocks which consist of one terminal of free size, with a disk of the colour u, have one local type (one for each colour, K45). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01

/-- The block is one terminal whose disk has the colour u, its only row is the size of this terminal, every integer is a size, and the code occurs. -/
def IsDisk (u : Bool) (q : LocalChartType) : Prop :=
  blockKinds q = [some (6,u)] ∧ (∃ i, q.1.rows[q.2] = [.terminal i]) ∧
    (q.1.rows[q.2]).map (localRow q) = [.terminal 0] ∧ blockLattice q.1 q.2 = ⊤ ∧ ∃ x P m, q.1.Realized x P m

/-- The recipe of one terminal, without a chart. -/
def diskRecipe (n s k t : ℕ) (degree : (Fin n → ℤ) → Fin t → Option ℕ)
    (bias : ReferenceRaw s k → ℝ≥0∞) (fiber : ReferenceRaw s k → Set (Fin n → ℤ)) :=
  { S13.finiteReferenceRecipe s k n t stepDecorationMass fiber degree (referenceCemetery s k) 0 1 with
    firstMass := fun P a => S13.rawReferenceMass stepDecorationMass P a * bias a }

theorem recipe_heq {n n' s s' k k' t t' : ℕ} (hn : n = n') (hs : s = s') (hk : k = k') (ht : t = t')
    {d : (Fin n → ℤ) → Fin t → Option ℕ} {d' : (Fin n' → ℤ) → Fin t' → Option ℕ}
    {b : ReferenceRaw s k → ℝ≥0∞} {b' : ReferenceRaw s' k' → ℝ≥0∞}
    {f : ReferenceRaw s k → Set (Fin n → ℤ)} {f' : ReferenceRaw s' k' → Set (Fin n' → ℤ)}
    (hd : ∀ o i, d o i = d' (fun j => o (Fin.cast hn.symm j)) (Fin.cast ht i))
    (hb : ∀ a, b a = 1) (hb' : ∀ a, b' a = 1) (hf : ∀ a, f a = univ) (hf' : ∀ a, f' a = univ) :
    HEq (diskRecipe n s k t d b f) (diskRecipe n' s' k' t' d' b' f') := by
  subst hn hs hk ht
  have e1 : d = d' := by funext o i; exact hd o i
  have e2 : b = b' := by funext a; rw [hb, hb']
  have e3 : f = f' := by funext a; rw [hf, hf']
  rw [e1, e2, e3]

section One
variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])
include h

theorem dim_one : c.dim b = 1 := by
  change (c.rows[b]).length = 1
  rw [h]; rfl

theorem sweeps_nil : (compiledLayout c b).sweeps = [] := by
  simp only [compiledLayout, h]; rfl

theorem chunks_nil : (compiledLayout c b).chunks = [] := by
  simp [compiledLayout, FiniteChartCode.localChunks, h]

theorem terminals_one : (compiledLayout c b).terminals = [i] := by
  simp only [compiledLayout, h]; rfl

theorem kind_one (j : Fin (c.dim b)) : (compiledProgram c).compile.rowKind b j = .terminalSize i := by
  have : c.rows[b][j] ∈ c.rows[b] := List.getElem_mem _
  have h2 : c.rows[b][j] = .terminal i := by
    have h3 := this
    generalize c.rows[b][j] = q at h3 ⊢
    rw [h] at h3
    exact List.mem_singleton.1 h3
  change (c.rows[b][j]).kind = _
  rw [h2]; rfl

theorem fiber_univ (hL : blockLattice c b = ⊤)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :
    localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a = univ := by
  refine eq_univ_of_forall fun o => ⟨?_,fun j z hz => ?_⟩
  · have : (compiledProgram c).compile.lattice b = ⊤ := hL
    rw [this]; exact Submodule.mem_top
  · rw [kind_one h j] at hz
    simp [localRetainedRow] at hz

theorem bias_one (a : ReferenceRaw (compiledLayout c b).sweeps.length
    (compiledLayout c b).chunks.length) : headBias (compiledLayout c b) a = 1 := by
  unfold headBias
  have : IsEmpty (Fin (compiledLayout c b).chunks.length) := by
    rw [chunks_nil h]; exact Fin.isEmpty
  exact Finset.prod_of_isEmpty _

theorem degree_one (o : Fin (c.dim b) → ℤ) (j : Fin (compiledLayout c b).terminals.length) :
    terminalDegree (compiledProgram c).compile b o (compiledLayout c b).terminals[j] =
      if 0 ≤ o ⟨0,by rw [dim_one h]; exact one_pos⟩ then
        some (o ⟨0,by rw [dim_one h]; exact one_pos⟩).toNat else none := by
  have hj : (compiledLayout c b).terminals[j] = i := by
    have : (compiledLayout c b).terminals[j] ∈ (compiledLayout c b).terminals := List.getElem_mem _
    generalize (compiledLayout c b).terminals[j] = q at this ⊢
    rw [terminals_one h] at this
    exact List.mem_singleton.1 this
  rw [hj]
  have hs : ∀ u v : Fin (c.dim b), u = v := fun u v => by
    have h1 := u.2; have h2 := v.2
    have h3 := dim_one h
    exact Fin.ext (by omega)
  have hu : ∃! l, (compiledProgram c).compile.rowKind b l = .terminalSize i :=
    ⟨⟨0,by rw [dim_one h]; exact one_pos⟩,kind_one h _,fun y _ => hs _ _⟩
  unfold terminalDegree
  rw [dite_eq_left hu, hs hu.exists.choose ⟨0,by rw [dim_one h]; exact one_pos⟩]

end One

theorem sameLocal {u : Bool} {q q' : LocalChartType} (h : IsDisk u q) (h' : IsDisk u q') : SameLocal q q' := by
  obtain ⟨c,b⟩ := q
  obtain ⟨c',b'⟩ := q'
  obtain ⟨h1,⟨i,h2⟩,h3,h4,h5⟩ := h
  obtain ⟨h1',⟨i',h2'⟩,h3',h4',h5'⟩ := h'
  dsimp only at h2 h2' h4 h4'
  have e1 : (compiledLayout c b).sweeps.length = (compiledLayout c' b').sweeps.length := by
    rw [sweeps_nil h2, sweeps_nil h2']
  have e2 : (compiledLayout c b).chunks.length = (compiledLayout c' b').chunks.length := by
    rw [chunks_nil h2, chunks_nil h2']; rfl
  have e3 : (compiledLayout c b).terminals.length = (compiledLayout c' b').terminals.length := by
    rw [terminals_one h2, terminals_one h2']; rfl
  refine ⟨K16.wiring_disk h1 h1' h5 h5',h1.trans h1'.symm,h3.trans h3'.symm,e1,e2,e3,?_⟩
  refine recipe_heq ((dim_one h2).trans (dim_one h2').symm) e1 e2 e3 (fun o j => ?_)
    (bias_one h2) (bias_one h2') (fiber_univ h2 h4) (fiber_univ h2' h4')
  rw [degree_one h2, degree_one h2']
  rfl

/-- One number for all disks of one colour. -/
theorem number_eq {u : Bool} {q q' : LocalChartType} (h : IsDisk u q) (h' : IsDisk u q') :
    localNumber q = localNumber q' := by
  unfold localNumber
  congr 1
  ext n
  refine exists_congr fun r => and_congr_right fun _ => ?_
  have h1 := sameLocal h h'
  have h2 := sameLocal h' h
  exact ⟨fun hr => ⟨h2.1.trans hr.1,h2.2.1.trans hr.2.1,h2.2.2.1.trans hr.2.2.1,h2.2.2.2.1.trans hr.2.2.2.1,
      h2.2.2.2.2.1.trans hr.2.2.2.2.1,h2.2.2.2.2.2.1.trans hr.2.2.2.2.2.1,h2.2.2.2.2.2.2.trans hr.2.2.2.2.2.2⟩,
    fun hr => ⟨h1.1.trans hr.1,h1.2.1.trans hr.2.1,h1.2.2.1.trans hr.2.2.1,h1.2.2.2.1.trans hr.2.2.2.1,
      h1.2.2.2.2.1.trans hr.2.2.2.2.1,h1.2.2.2.2.2.1.trans hr.2.2.2.2.2.1,h1.2.2.2.2.2.2.trans hr.2.2.2.2.2.2⟩⟩

/-- The number of the type of a disk of the colour u (0 if there were none). -/
def diskNumber (u : Bool) : ℕ := if h : ∃ q, IsDisk u q then localNumber h.choose else 0

theorem number_disk {u : Bool} {q : LocalChartType} (h : IsDisk u q) : localNumber q = diskNumber u := by
  have h1 : ∃ q, IsDisk u q := ⟨q,h⟩
  rw [diskNumber, dite_eq_left h1]
  exact number_eq h h1.choose_spec

end CriticalFK.P1587
#print axioms CriticalFK.P1587.number_disk
