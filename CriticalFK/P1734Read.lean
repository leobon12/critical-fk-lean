import CriticalFK.P1682Gaps
import CriticalFK.P1158Plan
import CriticalFK.P873Leaf

/-! P1734: the readings of `P1682.obs2` as functions of the callers of the sample. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1734
open I01 S03 S48 P659 P1158 P594

/-- Path and source at an address, read from the callers. -/
def rd (P : ℝ) (x : PalmSample) (s : Bool) (a : List ℕ) : S12.SidePath × ℝ :=
  if 0 < diskPerimeter (sideAddress s []) x then
    match finiteCaller x (sideAddress s a) with
    | none => ((P661.nodePart (.inl ())).2.2.2.2.2.2.1, 0)
    | some c => (callerPath x.2.1 c P, if 0 < c.disk.filling.1 then sourceSeed x.2.1.2 c.disk.key else 0)
  else ((P661.nodePart (.inl ())).2.2.2.2.2.2.1, 0)

theorem root_perimeter {x : PalmSample} (ht : x.2.2.2 = false) (s : Bool) :
    diskPerimeter (sideAddress s []) x = (codeDisk (readCode x) s).1 := by
  obtain ⟨e, -, he⟩ := chosen_cut P660.ring_law x ht
  unfold diskPerimeter
  rw [finiteCaller_cut he s []]
  rfl

theorem obs2_eq {N : ℕ} (as : Fin N → Bool × List ℕ) (P : ℝ) {x : PalmSample} (ht : x.2.2.2 = false) :
    P1682.obs2 as P x = fun i => rd P x (as i).1 (as i).2 := by
  funext i
  have K := P1679.keys_good P660.ring_law x.1 x.2.1.1.1 x.2.2
  have h0 : P1682.obs2 as P x i = P1682.obs2 (fun _ : Fin 1 => as i) P x 0 := rfl
  rw [h0]
  generalize as i = q
  obtain ⟨s, a⟩ := q
  unfold rd
  rw [root_perimeter ht]
  change ((P1160.readPart P (P1160.codeVal a (codeDisk (readCode x) s) (P1679.tapes P660.ring_law x s))).2.2.2,
    (P964.codeT a (codeDisk (readCode x) s) (P1679.tapes P660.ring_law x s)).2.1) = _
  by_cases hp : 0 < (codeDisk (readCode x) s).1
  · have e1 := K.1.2.2 ht x.2.1.1 rfl x.2.1.2 s hp a
    have e2 := K.2.2.2 ht x.2.1.1 rfl x.2.1.2 s hp a
    change _ = P964.codeT a (codeDisk (readCode x) s) (P1679.tapes P660.ring_law x s) at e2
    change _ = P1160.capVal a (codeDisk (readCode x) s) (P1679.tapes P660.ring_law x s) at e1
    change P964.finT x (sideAddress s a) = _ at e2
    change (finiteCaller x (sideAddress s a)).map (P1160.valOf x.2.1) = _ at e1
    rw [← e2, ite_eq_left hp]
    unfold P1160.codeVal
    rw [ite_eq_left hp, ← e1]
    unfold P964.finT
    cases finiteCaller x (sideAddress s a) with
    | none => rfl
    | some c =>
      refine Prod.ext (P1160.pathOf_caller x.2.1 c P) ?_
      change (P964.valT x.2.1 c).2.1 = if 0 < c.disk.filling.1 then _ else _
      unfold P964.valT
      split_ifs <;> rfl
  · rw [ite_eq_right hp]
    unfold P1160.codeVal P964.codeT
    rw [ite_eq_right hp, ite_eq_right hp]
    rfl

/-- The length of a caller in the window `Hole`. -/
theorem hole_perimeter {M P : ℝ} (hM : 1 < M) (hP : 2 ≤ P) {b : Bool × List ℕ} {x : PalmSample} (ht : x.2.2.2 = false)
    (h : P1682.Hole M P b x) : M⁻¹ ≤ diskPerimeter (sideAddress b.1 b.2) x / P ∧ diskPerimeter (sideAddress b.1 b.2) x / P ≤ M + 1 := by
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have z0 : P1153.tot (P661.nodePart (.inl ())).2.2.2.2.2.2.1 0 = 0 := by
    change (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 0 + (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 1 = 0
    have e : (GMCTilings.stepPath 1 fun _ => (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 := by
      unfold GMCTilings.stepPath
      rw [dite_eq_left one_pos]
      rfl
    rw [e]; simp
  unfold P1682.Hole at h
  rw [obs2_eq _ P ht] at h
  dsimp only at h
  unfold rd at h
  split_ifs at h with hp
  · cases hc : finiteCaller x (sideAddress b.1 b.2) with
    | none =>
      rw [hc] at h
      dsimp only at h
      rw [z0] at h; exact absurd h.1 (not_le.2 hM0)
    | some c =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨h1, h2⟩ := P873.node_length hc (show 1 < P by linarith) 1 (P661.nodePart (.inl ()))
      have e : finitePrimary x P 1 (sideAddress b.1 b.2) = .inr (callerNode x.2.1 c (Encodable.encode (sideAddress b.1 b.2)) P 1) := by
        simp only [finitePrimary, hc]
      dsimp only at h1 h2
      rw [e] at h1 h2
      change P1153.tot (callerPath x.2.1 c P) 0 ≤ _ at h1
      change _ ≤ P1153.tot (callerPath x.2.1 c P) 0 + 2 / P at h2
      have h3 : 2 / P ≤ 1 := (div_le_one hP0).2 hP
      have h4 : diskPerimeter (sideAddress b.1 b.2) x = c.disk.filling.1 := by simp [diskPerimeter, hc]
      rw [h4]
      exact ⟨h.1.trans h1, by linarith [h.2]⟩
  · rw [z0] at h; exact absurd h.1 (not_le.2 hM0)

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

/-- Callers and routes at the addresses which are not below `l`. -/
structure Lifts (l : S12.Address) (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) : Prop where
  hole : HoleDisk l x' D'
  callers : ∀ a, (l <+: a → a = l) → Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a)
  traces : ∀ a, ¬ l <+: a → ∀ c c', finiteCaller x a = some c → finiteCaller x' a = some c' →
    List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')

theorem rel_perimeter {a : S12.Address} (h : Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a)) :
    diskPerimeter a x' = diskPerimeter a x := by
  unfold diskPerimeter
  cases hc : finiteCaller x a <;> cases hc' : finiteCaller x' a <;> rw [hc, hc'] at h
  · rfl
  · cases h
  · cases h
  · cases h with
    | some hr => simpa using hr.disk.per

/-- **The readings outside of the hole do not change.** -/
theorem rd_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hf : Lifts l x x' D D' ρ) (P : ℝ) (s : Bool) (a : List ℕ)
    (hr : l <+: sideAddress s [] → sideAddress s [] = l) (ha : ¬ l <+: sideAddress s a) : rd P x' s a = rd P x s a := by
  obtain ⟨φ, hφ⟩ := h.names
  unfold rd
  rw [rel_perimeter (hf.callers _ hr)]
  split_ifs with hp
  · have hr := hf.callers (sideAddress s a) fun h => absurd h ha
    cases hc : finiteCaller x (sideAddress s a) with
    | none =>
      cases hc' : finiteCaller x' (sideAddress s a) with
      | none => rfl
      | some c' => rw [hc, hc'] at hr; cases hr
    | some c =>
      cases hc' : finiteCaller x' (sideAddress s a) with
      | none => rw [hc, hc'] at hr; cases hr
      | some c' =>
        rw [hc, hc'] at hr
        have hr : CallerLift D D' ρ c c' := by cases hr; assumption
        refine Prod.ext (hr.path ht hφ (finiteCaller_valid hc) (finiteCaller_valid hc') (hf.traces _ ha c c' hc hc') P) ?_
        change (if 0 < c'.disk.filling.1 then _ else _) = if 0 < c.disk.filling.1 then _ else _
        rw [hr.disk.per]
        split_ifs with h0
        · exact (ht.births 1 (.inl rfl) _ _ (hr.disk.keys h0) 0).symm
        · rfl
  · rfl

end CriticalFK.P1734
