import CriticalFK.P2205Jump
import CriticalFK.P2205Lead

/-! P2205: `jump_branch` (consumer a bridge or a slice of a ring) and `short_of`: single labels convert between twins, from what is known about each surface alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

theorem jump_branch (ht : 0 < t) (ha : a ≠ 0) (X : Known x L e.1 e.2 q.1) (Y : Known y N e'.1 e'.2 q.2) {m i i' l l' u v : ℕ} {rev : Bool} {k : ℕ}
    (g2 : (e.1.groups.getD e.2.val [])[m]? = some l) (g2' : (e'.1.groups.getD e'.2.val [])[m]? = some l')
    (hW : wholePiece y e'.1 e'.2 q.2 m = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 m)
    (iff : ∀ v rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2])
    (P : Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (i,true,u)) (face y e'.1 q.2 (i',true,u)))
    (kl : HasKind e.1 IsJump l) (kl' : HasKind e'.1 IsJump l') {ω δ : ℝ}
    (hk : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) (hl : LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω)
    (hv : ValAt x (val x e.1 q.1 (i,true,u) (l,false,v) rev k) δ) :
    ∃ k', SlotRowQuery.transport (i',true,u) (l',false,v) rev k' ∈ e'.1.rows[e'.2] ∧ LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) ∧
      ValAt y (val y e'.1 q.2 (i',true,u) (l',false,v) rev k') (δ / t) ∧ ¬ LongAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) := by
  obtain ⟨hu, hv2⟩ := X.small hk
  obtain ⟨A, C, σ, B, hB, j1, j2⟩ := X.jump i u l kl
  obtain ⟨A', C', σ', B', hB', j1', j2'⟩ := Y.jump i' u l' kl'
  have S : Slots (fun v rev k => SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) (fun v rev k ω => LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω) A C σ B :=
    ⟨j1, fun v hv rev h => ⟨fun k hk => ((j2 v hv rev h).1 k hk).imp fun _ h => h.1, (j2 v hv rev h).2⟩⟩
  have S' : Slots (fun v rev k => SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) (fun v rev k ω => LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k ω) A' C' σ' B' := by
    simp only [Slots, iff]
    exact ⟨j1', fun v hv rev h => ⟨fun k hk => ((j2' v hv rev h).1 k hk).imp fun _ h => h.1, (j2' v hv rev h).2⟩⟩
  -- a row of y with the right position is the partner
  have done : ∀ k', SlotRowQuery.transport (i,true,u) (l,false,v) rev k' ∈ e.1.rows[e.2] → LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) →
      ∃ k', SlotRowQuery.transport (i',true,u) (l',false,v) rev k' ∈ e'.1.rows[e'.2] ∧ LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) ∧
      ValAt y (val y e'.1 q.2 (i',true,u) (l',false,v) rev k') (δ / t) ∧ ¬ LongAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) := by
    intro k' h1 h2
    have h1' := (iff v rev k').1 h1
    obtain ⟨ω₁, a1, a2, a3⟩ := (j2' v hv2 rev ⟨k', h1'⟩).1 k' h1'
    obtain rfl := tendsto_nhds_unique a1 h2
    obtain ⟨ω₂, b1, b2, -⟩ := (j2 v hv2 rev ⟨k, hk⟩).1 k hk
    obtain rfl := tendsto_nhds_unique b1 hl
    have e1 : δ / t = -((sgn rev : ℝ) * (ω₂ / t)) := by rw [tendsto_nhds_unique hv b2]; ring
    exact ⟨k', h1', a1, e1 ▸ a2, a3⟩
  have U : ∀ v rev k ω ω', LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω → LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω' → ω = ω' := fun _ _ _ _ _ h h' => tendsto_nhds_unique h h'
  rcases slots_twin hB U S S' hv2 hk hl with ⟨h0, k', h1, h2⟩ | ⟨h0, k', h1, h2⟩
  · exact done k' h1 (by rw [h0, zero_div]; exact h2)
  · refine done k' h1 ?_
    obtain ⟨ki, c1, c2, c3⟩ := X.spot m i u l v rev k ω g2 kl hk hl (h0 ▸ hB)
    obtain ⟨-, d1, -, d3⟩ := Y.spot m i' u l' v rev k' B' g2' kl' ((iff v rev k').1 h1) h2 hB'
    rw [← spot_twin ht P ha (X.simple i u ki hu) hW c1 d1 c2 c3 d3]
    exact h2

theorem short_of (ht : 0 < t) (ha : a ≠ 0) (hs : SameLocal e e') (hc : ∀ g ∈ e.1.groups, g.Nodup) (hc' : ∀ g ∈ e'.1.groups, g.Nodup) (hW : ∀ k, wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k)
    (X : Known x L e.1 e.2 q.1) (Y : Known y N e'.1 e'.2 q.2) (r1 : SweepRims x y L N t z a e e' q) (r2 : RingRims x y L N t z a e e' q) (r3 : TerminalRims x y L N t z a e e' q) :
    ShortBranches x y L N t z a e e' q := by
  intro n m i i' l l' g1 g1' g2 g2' u v rev k ω δ hk hl hv hn
  have nd : ∀ {c : FiniteChartCode} (b : Fin c.blocks), (∀ g ∈ c.groups, g.Nodup) → (c.groups.getD b.val []).Nodup := by
    intro c b h
    rw [List.getD_eq_getElem?_getD]
    cases hg : c.groups[b.val]? with
    | none => exact List.nodup_nil
    | some g => exact h g (List.mem_of_getElem? hg)
  have hi : (groupOf e).idxOf i = (groupOf e').idxOf i' := idx_eq X (nd _ hc) (nd _ hc') g1 g1'
  have hl2 : (groupOf e).idxOf l = (groupOf e').idxOf l' := idx_eq X (nd _ hc) (nd _ hc') g2 g2'
  have iff : ∀ v rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2] := fun v rev k =>
    ⟨transports_twin hs Y.basics hi hl2, transports_twin (local_flip hs) X.basics hi.symm hl2.symm⟩
  obtain ⟨hu, hv2⟩ := X.small hk
  obtain ⟨ki, kl⟩ := X.kinds i u l v rev k hk
  have P : Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (i,true,u)) (face y e'.1 q.2 (i',true,u)) := by
    rcases ki with ki | ki
    · exact r1.1 n i i' g1 g1' ki u hu
    · exact r2 n i i' g1 g1' ki u hu
  rcases kl with kl | kl | kl
  · exact lead_branch ht ha hs X Y (iff v rev) P (fun v hv => r1.2 m l l' g2 g2' kl v hv) (.inl kl) (.inl (kind_twin hs sweep_byKind g2 g2' kl)) hk hl hv hn
  · exact lead_branch ht ha hs X Y (iff v rev) P (fun v hv => r3 m l l' g2 g2' kl v hv) (.inr kl) (.inr (kind_twin hs terminal_byKind g2 g2' kl)) hk hl hv hn
  · exact jump_branch ht ha X Y g2 g2' (hW m) iff P kl (kind_twin hs jump_byKind g2 g2' kl) hk hl hv

end CriticalFK.P2205
