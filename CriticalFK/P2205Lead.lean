import CriticalFK.P2205Kinds

/-! P2205: branches into a passage or a terminal. Long branches correspond, so a short one has a short partner; both ends are where the other list of the consumer reaches its number 0. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c c' : FiniteChartCode} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
  {p q p' q' : BoundaryPort} {rev : Bool} {t : ℝ} {R : ℕ → Prop} {K K' : Prop} {V V' : ℕ → ℝ}

/-- **If x has a short branch, y has one.** -/
theorem short_exists (ht : 0 < t) (hfin : {k | R k}.Finite) (hx : Side x c s p q rev R K V) (hy : Side y c' s' p' q' rev R K' V')
    (hc : K' → ∀ v α ω, Overlap x c s p q rev v α ω ↔ Overlap y c' s' p' q' rev (v / t) (α / t) (ω / t)) {k : ℕ} {ω : ℝ} (hk : R k) (hl : LastAt x c s p q rev k ω) (hn : ¬ LongAt x c s p q rev k ω) :
    ∃ k' ω', R k' ∧ LastAt y c' s' p' q' rev k' ω' ∧ ¬ LongAt y c' s' p' q' rev k' ω' := by
  by_contra hcon
  have all : ∀ k', R k' → ∃ ω', LongAt y c' s' p' q' rev k' ω' := by
    intro k' hk'
    obtain ⟨ω', h⟩ := hy.ends k' hk'
    by_contra h2
    exact hcon ⟨k', ω', hk', h, fun h3 => h2 ⟨ω', h3⟩⟩
  have hc' : K' → ∀ v α ω, Overlap y c' s' p' q' rev v α ω ↔ Overlap x c s p q rev (v / t⁻¹) (α / t⁻¹) (ω / t⁻¹) := by
    intro h v α ω
    rw [hc h]
    simp only [div_inv_eq_mul, mul_div_cancel_right₀ _ ht.ne']
  have partner : ∀ k', R k' → ∃ k₁, R k₁ ∧ V k₁ = V' k' / t⁻¹ ∧ ∃ ω₁, LongAt x c s p q rev k₁ ω₁ := by
    intro k' hk'
    obtain ⟨ω', h⟩ := all k' hk'
    obtain ⟨k₁, h1, h2, h3⟩ := long_partner (inv_pos.2 ht) hy hx hc' hk' h
    exact ⟨k₁, h1, h3, _, h2⟩
  choose! f f1 f2 f3 using partner
  have := hfin.to_subtype
  let g : {k | R k} → {k | R k} := fun k => ⟨f k, f1 k k.2⟩
  have hg : Function.Surjective g := Finite.surjective_of_injective fun a b h => by
    have e : f a = f b := congrArg Subtype.val h
    have e2 : V' a = V' b := by
      have := (f2 a a.2).symm.trans ((congrArg V e).trans (f2 b b.2))
      exact (div_left_inj' (inv_ne_zero ht.ne')).1 this
    obtain ⟨ω₁, h1⟩ := all a a.2
    obtain ⟨ω₂, h2⟩ := all b b.2
    exact Subtype.ext (hy.sharp a b ω₁ ω₂ (V' a) a.2 b.2 h1 h2 (hy.vals a a.2) (e2 ▸ hy.vals b b.2))
  obtain ⟨⟨m, hm⟩, h⟩ := hg ⟨k, hk⟩
  have h : f m = k := congrArg Subtype.val h
  obtain ⟨ω₁, h1⟩ := f3 m hm
  rw [h] at h1
  exact hn (tendsto_nhds_unique h1.1 hl ▸ h1)
end

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

/-- What the assembly uses of one surface and one chart. -/
structure Known {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) : Prop where
  basics : Basics x L c b s
  kinds : RowKinds x L c b s
  labels : PlacesGiveLabels x L c b s
  shape : BranchShape x L c b s
  lead : LeadRule x L c b s
  jump : JumpRule x L c b s
  spot : PairedSpot x L c b s
  simple : SimpleRims x L c b s

/-- u, v < 2 for a row. -/
theorem Known.small {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (h : Known x L c b s) {i u l v rev k} (hr : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) : u < 2 ∧ v < 2 := by
  obtain ⟨i2, -, u2, hu, l2, -, v2, hv, _, _, h2, -⟩ := h.basics.2.2 _ hr (.inl ⟨_, _, _, _, rfl⟩)
  simp only [reduceCtorEq, or_false, SlotRowQuery.transport.injEq, Prod.mk.injEq, true_and] at h2
  obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, -, -⟩ := h2
  exact ⟨hu, hv⟩

/-- Pieces with one number in the block have one position there. -/
theorem idx_eq {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (_ : Known x L c b s) {G G' : List ℕ} (hG : G.Nodup) (hG' : G'.Nodup) {n i i' : ℕ} (h : G[n]? = some i) (h' : G'[n]? = some i') : G.idxOf i = G'.idxOf i' := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h'
  rw [hG.idxOf_getElem, hG'.idxOf_getElem]

theorem lead_branch (ht : 0 < t) (ha : a ≠ 0) (hs : SameLocal e e') (X : Known x L e.1 e.2 q.1) (Y : Known y N e'.1 e'.2 q.2)
    {i i' l l' u v : ℕ} {rev : Bool} {k : ℕ} (iff : ∀ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2])
    (P : Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (i,true,u)) (face y e'.1 q.2 (i',true,u))) (Q : ∀ v < 2, Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (l,false,v)) (face y e'.1 q.2 (l',false,v)))
    (kl : HasKind e.1 IsSweep l ∨ HasKind e.1 IsTerminal l) (kl' : HasKind e'.1 IsSweep l' ∨ HasKind e'.1 IsTerminal l') {ω δ : ℝ}
    (hk : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) (hl : LastAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω)
    (hv : ValAt x (val x e.1 q.1 (i,true,u) (l,false,v) rev k) δ) (hn : ¬ LongAt x e.1 q.1 (i,true,u) (l,false,v) rev k ω) :
    ∃ k', SlotRowQuery.transport (i',true,u) (l',false,v) rev k' ∈ e'.1.rows[e'.2] ∧ LastAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) ∧
      ValAt y (val y e'.1 q.2 (i',true,u) (l',false,v) rev k') (δ / t) ∧ ¬ LongAt y e'.1 q.2 (i',true,u) (l',false,v) rev k' (ω / t) := by
  obtain ⟨hu, hv2⟩ := X.small hk
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Prop, ∀ k, R k ↔ SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] := ⟨_, fun _ => Iff.rfl⟩
  have hR' : ∀ k, R k ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2] := fun k => (hR k).trans (iff k)
  have hk1 := (hR k).2 hk
  have Sx := side_of X.basics X.labels X.shape hR ⟨k, hk1⟩ (V := fun k => rowValue e.1 (L.cut e.1 q.1).1 (.transport (i,true,u) (l,false,v) rev k)) fun _ => rfl
  have Sy := side_of Y.basics Y.labels Y.shape hR' ⟨k, hk1⟩ (V := fun k => rowValue e'.1 (N.cut e'.1 q.2).1 (.transport (i',true,u) (l',false,v) rev k)) fun _ => rfl
  have hfin : {k | R k}.Finite := by
    have : {k | R k} = (fun k => SlotRowQuery.transport (i,true,u) (l,false,v) rev k) ⁻¹' {r | r ∈ e.1.rows[e.2]} := ext hR
    rw [this]
    exact (List.finite_toSet (e.1.rows[e.2])).preimage fun a _ b _ h => by simpa using h
  obtain ⟨k', ω', r1, r2, r3⟩ := short_exists ht hfin Sx Sy (fun _ δ α ω => overlap_convert (z := z) ht ha P (Q v hv2)) hk1 hl hn
  have m' := (hR' k').1 r1
  have w' := Sy.vals k' r1
  obtain ⟨d1, d2⟩ := X.lead i u l v rev k ω δ hk kl hl hv hn
  obtain ⟨d1', d2'⟩ := Y.lead i' u l' v rev k' ω' _ m' kl' r2 w' r3
  have conv : ∀ w, Reach x e.1 q.1 (i,true,u) (l,false,1 - v) w ↔ Reach y e'.1 q.2 (i',true,u) (l',false,1 - v) (w / t) := fun w => reach_convert ht ha P (Q (1 - v) (by omega))
  have e1 : ω' = ω / t := by
    rcases d2 with d2 | ⟨d2, d3⟩ <;> rcases d2' with d2' | ⟨d2', d3'⟩
    · have h1 := d2.reach X.basics.1
      have h2 := d2'.reach Y.basics.1
      have h3 : Reach x e.1 q.1 (i,true,u) (l,false,1 - v) (t * ω') := (conv _).2 (by rwa [mul_div_cancel_left₀ _ ht.ne'])
      have h4 := reach_unique (X.simple i u (X.kinds i u l v rev k hk).1 hu) h1 h3
      rw [h4, mul_div_cancel_left₀ _ ht.ne']
    · exact absurd ((conv _).1 (d2.reach X.basics.1)) (d3' _)
    · exact absurd ((conv (t * ω')).2 (by rw [mul_div_cancel_left₀ _ ht.ne']; exact d2'.reach Y.basics.1)) (d3 _)
    · rw [d2, d2', zero_div]
  subst e1
  refine ⟨k', m', r2, ?_, r3⟩
  have e2 : δ / t = -((sgn rev : ℝ) * (ω / t)) := by rw [d1]; ring
  rw [e2, ← d1']; exact w'
end

end CriticalFK.P2205
