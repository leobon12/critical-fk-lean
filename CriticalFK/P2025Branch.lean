import CriticalFK.P2025Arc

/-! P2025: the branches between two interfaces of twin blocks, matched in their order: `branch_twin`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701

/-- An increasing map of a finite set of numbers to itself is the identity. -/
theorem segment_id {R : ℕ → Prop} (hfin : {k | R k}.Finite) {f : ℕ → ℕ} (hf : ∀ k, R k → R (f k))
    (hmono : ∀ k k', k < k' → R k → R k' → f k < f k') : ∀ k, R k → f k = k := by
  have inj : ∀ k k', R k → R k' → f k = f k' → k = k' := by
    intro k k' h h' e
    rcases lt_trichotomy k k' with l | l | l
    · exact absurd e (hmono k k' l h h').ne
    · exact l
    · exact absurd e (hmono k' k l h' h).ne'
  have := hfin.to_subtype
  let g : {k | R k} → {k | R k} := fun k => ⟨f k, hf k k.2⟩
  have hg : Function.Surjective g := Finite.surjective_of_injective fun a b h => Subtype.ext (inj a b a.2 b.2 (congrArg Subtype.val h))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨⟨m, hm⟩, h⟩ := hg ⟨k, hk⟩
    have h : f m = k := congrArg Subtype.val h
    rcases lt_trichotomy m k with l | l | l
    · have := ih m l hm; omega
    · rwa [l] at h
    · have h1 := hmono k m l hk hm
      rw [h] at h1
      have h2 := ih (f k) h1 (hf k hk)
      exact absurd (inj _ _ (hf k hk) hk h2) h1.ne

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c c' : FiniteChartCode} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
  {p q p' q' : BoundaryPort} {rev : Bool} {t : ℝ} {b : Fin c.blocks} {b' : Fin c'.blocks}

theorem Arc.congr {w w' : ℕ → ℤ} {α ω : ℝ} (h : Arc x c s p q rev w α ω) (e : ∀ᶠ j in atTop, w' j = w j) : Arc x c s p q rev w' α ω :=
  ⟨h.1, h.2.1, fun α' β' a1 a2 a3 => by filter_upwards [h.2.2 α' β' a1 a2 a3, e] with j k1 k2; rw [k2]; exact k1⟩

theorem ValAt.congr {w w' : ℕ → ℤ} {v : ℝ} (h : ValAt x w v) (e : ∀ᶠ j in atTop, w' j = w j) : ValAt x w' v :=
  Tendsto.congr' (e.mono fun j hj => by simp only [hj]) h

/-- What the branches between two interfaces give, on one surface (`BranchShape`, `PlacesGiveLabels`, limits of the integers). -/
structure Side (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks) (p q : BoundaryPort) (rev : Bool) (R : ℕ → Prop) (K : Prop) (V : ℕ → ℝ) : Prop where
  scale : Tendsto x.primary.scale atTop atTop
  labels : ∀ v α ω, Overlap x c s p q rev v α ω → ∃ w, ValAt x w v ∧ Arc x c s p q rev w α ω
  ends : ∀ k, R k → ∃ ω, LastAt x c s p q rev k ω
  order : ∀ k k', k < k' → R k → R k' → ∀ ω ω', LastAt x c s p q rev k ω → LastAt x c s p q rev k' ω' →
    ω < ω' ∨ ω = ω' ∧ LongAt x c s p q rev k ω ∧ ¬ LongAt x c s p q rev k' ω'
  arcs : ∀ w α ω, Arc x c s p q rev w α ω → K ∧ ∃ k, R k ∧ (∀ᶠ j in atTop, val x c s p q rev k j = w j) ∧ ∃ ω', ω ≤ ω' ∧ LastAt x c s p q rev k ω' ∧ Arc x c s p q rev w α ω'
  sharp : ∀ k k' ω ω' v, R k → R k' → LongAt x c s p q rev k ω → LongAt x c s p q rev k' ω' →
    ValAt x (val x c s p q rev k) v → ValAt x (val x c s p q rev k') v → k = k'
  vals : ∀ k, R k → ValAt x (val x c s p q rev k) (V k)

variable {R : ℕ → Prop} {K K' : Prop} {V V' : ℕ → ℝ}

/-- An overlap belongs to a long branch, which has at least this length. -/
theorem Side.long (h : Side x c s p q rev R K V) {v α ω : ℝ} (ho : Overlap x c s p q rev v α ω) : ∃ k, R k ∧ V k = v ∧ ∃ ω', ω ≤ ω' ∧ LongAt x c s p q rev k ω' ∧
    Overlap x c s p q rev v α ω' := by
  obtain ⟨w, hw, hA⟩ := h.labels v α ω ho
  obtain ⟨-, k, hk, hkw, ω', hω, hl, hA'⟩ := h.arcs w α ω hA
  exact ⟨k, hk, tendsto_nhds_unique (h.vals k hk) (hw.congr hkw), ω', hω, ⟨hl, α, hA'.congr hkw⟩, arc_overlap hA' h.scale hw⟩

/-- Long branches correspond. -/
theorem long_partner (ht : 0 < t) (hx : Side x c s p q rev R K V) (hy : Side y c' s' p' q' rev R K' V')
    (hc : K → ∀ v α ω, Overlap x c s p q rev v α ω ↔ Overlap y c' s' p' q' rev (v / t) (α / t) (ω / t)) {k : ℕ} {ω : ℝ} (hk : R k) (hL : LongAt x c s p q rev k ω) :
    ∃ k', R k' ∧ LongAt y c' s' p' q' rev k' (ω / t) ∧ V' k' = V k / t := by
  obtain ⟨hl, α, hA⟩ := id hL
  have hc := hc (hx.arcs _ _ _ hA).1
  have hO := arc_overlap hA hx.scale (hx.vals k hk)
  obtain ⟨k', hk', hv', ω', hω, hL', hO'⟩ := hy.long ((hc _ _ _).1 hO)
  have e : ω' = t * ω' / t := by rw [mul_div_cancel_left₀ _ ht.ne']
  rw [e] at hO'
  obtain ⟨k2, hk2, hv2, ω2, hω2, hL2, -⟩ := hx.long ((hc _ _ _).2 hO')
  have h1 : k2 = k := hx.sharp k2 k ω2 ω (V k) hk2 hk hL2 hL (hv2 ▸ hx.vals k2 hk2) (hx.vals k hk)
  subst h1
  have h2 : ω2 = ω := tendsto_nhds_unique hL2.1 hl
  have h3 : ω' = ω / t := by
    refine le_antisymm ?_ hω
    rw [le_div_iff₀ ht, mul_comm]; exact hω2.trans h2.le
  exact ⟨k', hk', h3 ▸ hL', hv'⟩

/-- **The branch number k has the same shift in both blocks, in the unit t.** -/
theorem branch_twin (ht : 0 < t) (hfin : {k | R k}.Finite) (hx : Side x c s p q rev R K V) (hy : Side y c' s' p' q' rev R K' V')
    (hc : K → ∀ v α ω, Overlap x c s p q rev v α ω ↔ Overlap y c' s' p' q' rev (v / t) (α / t) (ω / t))
    (hs : ∀ k ω, R k → LastAt x c s p q rev k ω → ¬ LongAt x c s p q rev k ω →
      ∃ k', R k' ∧ LastAt y c' s' p' q' rev k' (ω / t) ∧ ValAt y (val y c' s' p' q' rev k') (V k / t) ∧ ¬ LongAt y c' s' p' q' rev k' (ω / t)) :
    ∀ k, R k → V' k = V k / t := by
  have partner : ∀ k, R k → ∃ k' ω, R k' ∧ LastAt x c s p q rev k ω ∧ LastAt y c' s' p' q' rev k' (ω / t) ∧ V' k' = V k / t ∧
      (LongAt x c s p q rev k ω ↔ LongAt y c' s' p' q' rev k' (ω / t)) := by
    intro k hk
    obtain ⟨ω, hω⟩ := hx.ends k hk
    by_cases hL : LongAt x c s p q rev k ω
    · obtain ⟨k', h1, h2, h3⟩ := long_partner ht hx hy hc hk hL
      exact ⟨k', ω, h1, hω, h2.1, h3, iff_of_true hL h2⟩
    · obtain ⟨k', h1, h2, h3, h4⟩ := hs k ω hk hω hL
      exact ⟨k', ω, h1, hω, h2, tendsto_nhds_unique (hy.vals k' h1) h3, iff_of_false hL h4⟩
  choose! f ω f1 f2 f3 f4 f5 using partner
  have mono : ∀ k k', k < k' → R k → R k' → f k < f k' := by
    intro k k' hkk hk hk'
    have h1 := hx.order k k' hkk hk hk' _ _ (f2 k hk) (f2 k' hk')
    by_contra hlt
    rcases (not_lt.1 hlt).eq_or_lt with h | h
    · have h2 : ω k' / t = ω k / t := tendsto_nhds_unique (f3 k' hk') (h ▸ f3 k hk)
      have h3 : ω k' = ω k := (div_left_inj' ht.ne').1 h2
      rcases h1 with h1 | ⟨-, h4, h5⟩
      · exact h1.ne' h3
      · refine h5 ((f5 k' hk').2 ?_)
        rw [h, h2]; exact (f5 k hk).1 h4
    · have h2 := hy.order _ _ h (f1 k' hk') (f1 k hk) _ _ (f3 k' hk') (f3 k hk)
      rcases h1 with h1 | ⟨h3, h4, h5⟩ <;> rcases h2 with h2 | ⟨h6, h7, h8⟩
      · exact absurd ((div_lt_div_iff_of_pos_right ht).1 h2) h1.le.not_gt
      · exact h1.ne' ((div_left_inj' ht.ne').1 h6)
      · exact ((div_lt_div_iff_of_pos_right ht).1 h2).ne' h3
      · exact h5 ((f5 k' hk').2 h7)
  intro k hk
  have := f4 k hk
  rwa [segment_id hfin f1 mono k hk] at this
end

end CriticalFK.P2025
