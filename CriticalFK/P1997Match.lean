import CriticalFK.P1997Seen
import CriticalFK.P1996Parts

/-! P1997: the names of twins at one pair of good samples (`names_match`), from what each surface shows (`ReadNames`, `Tidy`) and the relations of P598. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P1621 P1622 P598 P1996 P1998

section
variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {v v' : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)
include ht ha hd

/-- The children of a sweep of x and of the same sweep of y. -/
theorem sweep_paired (W : Window) (hP : (seenBy t z a v, v') ∈ Passages .marks (points W)) (hU : Unique v') {l l' : Spot} (hl : IsSpan v l) (hl' : IsSpan v' l')
    (hin : P1996.span v l.1 l.2.1 l.2.2 ⊆ pt '' points (seen z a W)) (he : P1996.span v' l'.1 l'.2.1 l'.2.2 = affineSphere z a ⁻¹' P1996.span v l.1 l.2.1 l.2.2) :
    Paired (seenBy t z a v) (kidsIn v l) v' (kidsIn v' l') fun _ _ => True := by
  have e0 : P1996.span (seenBy t z a v) (down t l).1 (down t l).2.1 (down t l).2.2 = affineSphere z a ⁻¹' P1996.span v l.1 l.2.1 l.2.2 := by
    rw [span_seen ht ha hd]
    show _ ⁻¹' P1996.span v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) (t.toNNReal * (t.toNNReal⁻¹ * l.2.2)) = _
    rw [time_back ht, time_back ht]
  obtain ⟨l₁, g1, g2, g3, g4, g5⟩ := passage_partner hP (down_span ht hl) (by rw [e0, ← window_seen ha W]; exact preimage_mono hin)
  obtain ⟨-, -, hlt, -⟩ := down_span (z := z) (a := a) ht hl
  obtain rfl : l₁ = l' := by
    refine hU.span _ _ g1 hl' ?_
    have h := g3 0 _ le_rfl
    rw [add_zero, add_zero, add_tsub_cancel_of_le hlt.le, ← g2] at h
    rw [← h, e0, he]
  rw [← down_in (z := z) (a := a) (v := v) ht]
  exact ⟨fun d h => let ⟨d', h1, h2⟩ := g4 d h; ⟨d', h1, h2, trivial⟩, fun d h => let ⟨d', h1, h2⟩ := g5 d h; ⟨d', h1, h2, trivial⟩⟩

/-- A remaining cell of x and the same one of y. -/
theorem end_same (W : Window) (hE : (seenBy t z a v, v') ∈ Ends .marks (points W)) (hU : Unique v') {l l' : Spot} (hl : IsRest v l) (hr : HasRim v l.1) (hl' : IsRest v' l')
    (hin : rest .marks v l.1 l.2.1 ⊆ pt '' points (seen z a W)) (he : rest .marks v' l'.1 l'.2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1) :
    SameEnd .marks (seenBy t z a v) (down t l).1 (down t l).2.1 v' l'.1 l'.2.1 := by
  have e0 : rest .marks (seenBy t z a v) (down t l).1 (down t l).2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1 := by
    rw [rest_seen ht ha hd]
    show _ ⁻¹' rest .marks v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) = _
    rw [time_back ht]
  obtain ⟨p, h1, h2⟩ := down_rest (z := z) (a := a) ht hl
  obtain ⟨p₀, h3, h4⟩ := down_rim (z := z) (a := a) ht hr
  rw [show (down t l).1 = l.1 from rfl, h3] at h1; obtain rfl := Option.some.inj h1
  obtain ⟨a', s', E⟩ := hE l.1 (down t l).2.1 p₀ h3 h2 h4 (by
    rw [show rest .marks (seenBy t z a v) l.1 (down t l).2.1 = _ from e0, ← window_seen ha W]; exact preimage_mono hin)
  obtain ⟨q, q', f1, f2, -, -, -, f3, -, -, f4, -⟩ := id E
  rw [h3] at f1; obtain rfl := Option.some.inj f1
  obtain ⟨u1, u2⟩ := hU.rest (a', s', 0) l' ⟨q', f2, by simpa using (f3 0).1 (by simpa using h2)⟩ hl' (by
    show rest .marks v' a' s' = _
    rw [← f4, he]; exact e0)
  dsimp only at u1 u2
  subst u1 u2
  exact E
end

/-- What one surface shows of the entries of a block; C is the limit cut. -/
structure ReadNames {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (C : ChartCut c) (l : ℕ → Spot) : Prop where
  sweep : ∀ k, kindAt c b k = some 1 → IsSpan (surfaceInput x z.1) (l k) ∧ wholePiece x c b z k = P1996.span (surfaceInput x z.1) (l k).1 (l k).2.1 (l k).2.2
  terminal : ∀ k, kindAt c b k = some 6 → IsRest (surfaceInput x z.1) (l k) ∧ HasRim (surfaceInput x z.1) (l k).1 ∧ wholePiece x c b z k = rest .marks (surfaceInput x z.1) (l k).1 (l k).2.1
  stopped : ∀ i k, terminalAt c b i = some k → kindAt c b k = some 6 ∧ Stopped (surfaceInput x z.1) (l k) (C.2.1 (some b) i) (C.2.2 (some b) i)
  swept : ∀ i, (compiledLayout c b).terminals.length ≤ i →
    Swept (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) (i - (compiledLayout c b).terminals.length) (C.2.1 (some b) i) (C.2.2 (some b) i)

/-- **Names of twins at one pair of good samples.** -/
theorem names_match {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0)
    {K : Set ℂ} {W : Window} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} (hd : Function.Injective (surfaceInput x q.1.1).2.1.1.1.2)
    (hP : (seenBy t z a (surfaceInput x q.1.1),surfaceInput y q.2.1) ∈ Passages .marks (points W)) (hE : (seenBy t z a (surfaceInput x q.1.1),surfaceInput y q.2.1) ∈ Ends .marks (points W))
    (hU : Unique (surfaceInput y q.2.1)) (tx : Tidy (surfaceInput x q.1.1)) (ty : Tidy (surfaceInput y q.2.1)) (h : MovedCharts x y z a K W e e' q) (g : Grouped e.1 e.2) (g' : Grouped e'.1 e'.2)
    {l l' : ℕ → Spot} (hx : ReadNames x e.1 e.2 q.1 (L.cut e.1 q.1) l) (hy : ReadNames y e'.1 e'.2 q.2 (N.cut e'.1 q.2) l') : TwinNames L N e e' q := by
  obtain ⟨hgx, -, hl, hw⟩ := h
  have hin := (inside_of hgx.2.2).1
  suffices H : ∀ i, normalMode ((L.cut e.1 q.1).2.1 (some e.2) i) = normalMode ((N.cut e'.1 q.2).2.1 (some e'.2) i) ∧
      ∀ r, named (normalTree ((L.cut e.1 q.1).2.1 (some e.2) i) ((L.cut e.1 q.1).2.2 (some e.2) i) r) = named (normalTree ((N.cut e'.1 q.2).2.1 (some e'.2) i) ((N.cut e'.1 q.2).2.2 (some e'.2) i) r) from
    ⟨funext fun i => (H i).1.symm, fun i r => ((H i).2 r).symm⟩
  intro i
  cases hi : terminalAt e.1 e.2 i with
  | some k =>
    have hi' := (terminal_same hl g g' i).symm.trans hi
    obtain ⟨hk, h1⟩ := hx.stopped i k hi
    obtain ⟨hk', h2⟩ := hy.stopped i k hi'
    obtain ⟨r1, r2, r3⟩ := hx.terminal k hk
    obtain ⟨r4, r5, r6⟩ := hy.terminal k hk'
    have E := end_same ht ha hd W hE hU r1 r2 r4 (r3 ▸ hin k) (by rw [← r3, ← r6, hw k])
    exact stopped_same (tx.seen ht ha hd) ty E (down_rest ht r1) (h1.seen ht ha hd) h2
  | none =>
    have h1 : (compiledLayout e.1 e.2).terminals.length ≤ i := List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 hi)
    have h2 := same_count hl
    have s1 := hx.swept i h1
    have s2 := hy.swept i (h2 ▸ h1)
    have hk : {k | kindAt e'.1 e'.2 k = some 1} = {k | kindAt e.1 e.2 k = some 1} := by ext k; exact iff_of_eq (by rw [mem_ofPred_eq, mem_ofPred_eq, kind_same hl k])
    rw [hk, ← h2] at s2
    have nodes : ∀ d ∈ ⋃ k ∈ {k | kindAt e.1 e.2 k = some 1}, kidsIn (surfaceInput x q.1.1) (l k), ∃ p, nodeAt (surfaceInput x q.1.1) d = some p := fun d h => by
      obtain ⟨k, -, h⟩ := mem_iUnion₂.1 h; exact kids_in d h
    refine swept_same (v := seenBy t z a (surfaceInput x q.1.1)) (R := fun _ _ => True) (Paired.iUnion fun k hk => ?_) ?_ (s1.seen ht ha hd nodes) s2
    · have hk' := (kind_same hl k).symm.trans hk
      obtain ⟨r1, r2⟩ := hx.sweep k hk
      obtain ⟨r3, r4⟩ := hy.sweep k hk'
      exact sweep_paired ht ha hd W hP hU r1 r3 (r2 ▸ hin k) (by rw [← r2, ← r4, hw k])
    · intro d h d' h' p p' e1 e2 e3
      obtain ⟨k, -, i, _, _, rfl, -⟩ := mem_iUnion₂.1 h
      obtain ⟨k', -, i', _, _, rfl, -⟩ := mem_iUnion₂.1 h'
      exact ty.apart _ _ _ _ _ _ e1 e2 e3

end CriticalFK.P1997
