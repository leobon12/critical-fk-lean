import CriticalFK.P872Outline

/-! P873: the notions of the outline of `P537.Gap2`. Primary addresses (perimeter ranks, limit
tree) are called `a`; chronological names (requests) are called `n`. Cuts and step charts are those of P872. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

open P872 (Cut CutsGood InteriorSeeds StepChart)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The address is present in the limit tree. -/
def Present (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) : Prop :=
  ∃ v, (p.limit ω).tree a = .inr v

/-- The chronological name `n` leads to the primary caller `a` from some size on. -/
def Follows (p : PrimaryData Ω) (ω : Ω) (n a : S12.Address) : Prop :=
  ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a

/-- One node, no geometry: up to a time after `t` a fixed list of cuts is good from some size on.
`κ` is a cutoff in units of the scale; the cutoff `κ'` in units of the blue perimeter selects the same
jumps. The jump at the cut number `m` detaches the primary child number `kid m`, and the
children in `I` are among them. -/
structure NodeCuts (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (t s : ℝ) (I : Finset ℕ)
    (κ κ' : ℚ) (cuts : List Cut) (kid : ℕ → ℕ) (B : ℝ) : Prop where
  pos : 0 < κ ∧ (κ : ℝ) ≤ s ∧ 0 < κ' ∧ 0 < B
  last : ∃ lo hi : ℚ, cuts.getLast? = some (.time lo hi) ∧ t < lo
  times : ∀ c ∈ cuts, ∀ lo hi, c = .time lo hi → 0 ≤ lo ∧ lo < hi
  good : ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, CutsGood (p.finite j ω) a (p.scale j) κ s u cuts
  same : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
    ((κ' : ℝ) * palmBlue (p.finite j ω) < stepSize e.step ↔ (κ : ℝ) * p.scale j < stepSize e.step)
  kids : ∀ m f r, cuts[m]? = some (.jump f r) → Present p ω (child a (kid m)) ∧
    ∀ᶠ j in atTop, ∃ i e c, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a (kid m)) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
      0 < e.child.filling.1
  wanted : ∀ i ∈ I, Present p ω (child a i) → ∃ m f r, cuts[m]? = some (.jump f r) ∧ kid m = i
  rings : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs,
    e.step = .face side runs → (runs.length : ℝ) ≤ B * p.scale j

/-- The placed cells of a block are small, for all late sizes. -/
def FineBlock (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) (b : Block) : Prop :=
  ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r →
    Small δ (p.placement ω j '' (b.piece (p.finite j ω) (p.scale j) u i r).cell)

/-- A fine chart of the caller `a` under the name `n`. The child with the label `s` is the primary
child number `num s`; the children in `I` are left out as wholes. -/
def FineChart (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) (n a : S12.Address) (I : Finset ℕ) : Prop :=
  ∃ (b : Block) (K : Finset ℕ) (num : ℕ → ℕ), b.Named n ∧ b.Marks (ownKey n) ∧ FineBlock p ω δ b ∧
    (∀ u, InteriorSeeds u → ∀ᶠ j in atTop, ChartAt (p.finite j ω) (p.scale j) u n b K) ∧
    (∀ s ∈ K, Present p ω (child a (num s)) ∧ Follows p ω (child n s) (child a (num s))) ∧
    ∀ i ∈ I, Present p ω (child a i) → ∃ s ∈ K, num s = i

/-- A fine chart of the central ring. -/
def FineRing (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) : Prop :=
  ∃ C : Block, C.Shape ∧ C.Marks 0 ∧ (∀ r ∈ C.q, IsCentral r) ∧ FineBlock p ω δ C ∧
    ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, RingAt (p.finite j ω) (p.scale j) u C

/-- Two cutoffs which separate the same steps give the same lists of jumps. -/
theorem jumpIndices_congr {x : PalmSample} {a : S12.Address} {P P' : ℝ} {κ κ' : ℚ}
    (h : ∀ e ∈ requestTrace x a, ((κ' : ℝ) * P' < stepSize e.step ↔ (κ : ℝ) * P < stepSize e.step))
    (f : Bool) : jumpIndices x a P' κ' f = jumpIndices x a P κ f := by
  unfold jumpIndices
  refine List.filter_congr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have h1 := h _ (List.getElem_mem hi')
  rw [List.getElem?_eq_getElem hi', Option.map_some]
  cases hs : (requestTrace x a)[i].step <;> rw [hs] at h1 <;> simp only [stepSize] at h1 <;>
    simp only [h1]

/-- Without wanted children this is `P872.CutsStabilize`. -/
theorem NodeCuts.stabilize {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {t s : ℝ} {I : Finset ℕ}
    {κ κ' : ℚ} {cuts : List Cut} {kid : ℕ → ℕ} {B : ℝ} (h : NodeCuts p ω a t s I κ κ' cuts kid B) :
    P872.CutsStabilize p ω a t s := by
  have hk : ∀ᶠ j in atTop, ∀ n : Fin cuts.length, ∀ f r, cuts[n] = .jump f r → ∃ i e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a (kid n)) =
        some (detachedCaller (p.finite j ω).2.1 c e) := by
    refine eventually_all.mpr fun n => ?_
    cases hn : cuts[n] with
    | time lo hi => exact Eventually.of_forall fun j f r h => by simp at h
    | jump f r =>
      have hn' : cuts[n.val]? = some (.jump f r) := by
        rw [List.getElem?_eq_getElem n.2]; exact congrArg some hn
      filter_upwards [(h.kids n f r hn').2] with j ⟨i, e, c, h1, h2, h3, h4, _⟩ f' r' hh
      cases hh
      exact ⟨i, e, c, h1, h2, h3, h4⟩
  refine ⟨κ, κ', cuts, kid, B, h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2, h.last, h.times,
    h.good, ?_⟩
  filter_upwards [h.same, h.rings, hk] with j h1 h2 h3
  refine ⟨fun e he => ⟨h1 e he, h2 e he⟩, fun n f r hn => ?_⟩
  obtain ⟨hlt, hn⟩ := List.getElem?_eq_some_iff.mp hn
  exact h3 ⟨n, hlt⟩ f r hn

/-- One step down in the chronological names. -/
theorem descend_append {x : PalmSample} : ∀ (l : S12.Address) (c : FanCaller _) (s : ℕ),
    descendMosaicCaller x c (l ++ [s]) =
      (descendMosaicCaller x c l).bind fun d => descendMosaicCaller x d [s]
  | [], c, s => by simp [descendMosaicCaller]
  | i :: l, c, s => by
    simp only [List.cons_append, descendMosaicCaller, Bind.bind, Option.bind_assoc]
    refine Option.bind_congr fun ⟨f, κ, r⟩ _ => ?_
    dsimp only
    split_ifs
    · rfl
    · simp only [Option.bind_assoc]
      refine Option.bind_congr fun j _ => Option.bind_congr fun e _ => ?_
      exact (descend_append l _ s)

theorem mosaicCaller_child (x : PalmSample) (n : S12.Address) (s : ℕ) :
    mosaicCaller x (child n s) = (mosaicCaller x n).bind fun d => descendMosaicCaller x d [s] := by
  unfold child
  rcases n with - | ⟨i, l⟩
  · simp only [if_true, mosaicCaller, Bind.bind, Option.bind_assoc]
    exact Option.bind_congr fun pair _ => rfl
  · rw [if_neg (List.cons_ne_nil i l)]
    simp only [mosaicCaller, Bind.bind, Option.bind_assoc]
    refine Option.bind_congr fun pair _ => ?_
    rcases i with - | i
    · exact descend_append l _ s
    · exact descend_append (i :: l) _ s

/-- The child behind the jump number `r` of the kind `f` above `κ` blue perimeters. -/
theorem mosaicCaller_jump {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c)
    {f : Bool} {κ : ℚ} (hκ : 0 < κ) {r i : ℕ} {e}
    (hi : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some i)
    (he : (mosaicTrace x n)[i]? = some e) :
    mosaicCaller x (child n (Encodable.encode (f, κ, r))) = some (detachedCaller x.2.1 c e) := by
  have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [mosaicCaller_child, hc, Option.bind_some]
  simp only [descendMosaicCaller, Encodable.encodek, Bind.bind, Option.bind_some, if_neg (not_le.mpr hκ)]
  unfold mosaicJumpIndices at hi
  rw [ht] at hi he
  rw [hi, Option.bind_some, he, Option.bind_some]

/-- The two roots have the same name in both languages. -/
theorem follows_root (p : PrimaryData Ω) (ω : Ω) : Follows p ω [] [] ∧ Follows p ω [0] [0] :=
  ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩

end CriticalFK.P873
