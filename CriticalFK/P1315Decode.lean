import CriticalFK.P1315Value
import CriticalFK.P552PlanDefs
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! P1315: the retained raw pieces as a family of placed flags, and the countable key of their incidences. -/
noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1315
open ST1

variable (c : I01.FiniteChartCode) (b : Fin c.blocks)

/-- The decorated map of a realization. -/
abbrev mp (r : I01.ChartRealization) := ST1.representative r.sample.2.1.1.1

/-- The side list of the `i`-th retained piece of the block. -/
def lists (r : I01.ChartRealization) (i : ℕ) : List (S03.TutteSide (mp r)) :=
  match (c.groups[b.val]?.getD [])[i]? with
  | none => []
  | some k => match (I01.finiteMosaicPieces r.sample r.scale c.key.requests r.marks)[k]? with
    | none => []
    | some p => p.sides

theorem chartRaw_eq (r : I01.ChartRealization) (i : ℕ) :
    (I01.chartRaw c r b).2 i = I01.pieceRaw r (lists c b r i) := by
  unfold I01.chartRaw lists
  dsimp only
  cases (c.groups[b.val]?.getD [])[i]? with
  | none => rfl
  | some k =>
    dsimp only
    cases (I01.finiteMosaicPieces r.sample r.scale c.key.requests r.marks)[k]? <;> rfl

/-- A position: piece, side, half of the side. -/
abbrev Pos := ℕ × ℕ × Bool

variable {c} in
def pres (x : P552.DecoderInput c) (j : Pos) : Bool := (((x.1 b).2 j.1).2.1 j.2.1).1

variable {c} in
def place (x : P552.DecoderInput c) (j : Pos) (p : ST1.Triangle) : ST1.Sphere :=
  ((x.1 b).2 j.1).2.2 j.2.1 j.2.2 p

def flg (r : I01.ChartRealization) (j : Pos) : ST1.Flag (ST4.size r.sample.1) :=
  match (lists c b r j.1)[j.2.1]? with
  | some a => I01.sideFlag (mp r) j.2.2 a
  | none => ((⟨0, (ST4.size r.sample.1).pos⟩, false), false)

theorem pres_iff (r : I01.ChartRealization) (j : Pos) :
    pres b (P552.decoderInput c r) j = true ↔ j.2.1 < (lists c b r j.1).length := by
  have h := congrArg (fun y : I01.PieceRaw => (y.2.1 j.2.1).1) (chartRaw_eq c b r j.1)
  change pres b (P552.decoderInput c r) j = _ at h
  rw [h]
  unfold I01.pieceRaw
  dsimp only
  cases hl : (lists c b r j.1)[j.2.1]? with
  | none => simpa using List.getElem?_eq_none_iff.1 hl
  | some a => simpa using (List.getElem?_eq_some_iff.1 hl).1

theorem place_eq (r : I01.ChartRealization) (j : Pos) (hj : pres b (P552.decoderInput c r) j = true)
    (p : ST1.Triangle) : place b (P552.decoderInput c r) j p =
      r.placement (ST1.flagInclusion (mp r).1.val (flg c b r j) p) := by
  have h := congrArg (fun y : I01.PieceRaw => y.2.2 j.2.1 j.2.2 p) (chartRaw_eq c b r j.1)
  change place b (P552.decoderInput c r) j p = _ at h
  rw [h]
  have hl := List.getElem?_eq_getElem ((pres_iff c b r j).1 hj)
  unfold I01.pieceRaw flg
  dsimp only
  rw [hl]

theorem pres_finite (r : I01.ChartRealization) : {j | pres b (P552.decoderInput c r) j = true}.Finite := by
  let N := (c.groups[b.val]?.getD []).length
  let L := ∑ i ∈ Finset.range N, (lists c b r i).length
  refine (Finset.finite_toSet (Finset.range N ×ˢ (Finset.range L ×ˢ (Finset.univ : Finset Bool)))).subset ?_
  intro j hj
  have hj := (pres_iff c b r j).1 hj
  have h1 : j.1 < N := by
    by_contra hn
    have : lists c b r j.1 = [] := by
      unfold lists
      rw [List.getElem?_eq_none_iff.2 (not_lt.1 hn)]
    rw [this] at hj; simp at hj
  have h2 : (lists c b r j.1).length ≤ L :=
    Finset.single_le_sum (f := fun i => (lists c b r i).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 h1)
  simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_univ, and_true]
  exact ⟨h1, hj.trans_le h2⟩

/-! ### The key -/

/-- A representative of an open cell of the triangle, given by its vanishing coordinates. -/
def rep (Z : Finset (Fin 3)) : ST1.Triangle :=
  if h : ∃ p : ST1.Triangle, ∀ i, barycentric p i = 0 ↔ i ∈ Z then h.choose else center

theorem rep_spec (p : ST1.Triangle) (i : Fin 3) :
    barycentric (rep (Finset.univ.filter fun i => barycentric p i = 0)) i = 0 ↔ barycentric p i = 0 := by
  have h : ∃ q : ST1.Triangle, ∀ i, barycentric q i = 0 ↔
      i ∈ Finset.univ.filter fun i => barycentric p i = 0 := ⟨p, fun i => by simp⟩
  unfold rep
  rw [dite_eq_left h, h.choose_spec i]; simp

abbrev Key := (Pos → Bool) × (Pos × Pos × Finset (Fin 3) → Bool)

variable {c} in
def key (x : P552.DecoderInput c) : Key :=
  (pres b x, fun q => pres b x q.1 && (pres b x q.2.1 &&
    decide (place b x q.1 (rep q.2.2) = place b x q.2.1 (rep q.2.2))))

theorem measurable_piece (i : ℕ) : Measurable fun x : P552.DecoderInput c => (x.1 b).2 i :=
  (measurable_pi_apply i).comp (measurable_snd.comp ((measurable_pi_apply b).comp measurable_fst))

theorem measurable_pres (j : Pos) : Measurable fun x : P552.DecoderInput c => pres b x j :=
  measurable_fst.comp ((measurable_pi_apply j.2.1).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_piece c b j.1))))

theorem measurable_place (j : Pos) (p : ST1.Triangle) :
    Measurable fun x : P552.DecoderInput c => place b x j p :=
  (measurable_pi_apply p).comp ((measurable_pi_apply j.2.2).comp ((measurable_pi_apply j.2.1).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_piece c b j.1)))))

theorem measurable_key : Measurable (key (c := c) b) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => measurable_pres c b j) (Measurable.of_eval fun q => ?_)
  refine measurable_to_bool ?_
  have : (fun x : P552.DecoderInput c => pres b x q.1 && (pres b x q.2.1 &&
      decide (place b x q.1 (rep q.2.2) = place b x q.2.1 (rep q.2.2)))) ⁻¹' {true} =
      (fun x => pres b x q.1) ⁻¹' {true} ∩ ((fun x => pres b x q.2.1) ⁻¹' {true} ∩
        {x | place b x q.1 (rep q.2.2) = place b x q.2.1 (rep q.2.2)}) := by
    ext x; simp
  rw [this]
  exact (measurable_pres c b _ (measurableSet_singleton _)).inter
    ((measurable_pres c b _ (measurableSet_singleton _)).inter
      (measurableSet_eq_fun (measurable_place c b _ _) (measurable_place c b _ _)))

theorem finite_support_countable (A : Type) [Countable A] :
    {f : A → Bool | (f ⁻¹' {true}).Finite}.Countable := by
  have h := Set.countable_ofPred_finite_subset (countable_univ (α := A))
  refine (h.preimage_of_injOn (f := fun f : A → Bool => f ⁻¹' {true}) ?_).mono
    fun f hf => show (f ⁻¹' {true}).Finite ∧ f ⁻¹' {true} ⊆ univ from ⟨hf, subset_univ _⟩
  intro f _ g _ e
  funext a
  have h1 : f a = true ↔ g a = true := by
    have := congrArg (a ∈ ·) e; simpa using this
  cases hf : f a <;> cases hg : g a <;> simp_all

theorem key_countable : (range fun r => key b (P552.decoderInput c r)).Countable := by
  refine ((finite_support_countable Pos).prod
    (finite_support_countable (Pos × Pos × Finset (Fin 3)))).mono ?_
  rintro _ ⟨r, rfl⟩
  have h := pres_finite c b r
  have h2 : ((key b (P552.decoderInput c r)).2 ⁻¹' {true}).Finite := by
    refine Set.Finite.subset (h.prod (h.prod (Set.finite_univ (α := Finset (Fin 3))))) ?_
    rintro ⟨j, k, Z⟩ hq
    have hq' : (pres b (P552.decoderInput c r) j && (pres b (P552.decoderInput c r) k &&
      decide (place b (P552.decoderInput c r) j (rep Z) =
        place b (P552.decoderInput c r) k (rep Z)))) = true := hq
    simp only [Bool.and_eq_true] at hq'
    exact mem_prod.2 ⟨hq'.1, mem_prod.2 ⟨hq'.2.1, mem_univ _⟩⟩
  exact mem_prod.2 ⟨h, h2⟩

/-- Equal keys: the same incidences. -/
theorem keeps_of_key {r s : I01.ChartRealization}
    (h : key b (P552.decoderInput c r) = key b (P552.decoderInput c s)) {J : Type} (f : J → Pos)
    (hf : ∀ j, pres b (P552.decoderInput c r) (f j) = true) :
    Keeps (mp r).1.val (mp s).1.val (fun j => flg c b r (f j)) (fun j => flg c b s (f j)) := by
  intro j k p hp
  have hf' : ∀ j, pres b (P552.decoderInput c s) (f j) = true := fun j => by
    rw [← hf j]; exact (congrFun (congrArg Prod.fst h) (f j)).symm
  set Z := Finset.univ.filter fun i => barycentric p i = 0
  have h1 := incl_cell (q := rep Z) (fun i hi => (rep_spec p i).2 hi) hp
  have h2 := congrFun (congrArg Prod.snd h) (f j, f k, Z)
  simp only [key, hf, hf', Bool.true_and, place_eq c b _ _ (hf _), place_eq c b _ _ (hf' _),
    decide_eq_decide] at h2
  exact incl_cell (fun i hi => (rep_spec p i).1 hi) (s.placement.injective (h2.1 (congrArg r.placement h1)))

end CriticalFK.P1315
