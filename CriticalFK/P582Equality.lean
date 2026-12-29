import CriticalFK.P582Domination
import CriticalFK.P420Equality
import CriticalFK.I01DefsActual11Mass

/-! The equality rows are integer slabs for the chunk displacements, with a shift
which reads no chunk. Integration of the chunks alone gives the equality profit and
a summable weight of the bins. -/
noncomputable section
open MeasureTheory Function
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P582
open S22

variable {n e k w f H : ℕ} {p : IntegrationPlan n e k w f H}

/-- The stored lower coordinate has the opposite sign. -/
def sgn (a : Fin 2) : ℤ := if a = 0 then 1 else -1

theorem sgn_sq (a : Fin 2) : sgn a * sgn a = 1 := by unfold sgn; split_ifs <;> rfl

namespace Layout
variable (L : Layout p)

def disp (x : P419.Word H) (l : Fin k × Fin 2) : ℤ :=
  sgn l.2 * P419.pos (word (L.chunk l.1) x) l.2 (L.chunk l.1).card

def allChunks : Finset (Fin H) := Finset.univ.biUnion L.chunk

/-- The part of a height which reads no chunk. -/
def outside (x : P419.Word H) (a : Fin 2) (u : ℕ) : ℤ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin H => m.val < u ∧ m ∉ L.allChunks), letter x a m

variable {L}

theorem chunk_disjoint {l m : Fin k} (h : l ≠ m) : Disjoint (L.chunk l) (L.chunk m) :=
  Finset.disjoint_left.mpr fun q h1 h2 => by
    simp only [chunk, mem_moves] at h1 h2
    have := L.chunkPair l m h; omega

theorem outside_free (l : Fin k) (a : Fin 2) (u : ℕ) :
    Free (L.chunk l) fun x => L.outside x a u := by
  intro x y hxy
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ∉ L.chunk l := fun h => (Finset.mem_filter.mp hm).2.2
    (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, h⟩)
  unfold letter shellCoordinate
  rw [hxy m hm']

theorem pos_split (x : P419.Word H) (a : Fin 2) {u : ℕ}
    (hu : ∀ l, u ≤ L.xl l ∨ L.xr l ≤ u) :
    P419.pos x a u = (∑ l, if L.xr l ≤ u then
      P419.pos (word (L.chunk l) x) a (L.chunk l).card else 0) + L.outside x a u := by
  have h1 : P419.pos x a u = ∑ m ∈ Finset.univ.filter (fun m : Fin H => m.val < u),
      letter x a m := by rw [Finset.sum_filter]; rfl
  have h2 : (Finset.univ.filter fun m : Fin H => m.val < u) =
      (Finset.univ.biUnion fun l => (L.chunk l).filter fun m => m.val < u) ∪
        Finset.univ.filter (fun m : Fin H => m.val < u ∧ m ∉ L.allChunks) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, allChunks]
    constructor
    · intro h
      by_cases h2 : ∃ l, m ∈ L.chunk l
      · exact .inl (h2.imp fun l hl => ⟨hl, h⟩)
      · exact .inr ⟨h, h2⟩
    · rintro (⟨l, -, h⟩ | ⟨h, -⟩) <;> exact h
  rw [h1, h2, Finset.sum_union, Finset.sum_biUnion]
  · unfold outside
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [prefix_sum]
    have hr := L.chunkH l
    have hlen := L.chunkLen l
    split_ifs with h
    · congr 1
      unfold rank
      congr 1
      refine Finset.filter_true_of_mem fun m hm => ?_
      simp only [chunk, mem_moves] at hm; omega
    · have h0 : rank (L.chunk l) u = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m hm => ?_)
        simp only [chunk, mem_moves] at hm
        have := hu l; omega
      rw [h0, P419.pos_zero]
  · intro l _ m _ hlm
    exact (chunk_disjoint hlm).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, allChunks]
      at h1 h2
    obtain ⟨l, hl, -⟩ := h1
    exact h2.2 ⟨l, hl⟩

abbrev src (p : IntegrationPlan n e k w f H) (i : Fin e) : ℤ :=
  p.equalities.leaves.time (p.equalities.row i).source
abbrev tgt (p : IntegrationPlan n e k w f H) (i : Fin e) : ℤ :=
  p.equalities.leaves.time (p.equalities.row i).target

variable (L) in
/-- What the row `i` reads outside the chunks, with the offset. -/
def rowShift (ρ : ℝ) (i : Fin e) (x : P419.Word H) : ℝ :=
  -((((sgn (p.equalities.row i).sourceCoord *
      L.outside x (p.equalities.row i).sourceCoord (src p i).toNat : ℤ) : ℝ) -
      if (p.equalities.row i).sourceCoord = 1 then ρ else 0) -
    (((sgn (p.equalities.row i).targetCoord *
      L.outside x (p.equalities.row i).targetCoord (tgt p i).toNat : ℤ) : ℝ) -
      if (p.equalities.row i).targetCoord = 1 then ρ else 0))

theorem rowShift_free (ρ : ℝ) (i : Fin e) (l : Fin k) : Free (L.chunk l) (L.rowShift ρ i) := by
  intro x y hxy
  have h (a u) : L.outside x a u = L.outside y a u := outside_free l a u x y hxy
  unfold rowShift
  rw [h, h]

theorem before_iff (l : Fin k) {u : ℤ} (h0 : 0 ≤ u) :
    ((p.chunk l).Nonempty ∧ ∀ q ∈ p.chunk l, q < u) ↔ L.xr l ≤ u.toNat := by
  have hlen := L.chunkLen l
  constructor
  · rintro ⟨-, h⟩
    have := h ((L.xr l : ℤ) - 1) ((L.chunkMem l _).mpr (by omega))
    omega
  · intro h
    refine ⟨⟨L.xl l, (L.chunkMem l _).mpr (by omega)⟩, fun q hq => ?_⟩
    have := (L.chunkMem l q).mp hq
    omega

variable {r₀ κ : ℝ}

theorem endHeight_eq (ρ : ℝ) (X : Fin H → S08.RawMove) (t : ℤ) (a : Fin 2) :
    I01.endHeight ρ X t a = ((sgn a * P419.pos (shellEncoding X) a t.toNat : ℤ) : ℝ) -
      if a = 1 then ρ else 0 := by
  unfold I01.endHeight wordEndpoint sgn
  rw [wordHeight_eq]
  by_cases h : a = 0 <;> simp [h]

theorem row_eq (hv : p.Valid r₀ κ) (ρ : ℝ) (X : Fin H → S08.RawMove) (i : Fin e) :
    I01.endHeight ρ X (src p i) (p.equalities.row i).sourceCoord -
      I01.endHeight ρ X (tgt p i) (p.equalities.row i).targetCoord =
    ((p.matrix.mulVec (L.disp (shellEncoding X))) i : ℝ) -
      L.rowShift ρ i (shellEncoding X) := by
  have hs := (hv.2.2.1 (p.equalities.row i).source).1
  have ht := (hv.2.2.1 (p.equalities.row i).target).1
  set x := shellEncoding X
  have hcol (u : ℤ) (hu : 0 ≤ u) (a : Fin 2) :
      ∑ l : Fin k × Fin 2, (if (p.chunk l.1).Nonempty ∧ (∀ q ∈ p.chunk l.1, q < u) ∧ l.2 = a
        then (1 : ℤ) else 0) * L.disp x l =
      sgn a * ∑ l, if L.xr l ≤ u.toNat then
        P419.pos (word (L.chunk l) x) a (L.chunk l).card else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := before_iff (L := L) l hu
    rw [Finset.sum_eq_single a]
    · by_cases h1 : L.xr l ≤ u.toNat
      · have h2 := h.mpr h1
        rw [ite_eq_left ⟨h2.1, h2.2, rfl⟩, ite_eq_left h1, one_mul]
        rfl
      · rw [ite_eq_right fun h2 => h1 (h.mp ⟨h2.1, h2.2.1⟩), ite_eq_right h1]
        simp
    · intro b _ hb
      rw [ite_eq_right fun h2 => hb h2.2.2, zero_mul]
    · simp
  have hM : (p.matrix.mulVec (L.disp x)) i =
      sgn (p.equalities.row i).sourceCoord * (∑ l, if L.xr l ≤ (src p i).toNat then
        P419.pos (word (L.chunk l) x) (p.equalities.row i).sourceCoord (L.chunk l).card else 0) -
      sgn (p.equalities.row i).targetCoord * (∑ l, if L.xr l ≤ (tgt p i).toNat then
        P419.pos (word (L.chunk l) x) (p.equalities.row i).targetCoord
          (L.chunk l).card else 0) := by
    rw [← hcol _ hs, ← hcol _ ht, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_mul]
    rfl
  rw [endHeight_eq, endHeight_eq, pos_split (L := L) x _ (fun l => L.leafChunk _ l),
    pos_split (L := L) x _ (fun l => L.leafChunk _ l), hM]
  unfold rowShift
  push_cast
  ring

theorem disp_bound {bin} {x : P419.Word H} (hx : L.InBins bin x) (l : Fin k × Fin 2) :
    |(L.disp x l : ℝ)| ≤ F10.chunkScale (L.chunk l.1).card * (2 : ℝ) ^ bin l := by
  have h1 := P419.natAbs_le_oscillation (S22.shellCoordinate (word (L.chunk l.1) x) l.2 1)
    le_rfl (Nat.zero_le _)
  have h2 := P419.pos_zero (word (L.chunk l.1) x) l.2
  unfold P419.pos at h2
  rw [h2, sub_zero, Nat.cast_natAbs, Int.cast_abs] at h1
  have h3 : |(L.disp x l : ℝ)| =
      |(P419.pos (word (L.chunk l.1) x) l.2 (L.chunk l.1).card : ℝ)| := by
    unfold disp sgn
    split_ifs <;> simp
  rw [h3, mul_comm]
  exact h1.trans (hx l.1 l.2).1

theorem widths_card (l : Fin k) : (p.chunk l).card = (L.chunk l).card := by
  rw [chunk_card]
  have h : p.chunk l = Finset.Ico (L.xl l : ℤ) (L.xr l) := by
    ext q; rw [L.chunkMem, Finset.mem_Ico]
  rw [h, Int.card_Ico]
  omega

/-- The weight left by one bin vector. -/
def binWeight (C β : ℝ) (bin : Fin k × Fin 2 → ℕ) : ℝ≥0∞ :=
  ∏ l, ENNReal.ofReal (3 * C * ((2 : ℝ) ^ bin l) ^ (-β))

theorem chunk_extract (hv : p.Valid r₀ κ) {C β : ℝ} (hC : 1 ≤ C)
    (henv : ∀ n : ℕ, 4 ≤ n → ∀ y k,
      S21.rawIntegral n (fun v => if P420.PairFits y k v then 1 else 0) ≤
        ∏ a : Fin 2, ENNReal.ofReal (C * (F10.chunkScale n)⁻¹ * ((2 : ℝ) ^ k a) ^ (-1 - β)))
    (ρ : ℝ) (bin : Fin k × Fin 2 → ℕ) (h : P419.Word H → ℝ≥0∞)
    (hh : ∀ l, Free (L.chunk l) h) :
    (∫⁻ x, h x * (if L.InBins bin x ∧ ∀ i, |((p.matrix.mulVec (L.disp x)) i : ℝ) -
        L.rowShift ρ i x| ≤ (p.equalities.row i).width then 1 else 0)
        ∂Measure.pi fun _ => stepLaw) ≤
      ENNReal.ofReal (Real.exp (-p.profit)) * binWeight C β bin *
        ∫⁻ x, h x ∂Measure.pi fun _ => stepLaw := by
  have hC0 : 0 ≤ C := by linarith
  let a : Fin k × Fin 2 → ℝ := fun l => F10.chunkScale (L.chunk l.1).card
  let B : Fin k × Fin 2 → ℝ := fun l => (2 : ℝ) ^ bin l
  let wd : Fin e → ℝ := fun i => (p.equalities.row i).width
  have ha (l) : 1 ≤ a l := chunkScale_ge l.1
  have hB (l) : 1 ≤ B l := one_le_pow₀ (by norm_num)
  have h4 (l : Fin k) : 4 ≤ (L.chunk l).card := by
    rw [chunk_card]; have := L.chunkLen l; omega
  let Slab (z : Fin k × Fin 2 → ℤ) (x : P419.Word H) : Prop :=
    F09.InSlabs p.matrix wd a B (fun i => L.rowShift ρ i x) z
  let g (z : Fin k × Fin 2 → ℤ) (l : Fin k) (x : P419.Word H) : ℝ≥0∞ :=
    if P420.PairFits (fun c => sgn c * z (l, c)) (fun c => bin (l, c)) (word (L.chunk l) x)
      then 1 else 0
  let c (l : Fin k) : ℝ≥0∞ := ∏ b : Fin 2,
    ENNReal.ofReal (C * (a (l, b))⁻¹ * (B (l, b)) ^ (-1 - β))
  let q : ℝ≥0∞ := ENNReal.ofReal
    (C ^ Fintype.card (Fin k × Fin 2) * ∏ l, (a l)⁻¹ * (B l) ^ (-1 - β))
  have hq : ∏ l, c l = q := by
    simp only [c, q]
    rw [← Fintype.prod_prod_type' (f := fun l b => ENNReal.ofReal
      (C * (a (l, b))⁻¹ * (B (l, b)) ^ (-1 - β))), ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun l _ => by rw [mul_assoc]
    · intro l _
      have := (ha l).trans' zero_le_one
      have := (hB l).trans' zero_le_one
      positivity
  have hpt (x : P419.Word H) : h x * (if L.InBins bin x ∧
      ∀ i, |((p.matrix.mulVec (L.disp x)) i : ℝ) - L.rowShift ρ i x| ≤
        (p.equalities.row i).width then 1 else 0) ≤
      ∑' z, (h x * if Slab z x then 1 else 0) * ∏ l, g z l x := by
    split_ifs with hx
    · refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (L.disp x))
      have h1 : Slab (L.disp x) x := ⟨fun l => disp_bound hx.1 l, hx.2⟩
      have h2 (l) : g (L.disp x) l x = 1 := by
        refine ite_eq_left fun b => ⟨?_, hx.1 l b⟩
        simp only [disp]
        rw [← mul_assoc, sgn_sq, one_mul]
        rfl
      rw [ite_eq_left h1]
      simp [h2]
    · simp
  have hz (z) : (∫⁻ x, (h x * if Slab z x then 1 else 0) * ∏ l, g z l x
      ∂Measure.pi fun _ => stepLaw) ≤
      q * ∫⁻ x, (h x * if Slab z x then 1 else 0) ∂Measure.pi fun _ => stepLaw := by
    rw [← hq]
    refine prod_le stepLaw Finset.univ L.chunk (g z) c ?_ ?_ _ ?_
    · intro l _ m _ hlm x y hxy
      simp only [g]
      rw [word_free (chunk_disjoint hlm) x y hxy]
    · intro l _ x
      simp only [g, c, a, B]
      rw [lmarginal_word (L.chunk l) (fun v => if P420.PairFits (fun c => sgn c * z (l, c))
        (fun c => bin (l, c)) v then 1 else 0)]
      exact henv _ (h4 l) _ _
    · intro l _ x y hxy
      have h1 : (fun i => L.rowShift ρ i x) = fun i => L.rowShift ρ i y :=
        funext fun i => rowShift_free ρ i l x y hxy
      have h2 : Slab z x = Slab z y := by simp only [Slab, h1]
      simp only [hh l x y hxy, h2]
  have hprofit : p.profit = F09.rankIntegral p.matrix wd a := by
    unfold IntegrationPlan.profit
    congr 1
    funext l
    simp only [a, widths_card (L := L)]
  have hsum (x : P419.Word H) : (∑' z, if Slab z x then q else 0) ≤
      ENNReal.ofReal (Real.exp (-p.profit)) * binWeight C β bin := by
    refine (P420.equality_mass_bound p.matrix wd a B _ C β (fun i => hv.2.2.2.1 i) ha hB hC0
      (fun _ => q) (fun _ _ => le_rfl)).trans (le_of_eq ?_)
    rw [← hprofit, binWeight, ← ENNReal.ofReal_prod_of_nonneg (fun l _ => by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ x, ∑' z, (h x * if Slab z x then 1 else 0) * ∏ l, g z l x
        ∂Measure.pi fun _ => stepLaw := lintegral_mono hpt
    _ = ∑' z, ∫⁻ x, (h x * if Slab z x then 1 else 0) * ∏ l, g z l x
        ∂Measure.pi fun _ => stepLaw := lintegral_tsum fun _ => Measurable.of_discrete.aemeasurable
    _ ≤ ∑' z, q * ∫⁻ x, (h x * if Slab z x then 1 else 0) ∂Measure.pi fun _ => stepLaw :=
      ENNReal.tsum_le_tsum hz
    _ = ∫⁻ x, h x * ∑' z, (if Slab z x then q else 0) ∂Measure.pi fun _ => stepLaw := by
      simp_rw [← lintegral_const_mul q Measurable.of_discrete]
      rw [← lintegral_tsum fun _ => Measurable.of_discrete.aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      split_ifs <;> ring
    _ ≤ ∫⁻ x, h x * (ENNReal.ofReal (Real.exp (-p.profit)) * binWeight C β bin)
        ∂Measure.pi fun _ => stepLaw := lintegral_mono fun x => mul_le_mul' le_rfl (hsum x)
    _ = _ := by rw [lintegral_mul_const _ .of_discrete, mul_comm]

end Layout
end CriticalFK.P582
