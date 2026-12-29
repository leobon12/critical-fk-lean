import CriticalFK.P2275Pair

/-! P2275, part 4: **two visits which correspond** (`Like`). Source number and labels need the sides up to the start only (`number_like`, `label_like`); cuts and staying targets the whole branch (`cut_like`, `stays_like`). What the
two nodes show: `rim_alike` (at the start), `node_alike` (all but the area). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2275
open CriticalFK.S15 CriticalFK.I01
open K13 (Data Visit Met)
open P1552 (Full Visits Visited life track side jump piece)
open P1553 (aim height)
open P1602 (shellSphere MovedCaller)
open P1899 (ratio noArea RimAlike)
open P1991 (Fine)
open P2028 (Shared)
open S04 (boundaryCircle)

/-- The visit U' of r' is the visit U of r seen from the shell. -/
structure Like (c : GridCode) (i : ℕ) (r r' : Full) (U U' : Visit) : Prop where
  moved : MovedCaller c (P598.caller r.2.1 U.caller) (P598.caller r'.2.1 U'.caller)
  goal : U'.goal = U.goal
  start : U'.start = unit i * U.start
  positive : U'.positive = U.positive
  up : U'.up = U.up
  fresh : U'.fresh = U.fresh
  begins : U.fresh = true → U.touch ∈ boundaryCircle ∧ U'.touch ∈ boundaryCircle ∧
    shellSphere c ((K13.quantum r'.2.1 U'.caller).embed U'.touch) = (K13.quantum r.2.1 U.caller).embed U.touch
  cell : closure ((K13.quantum r'.2.1 U'.caller).embed '' U'.part) = shellSphere c ⁻¹' closure ((K13.quantum r.2.1 U.caller).embed '' U.part)

theorem height_visit (D : Data) (U : Visit) (σ : S07.Side) (l : ℕ) : U.height D.1 σ l = height D U.caller U.goal σ l := by cases σ <;> rfl

variable {c : GridCode} {i : ℕ} {r r' : Full} {V V' : Visits} {U U' : Visit}

theorem number_like (F : Fine r V) (F' : Fine r' V') (hn : Met r.2.1 U.caller) (hn' : Met r'.2.1 U'.caller) (S : Shared c i r r' U.caller U'.caller)
    (L : Like c i r r' U U') : U'.sourceNumber r'.2.1 = U.sourceNumber r.2.1 := by
  unfold K13.Visit.sourceNumber
  rw [L.fresh]
  by_cases hf : U.fresh = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    obtain ⟨h1,h2,h3⟩ := L.begins hf
    exact turn_same F F' hn hn' S h1 h2 h3
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- **The labels.** -/
theorem label_like (F : Fine r V) (F' : Fine r' V') (hn : Met r.2.1 U.caller) (hn' : Met r'.2.1 U'.caller) (S : Shared c i r r' U.caller U'.caller)
    (L : Like c i r r' U U') (hs : ∀ u ≤ U.start, ∀ σ, side r'.2 U'.caller U.goal σ (unit i * u) = unit i * side r.2 U.caller U.goal σ u) (l : ℕ) :
    U'.label r'.2.1 l = U.label r.2.1 l := by
  have hh : ∀ σ, U'.height r'.2.1 σ l = unit i * U.height r.2.1 σ l := fun σ => by
    rw [height_visit, height_visit, L.goal]; exact height_scaled F F' hn hn' S _ σ l
  have hl : ∀ σ, ∀ u ≤ U.start, U'.len r'.2.1 σ (unit i * u) = unit i * U.len r.2.1 σ u := fun σ u hu => by
    show side r'.2 U'.caller U'.goal σ _ = _
    rw [L.goal]; exact hs u hu σ
  have hi : ∀ σ, sInf (U'.len r'.2.1 σ '' Iic U'.start) = unit i * sInf (U.len r.2.1 σ '' Iic U.start) := fun σ => by
    rw [L.start, ← unit_Iic]; exact inf_unit (hl σ)
  have hsp : U'.spot r'.2.1 l = (U.spot r.2.1 l).map fun x : ℝ => (unit i : ℝ) * x := by
    unfold K13.Visit.spot
    rw [hh, hh, hi, hi, L.start, hl _ _ le_rfl]
    simp only [unit_lt]
    split_ifs
    · simp only [Option.map_some, mul_add]
    · simp only [Option.map_some, mul_sub]
    · rfl
  unfold K13.Visit.label
  rw [hsp, number_like F F' hn hn' S L]
  cases U.spot r.2.1 l with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    rw [L.start, hl _ _ le_rfl, hl _ _ le_rfl, ← mul_add, mul_div_mul_left _ _ (unit_real i).ne']

section Whole
variable (W : Whole c i r r' U.caller U'.caller U.goal) (L : Like c i r r' U U')
include W L

theorem later_like (u : ℝ≥0) (s : S07.Side) : U'.Later r'.2.1 (unit i * u,s) ↔ U.Later r.2.1 (u,s) := by
  have h0 : 0 < unit i * u ↔ 0 < u := mul_pos_iff_of_pos_left (unit_pos i)
  refine and_congr ?_ ?_
  · show 0 < unit i * u ∧ ((unit i * u : ℝ≥0) : ℝ≥0∞) < life r'.2 U'.caller U'.goal ∧ jump r'.2 U'.caller U'.goal s (unit i * u) ≠ 0 ↔
      0 < u ∧ (u : ℝ≥0∞) < life r.2 U.caller U.goal ∧ jump r.2 U.caller U.goal s u ≠ 0
    rw [h0, L.goal, W.lt_life]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [W.jump u s h1 h2, mul_ne_zero_iff, and_iff_right (unit_real i).ne']
  · show U'.start < unit i * u ↔ U.start < u
    rw [L.start]; exact mul_lt_mul_iff_right₀ (unit_pos i)

theorem size_like {u : ℝ≥0} {s : S07.Side} (h : U.Later r.2.1 (u,s)) : U'.size r'.2.1 (unit i * u,s) = unit i * U.size r.2.1 (u,s) := by
  show |jump r'.2 U'.caller U'.goal s (unit i * u)| = _
  rw [L.goal, W.jump u s h.1.1 h.1.2.1, abs_mul, abs_of_pos (unit_real i)]; rfl

theorem cut_like {l : ℕ} {u : ℝ≥0} {s : S07.Side} (h : U.Cut r.2.1 l (u,s)) : U'.Cut r'.2.1 l (unit i * u,s) := by
  have inj : Function.Injective fun e : ℝ≥0 × S07.Side => (unit i * e.1,e.2) := fun e e' k => by
    obtain ⟨e1,e2⟩ := Prod.mk.inj k
    exact Prod.ext (mul_left_cancel₀ (unit_ne i) e1) e2
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨(later_like W L u s).2 h1,?_,?_⟩
  · have e : {e | U'.Later r'.2.1 e ∧ U'.size r'.2.1 (unit i * u,s) < U'.size r'.2.1 e} =
        (fun e : ℝ≥0 × S07.Side => (unit i * e.1,e.2)) '' {e | U.Later r.2.1 e ∧ U.size r.2.1 (u,s) < U.size r.2.1 e} := by
      ext ⟨x,k⟩
      obtain ⟨v,rfl⟩ := exists_unit i x
      constructor
      · rintro ⟨a1,a2⟩
        have a3 := (later_like W L v k).1 a1
        rw [size_like W L h1, size_like W L a3, unit_lt] at a2
        exact ⟨(v,k),⟨a3,a2⟩,rfl⟩
      · rintro ⟨e,⟨a1,a2⟩,a3⟩
        obtain rfl : e = (v,k) := inj a3
        refine ⟨(later_like W L v k).2 a1,?_⟩
        rw [size_like W L h1, size_like W L a1, unit_lt]; exact a2
    rw [e, inj.encard_image]; exact h2
  · rintro ⟨x,k⟩ a1 a2
    obtain ⟨v,rfl⟩ := exists_unit i x
    have a3 := (later_like W L v k).1 a1
    rw [size_like W L h1, size_like W L a3] at a2
    exact congrArg (fun e : ℝ≥0 × S07.Side => (unit i * e.1,e.2)) (h3 (v,k) a3 (mul_left_cancel₀ (unit_real i).ne' a2))

theorem stays_like (hh : ∀ σ l, height r'.2 U'.caller U.goal σ l = unit i * height r.2 U.caller U.goal σ l) (u : ℝ≥0) (s : S07.Side) (l : ℕ) :
    U'.Stays r'.2.1 (unit i * u,s) l ↔ U.Stays r.2.1 (u,s) l := by
  have hl : ∀ u, U'.len r'.2.1 s (unit i * u) = unit i * U.len r.2.1 s u := fun u => by
    show side r'.2 U'.caller U'.goal s _ = _
    rw [L.goal]; exact W.side u s
  unfold K13.Visit.Stays
  dsimp only
  rw [height_visit, height_visit, L.goal, hh, hl, ← unit_Iio, inf_unit (fun u _ => hl u), unit_lt, unit_lt]
end Whole

/-! ### Nodes -/

variable {a : S12.Address} {p p' : S12.PrimaryNode}

theorem order_eq (h : U.Shows r.2.1 a p) (h' : U'.Shows r'.2.1 a p') (hl : ∀ l, U'.label r'.2.1 l = U.label r.2.1 l) : p'.2.2.2.2.2.2.2 = p.2.2.2.2.2.2.2 := by
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · rw [h.labels, h'.labels, hl]
  · rw [h.order, h'.order, hl, hl]

/-- **What the rim shows.** -/
theorem rim_alike (F : Fine r V) (F' : Fine r' V') (hn : Met r.2.1 U.caller) (hn' : Met r'.2.1 U'.caller) (S : Shared c i r r' U.caller U'.caller)
    (L : Like c i r r' U U') (hs : ∀ u ≤ U.start, ∀ σ, side r'.2 U'.caller U.goal σ (unit i * u) = unit i * side r.2 U.caller U.goal σ u)
    (h : U.Shows r.2.1 a p) (h' : U'.Shows r'.2.1 a p') : RimAlike (ratio i) p p' := by
  refine ⟨h'.birth.trans h.birth.symm,?_,?_,fun k => ?_,order_eq h h' (label_like F F' hn hn' S L hs)⟩
  · exact h'.sign.trans ((by rw [L.positive, L.up] : (U'.positive,U'.up) = (U.positive,U.up)).trans h.sign.symm)
  · exact h'.source.trans ((number_like F F' hn hn' S L).trans h.source.symm)
  · have e : ∀ σ, U'.len r'.2.1 σ (U'.start + 0) = unit i * U.len r.2.1 σ (U.start + 0) := fun σ => by
      rw [add_zero, add_zero, L.start]
      show side r'.2 U'.caller U'.goal σ _ = _
      rw [L.goal]; exact hs _ le_rfl σ
    rw [div_ratio]
    fin_cases k
    · exact ((h'.sides 0).1.trans (e .left)).trans (congrArg _ (h.sides 0).1.symm)
    · exact ((h'.sides 0).2.trans (e .right)).trans (congrArg _ (h.sides 0).2.symm)

/-- **The node up to its area.** -/
theorem node_alike (F : Fine r V) (F' : Fine r' V') (hn : Met r.2.1 U.caller) (hn' : Met r'.2.1 U'.caller) (S : Shared c i r r' U.caller U'.caller)
    (L : Like c i r r' U U') (W : Whole c i r r' U.caller U'.caller U.goal) (h : U.Shows r.2.1 a p) (h' : U'.Shows r'.2.1 a p') :
    noArea p' = noArea (convertNode (ratio i) p) := by
  have ht := ratio_pos i
  have hR := rim_alike F F' hn hn' S L (fun u _ σ => W.side u σ) h h'
  obtain ⟨r1,r2,r3,-,r5⟩ := hR
  obtain ⟨r2,r2'⟩ := Prod.mk.inj r2
  have hlife : p'.2.2.2.2.1 = p.2.2.2.2.1 / ENNReal.ofReal (ratio i) := by
    have e1 : p'.2.2.2.2.1 = life r'.2 U'.caller U'.goal - U'.start := h'.life
    have e2 : p.2.2.2.2.1 = life r.2 U.caller U.goal - U.start := h.life
    rw [e1, e2, L.goal, W.life, L.start, ENNReal.coe_mul, ← ENNReal.mul_sub (fun _ _ => ENNReal.coe_ne_top), ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos ht, ratio_inv,
      ENNReal.ofReal_coe_nnreal]
  have hside : p'.2.2.2.2.2.2.1 = convertPath (ratio i) p.2.2.2.2.2.2.1 := by
    refine GMCTilings.CadlagPath.ext (funext fun u => PiLp.ext fun k => ?_)
    have hr : (ratio i).toNNReal = (unit i)⁻¹ := by
      apply NNReal.eq; rw [Real.coe_toNNReal _ ht.le, NNReal.coe_inv, ← ratio_inv, inv_inv]
    have e0 : U'.start + u = unit i * (U.start + (ratio i).toNNReal * u) := by
      rw [mul_add, hr, mul_inv_cancel_left₀ (unit_ne i), L.start]
    have e1 : ∀ σ, U'.len r'.2.1 σ (U'.start + u) = unit i * U.len r.2.1 σ (U.start + (ratio i).toNNReal * u) := fun σ => by
      rw [e0]
      show side r'.2 U'.caller U'.goal σ _ = _
      rw [L.goal]; exact W.side _ σ
    have key : ∀ k, K13.sideOf p' k u = unit i * K13.sideOf p k ((ratio i).toNNReal * u) := fun k => by
      fin_cases k
      · exact ((h'.sides u).1.trans (e1 .left)).trans (congrArg _ (h.sides _).1.symm)
      · exact ((h'.sides u).2.trans (e1 .right)).trans (congrArg _ (h.sides _).2.symm)
    have := P1996.side_unit ht p k u
    rw [ratio_inv] at this
    exact (key k).trans this.symm
  refine Prod.ext r1 (Prod.ext r2 (Prod.ext r2' (Prod.ext r3 (Prod.ext hlife (Prod.ext rfl (Prod.ext hside r5))))))

end CriticalFK.P2275
#print axioms CriticalFK.P2275.node_alike
#print axioms CriticalFK.P2275.cut_like
#print axioms CriticalFK.P2275.stays_like
