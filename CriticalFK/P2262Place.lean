import CriticalFK.P2262Twin
import CriticalFK.P2219Path

/-! P2262, part 2: a place on the rim of a caller, seen from the callers above it (`Lost`: on the way up it hits a value of a side, or the root of a rim). For fixed callers above, almost no place is lost (`lost_ae`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open S08 S07 I01 P1645 P143 P1644
open P1153 (path tot)

/-- The height in the side k of the mother of the number x on the rim of a child which was cut off at σ. -/
def lev (w : S12.SidePath) (k : Fin 2) (σ : ℝ≥0) (x : ℝ) : ℝ := if k = 0 then Function.leftLim (side w k).val σ - x else (side w k).val σ + x

/-- The number on the rim, from its root, of the height l in the side k at time 0; r is the source, m counts turns. -/
def put (w : S12.SidePath) (r : ℝ) (k : Fin 2) (m : ℤ) (l : ℝ) : ℝ := if k = 0 then r * tot w 0 + ((side w k).val 0 - l) + m * tot w 0 else r * tot w 0 - ((side w k).val 0 - l) + m * tot w 0

/-- The choices at one caller: side, number of turns, and whether the source is counted (it is 0 if the caller goes on with the labels of its mother). -/
abbrev Pick := Fin 2 × ℤ × Bool
def src (b : Bool) (r : ℝ) : ℝ := if b then r else 0

/-- The place x on the rim of the caller number n is lost: at a caller i < n above it its height is a value of the side, or it is the root of the rim. -/
def Lost (w : ℕ → S12.SidePath) (r : ℕ → ℝ) (t : ℕ → ℝ≥0 × ℝ≥0) (c : ℕ → Pick) : ℕ → ℝ → Prop
  | 0, _ => False
  | n + 1, x => J (side (w n) (c n).1).val (t n).1 ∧ ((0 < tot (w n) (t n).2 ∧ Val (side (w n) (c n).1).val (t n).2 (lev (w n) (c n).1 (t n).1 x)) ∨
      put (w n) (src (c n).2.2 (r n)) (c n).1 (c n).2.1 (lev (w n) (c n).1 (t n).1 x) = 0 ∨ Lost w r t c n (put (w n) (src (c n).2.2 (r n)) (c n).1 (c n).2.1 (lev (w n) (c n).1 (t n).1 x)))

section meas
variable {X : Type*} [MeasurableSpace X]

theorem meas_side {w : X → S12.SidePath} (hw : Measurable w) (k : Fin 2) : Measurable fun x => side (w x) k := (measurable_pi_apply k).comp (measurable_side.comp hw)

theorem meas_tot {w : X → S12.SidePath} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) : Measurable fun x => tot (w x) (t x) :=
  (meas_val (meas_side hw 0) ht).add (meas_val (meas_side hw 1) ht)

theorem meas_lev {w : X → S12.SidePath} (hw : Measurable w) (k : Fin 2) {σ : X → ℝ≥0} (hσ : Measurable σ) {l : X → ℝ} (hl : Measurable l) : Measurable fun x => lev (w x) k (σ x) (l x) := by
  unfold lev
  split_ifs
  · exact (meas_left (meas_side hw k) hσ).sub hl
  · exact (meas_val (meas_side hw k) hσ).add hl

theorem meas_put {w : X → S12.SidePath} (hw : Measurable w) {r : X → ℝ} (hr : Measurable r) (k : Fin 2) (m : ℤ) {l : X → ℝ} (hl : Measurable l) : Measurable fun x => put (w x) (r x) k m (l x) := by
  have h0 : Measurable fun x => tot (w x) 0 := meas_tot hw measurable_const
  have h1 : Measurable fun x => (side (w x) k).val 0 := meas_val (meas_side hw k) measurable_const
  unfold put
  split_ifs
  · exact ((hr.mul h0).add (h1.sub hl)).add (h0.const_mul _)
  · exact ((hr.mul h0).sub (h1.sub hl)).add (h0.const_mul _)

theorem meas_src (b : Bool) {r : X → ℝ} (hr : Measurable r) : Measurable fun x => src b (r x) := by
  unfold src; split_ifs
  exacts [hr, measurable_const]

theorem meas_lost {w : X → ℕ → S12.SidePath} {r : X → ℕ → ℝ} {t : X → ℕ → ℝ≥0 × ℝ≥0} {c : X → ℕ → Pick} (hw : ∀ i, Measurable fun x => w x i) (hr : ∀ i, Measurable fun x => r x i)
    (ht : ∀ i, Measurable fun x => t x i) (hc : ∀ i, Measurable fun x => c x i) : ∀ (n : ℕ) {l : X → ℝ}, Measurable l → MeasurableSet {x | Lost (w x) (r x) (t x) (c x) n (l x)}
  | 0, _, _ => MeasurableSet.empty
  | n + 1, l, hl => by
    have e : {x | Lost (w x) (r x) (t x) (c x) (n + 1) (l x)} = ⋃ q : Pick, {x | c x n = q} ∩ {x | J (side (w x n) q.1).val (t x n).1 ∧ ((0 < tot (w x n) (t x n).2 ∧ Val (side (w x n) q.1).val (t x n).2 (lev (w x n) q.1 (t x n).1 (l x))) ∨
        put (w x n) (src q.2.2 (r x n)) q.1 q.2.1 (lev (w x n) q.1 (t x n).1 (l x)) = 0 ∨ Lost (w x) (r x) (t x) (c x) n (put (w x n) (src q.2.2 (r x n)) q.1 q.2.1 (lev (w x n) q.1 (t x n).1 (l x))))} := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left', Lost]
    rw [e]
    refine .iUnion fun q => (hc n (measurableSet_singleton q)).inter ?_
    have a1 := meas_lev (hw n) q.1 (ht n).fst hl
    have a2 := meas_put (hw n) (meas_src q.2.2 (hr n)) q.1 q.2.1 a1
    exact (meas_J (meas_side (hw n) _) (ht n).fst).inter (((measurableSet_lt measurable_const (meas_tot (hw n) (ht n).snd)).inter (meas_Val (meas_side (hw n) _) (ht n).snd a1)).union
      ((measurableSet_eq_fun a2 measurable_const).union (meas_lost hw hr ht hc n a2)))

end meas

/-- Almost every level is missed by both sides before the end. -/
def Miss (w : S12.SidePath) : Prop := ∀ᵐ c : ℝ, ∀ k (t : ℝ≥0), 0 < tot w t → ¬ Val (side w k).val t c

theorem ae_lev {A : ℝ → Prop} (h : ∀ᵐ c, A c) (w : S12.SidePath) (k : Fin 2) (σ : ℝ≥0) : ∀ᵐ x, A (lev w k σ x) := by
  unfold lev
  split_ifs
  · exact P2219.ae_sub h _
  · exact P2219.ae_add h _

theorem ae_put {A : ℝ → Prop} (h : ∀ᵐ c, A c) (w : S12.SidePath) (r : ℝ) (k : Fin 2) (m : ℤ) : ∀ᵐ x, A (put w r k m x) := by
  unfold put
  split_ifs
  · filter_upwards [P2219.ae_sub h (r * tot w 0 + (side w k).val 0 + m * tot w 0)] with x hx
    convert hx using 1; ring
  · filter_upwards [P2219.ae_add h (r * tot w 0 - (side w k).val 0 + m * tot w 0)] with x hx
    convert hx using 1; ring

theorem ae_ne (a : ℝ) : ∀ᵐ c : ℝ, c ≠ a := by simp [ae_iff]

/-- **Almost no place is lost.** -/
theorem lost_ae (w : ℕ → S12.SidePath) (r : ℕ → ℝ) : ∀ n, (∀ i < n, Miss (w i)) → ∀ᵐ x, ∀ t c, ¬ Lost w r t c n x
  | 0, _ => .of_forall fun _ _ _ h => h
  | n + 1, H => by
    have ih := lost_ae w r n fun i hi => H i (by omega)
    have h1 : ∀ᵐ x : ℝ, ∀ q : Pick, ∀ σ ∈ {σ | Function.leftLim (side (w n) q.1).val σ ≠ (side (w n) q.1).val σ},
        (∀ k (t : ℝ≥0), 0 < tot (w n) t → ¬ Val (side (w n) k).val t (lev (w n) q.1 σ x)) ∧ put (w n) (src q.2.2 (r n)) q.1 q.2.1 (lev (w n) q.1 σ x) ≠ 0 ∧ ∀ t c, ¬ Lost w r t c n (put (w n) (src q.2.2 (r n)) q.1 q.2.1 (lev (w n) q.1 σ x)) :=
      ae_all_iff.2 fun q => (ae_ball_iff (MoT.S32L4.countable_jumps (side (w n) q.1).property)).2 fun σ _ =>
        (ae_lev (H n (by omega)) _ _ _).and ((ae_lev (ae_put (ae_ne 0) _ _ _ _) _ _ _).and (ae_lev (ae_put ih _ _ _ _) _ _ _))
    filter_upwards [h1] with x hx t c
    rintro ⟨h2, h3⟩
    obtain ⟨a, b, d⟩ := hx (c n) (t n).1 h2
    exact h3.elim (fun h => a _ _ h.1 h.2) fun h => h.elim b (d t c)

/-- A bridge of the caller number n, with path u and source ρ, lands at a lost place of the rim or at its root. -/
def Fall (n : ℕ) (w : ℕ → S12.SidePath) (r : ℕ → ℝ) (u : S12.SidePath) (ρ : ℝ) : Prop :=
  ∃ (τ : ℝ≥0) (q : Pick) (y : (ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Pick)), 0 < tot u τ ∧ J (side u q.1).val τ ∧
    (put u (src q.2.2 ρ) q.1 q.2.1 ((side u q.1).val τ) = 0 ∨ Lost w r y.1 y.2 n (put u (src q.2.2 ρ) q.1 q.2.1 ((side u q.1).val τ)))

theorem fall_null {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {w : X → ℕ → S12.SidePath} {r : X → ℕ → ℝ} {u : X → S12.SidePath} {ρ : X → ℝ} (hw : ∀ i, Measurable fun x => w x i) (hr : ∀ i, Measurable fun x => r x i)
    (hu : Measurable u) (hρ : Measurable ρ) (n : ℕ) : NullMeasurableSet {x | Fall n (w x) (r x) (u x) (ρ x)} μ := by
  have e : {x | Fall n (w x) (r x) (u x) (ρ x)} = ⋃ q : Pick, {x | ∃ z : ℝ≥0 × ((ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Pick)),
      (x, z) ∈ {p : X × (ℝ≥0 × ((ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Pick))) | 0 < tot (u p.1) p.2.1 ∧ J (side (u p.1) q.1).val p.2.1 ∧ (put (u p.1) (src q.2.2 (ρ p.1)) q.1 q.2.1 ((side (u p.1) q.1).val p.2.1) = 0 ∨
        Lost (w p.1) (r p.1) p.2.2.1 p.2.2.2 n (put (u p.1) (src q.2.2 (ρ p.1)) q.1 q.2.1 ((side (u p.1) q.1).val p.2.1)))}} := by
    ext x
    simp only [Fall, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨τ, q, y, h⟩ => ⟨q, (τ, y), h⟩, fun ⟨q, z, h⟩ => ⟨z.1, q, z.2, h⟩⟩
  rw [e]
  refine .iUnion fun q => MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_
  have hu' : Measurable fun p : X × (ℝ≥0 × ((ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Pick))) => u p.1 := hu.comp measurable_fst
  have a1 : Measurable fun p : X × (ℝ≥0 × ((ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Pick))) => (side (u p.1) q.1).val p.2.1 := meas_val (meas_side hu' _) measurable_snd.fst
  have a2 := meas_put hu' (meas_src q.2.2 (hρ.comp measurable_fst)) q.1 q.2.1 a1
  exact (measurableSet_lt measurable_const (meas_tot hu' measurable_snd.fst)).inter ((meas_J (meas_side hu' _) measurable_snd.fst).inter ((measurableSet_eq_fun a2 measurable_const).union
    (meas_lost (fun i => (hw i).comp measurable_fst) (fun i => (hr i).comp measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd.snd.fst) (fun i => (measurable_pi_apply i).comp measurable_snd.snd.snd) n a2)))

end CriticalFK.P2262
