import CriticalFK.P1294Match
import CriticalFK.P597Units
import CriticalFK.P599Entry
import CriticalFK.P1291Paths

/-! P1785: what one record of a block says about the root of a continuation, and why payload and mode then
determine the shape of this root. No probability. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1785
open I01 P559 P1291
open P1294 (FirstLabel NearWindow windowTree)

/-- Sign bits of a root: those of the mode, except that an entry which continues a stopped route has none. -/
def signs (t : Bool) (e : EntryMode) : Bool × Bool := if t then (false,false) else e.2.1

/-- Perimeter of the disk i in the payload. -/
def per (u : BlockPayload) (i : ℕ) : ℝ := (u.1 i).2.2.1 3

/-- The two sides, for a rim of length one and a target at r. -/
def vec (r : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 1 - r]

@[simp] theorem vec_zero (r : ℝ) : vec r 0 = r := rfl
@[simp] theorem vec_one (r : ℝ) : vec r 1 = 1 - r := rfl

/-- Number, signs, source, labels and order of the root of an entry which continues a list. -/
def Marked (t : Bool) (e : EntryMode) (x : Unit ⊕ S12.PrimaryNode) : Prop :=
  ∃ v, x = .inr v ∧ v.1 = Encodable.encode ([] : S12.Address) ∧ (v.2.1, v.2.2.1) = signs t e ∧
    v.2.2.2.1 = 0 ∧ v.2.2.2.2.2.2.2 = e.2.2

/-- A route with target at r: start, positivity before the end, smallness near and after the end, and the queries
with a small window around r make the same steps. -/
structure Live (i : ℕ) (u : BlockPayload) (T : S12.PrimaryInput) (r : ℝ) : Prop where
  start : rootPath T 0 = per u i • vec r
  up : ∀ t : ℝ≥0, (t : ℝ≥0∞) < rootDuration T → ∃ δ > 0, Held (rootPath T) t δ
  low : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℝ≥0, rootDuration T ≤ ((q + δ : ℝ≥0) : ℝ≥0∞) →
    ∀ a : Fin 2, |rootPath T q a| ≤ ε
  share : ∀ t : ℝ≥0, (t : ℝ≥0∞) < rootDuration T → NearWindow u i r fun Q =>
    ∀ q ≤ t, rootPath Q q - rootPath Q 0 = rootPath T q - rootPath T 0

/-- The root of an entry which continues a list. -/
def Old (t : Bool) (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  Marked t e (T []) ∧
    (((¬ ∃ j r, FirstLabel e.2.2.1 j r) ∧ rootDuration T = 0 ∧ ∀ q, rootPath T q = per u i • vec 1) ∨
     (per u i = 0 ∧ rootDuration T = 0 ∧ ∀ q, rootPath T q = 0) ∨
     (per u i ≠ 0 ∧ ∃ j r, FirstLabel e.2.2.1 j r ∧ Live i u T r))

/-- A root without its sign bits and its area. -/
def core : Unit ⊕ S12.PrimaryNode → Unit ⊕ (ℕ × ℝ × ℝ≥0∞ × S12.SidePath × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) :=
  Sum.map id fun v => (v.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.2)

/-- The root of a fresh entry is the root of query zero, up to signs. -/
def New (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  core (T []) = core (payloadTree u i 0 []) ∧ ∀ v, T [] = .inr v → (v.2.1, v.2.2.1) = e.2.1

def Rec (t : Bool) (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  (e.1 = true → New i u e T) ∧ (e.1 = false → Old t i u e T)

/-! ### Uniqueness -/

variable {t : Bool} {i : ℕ} {u : BlockPayload} {e : EntryMode} {T T' : S12.PrimaryInput} {r : ℝ}

theorem Live.agree (h : Live i u T r) (h' : Live i u T' r) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < rootDuration T)
    (hq' : (q : ℝ≥0∞) < rootDuration T') : rootPath T q = rootPath T' q := by
  obtain ⟨Q, a, b⟩ := (h.share q hq).both (h'.share q hq')
  have := (a q le_rfl).symm.trans (b q le_rfl)
  rw [h.start, h'.start] at this
  exact sub_left_injective this

theorem Live.life_pos (h : Live i u T r) (hP : per u i ≠ 0) : 0 < rootDuration T := by
  by_contra h0
  have h0 : rootDuration T = 0 := by simpa using h0
  have key : ∀ a : Fin 2, rootPath T 0 a = 0 := fun a => abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, -, hb⟩ := h.low ε hε
    simpa using hb 0 (by rw [h0]; exact zero_le) a)
  have a := key 0
  have b := key 1
  rw [h.start] at a b
  simp only [PiLp.smul_apply, vec_zero, vec_one, smul_eq_mul] at a b
  exact hP (by linarith)

theorem Live.life_le (h : Live i u T r) (h' : Live i u T' r) (hP : per u i ≠ 0) :
    rootDuration T' ≤ rootDuration T := by
  by_contra hlt
  push Not at hlt
  have hfin : rootDuration T ≠ ⊤ := (hlt.trans_le le_top).ne
  have hc : (((rootDuration T).toNNReal : ℝ≥0) : ℝ≥0∞) = rootDuration T := ENNReal.coe_toNNReal hfin
  set D := (rootDuration T).toNNReal with hD
  have hD0 : 0 < D := by rw [← ENNReal.coe_pos, hc]; exact h.life_pos hP
  obtain ⟨δ, hδ, hb⟩ := h'.up D (hc ▸ hlt)
  obtain ⟨η, hη, hs⟩ := h.low (δ / 2) (half_pos hδ)
  have h1 : D - min η (D / 2) < D := tsub_lt_self hD0 (lt_min hη (half_pos hD0))
  have h2 : D ≤ D - min η (D / 2) + η := by
    refine le_trans ?_ (add_le_add_right (min_le_left η (D / 2)) _)
    exact le_tsub_add
  have h3 : ((D - min η (D / 2) : ℝ≥0) : ℝ≥0∞) < rootDuration T := by rw [← hc]; exact ENNReal.coe_lt_coe.2 h1
  have h4 := hs _ (by rw [← hc]; exact ENNReal.coe_le_coe.2 h2) 0
  rw [h.agree h' h3 (h3.trans hlt)] at h4
  have h5 := hb _ h1.le 0
  linarith [le_abs_self (rootPath T' (D - min η (D / 2)) 0)]

theorem Live.after (h : Live i u T r) {q : ℝ≥0} (hq : rootDuration T ≤ q) : rootPath T q = 0 := by
  ext a
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, -, hb⟩ := h.low ε hε
  rw [zero_add]
  exact hb q (hq.trans (ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le))) a

theorem Live.unique (h : Live i u T r) (h' : Live i u T' r) (hP : per u i ≠ 0) :
    rootDuration T = rootDuration T' ∧ rootPath T = rootPath T' := by
  have hd := le_antisymm (h'.life_le h hP) (h.life_le h' hP)
  refine ⟨hd, GMCTilings.CadlagPath.ext (funext fun q => ?_)⟩
  rcases lt_or_ge (q : ℝ≥0∞) (rootDuration T) with hq | hq
  · exact h.agree h' hq (hd ▸ hq)
  · exact (h.after hq).trans (h'.after (hd ▸ hq)).symm

/-- **Payload, mode and kind of the entry determine the shape of the root.** -/
theorem Old.unique (h : Old t i u e T) (h' : Old t i u e T') : nodeShape (T []) = nodeShape (T' []) := by
  obtain ⟨⟨v, hv, a1, a2, a3, a4⟩, hr⟩ := h
  obtain ⟨⟨w, hw, b1, b2, b3, b4⟩, hr'⟩ := h'
  have key : rootDuration T = rootDuration T' ∧ rootPath T = rootPath T' := by
    have cst {c : EuclideanSpace ℝ (Fin 2)} (h1 : ∀ q, rootPath T q = c) (h2 : ∀ q, rootPath T' q = c) :
        rootPath T = rootPath T' := GMCTilings.CadlagPath.ext (funext fun q => (h1 q).trans (h2 q).symm)
    rcases hr with ⟨n, d, p⟩ | ⟨z, d, p⟩ | ⟨z, j, r, f, L⟩ <;>
      rcases hr' with ⟨n', d', p'⟩ | ⟨z', d', p'⟩ | ⟨z', j', r', f', L'⟩
    · exact ⟨d.trans d'.symm, cst p p'⟩
    · exact ⟨d.trans d'.symm, cst (fun q => by rw [p, z', zero_smul]) p'⟩
    · exact absurd ⟨_, _, f'⟩ n
    · exact ⟨d.trans d'.symm, cst p (fun q => by rw [p', z, zero_smul])⟩
    · exact ⟨d.trans d'.symm, cst p p'⟩
    · exact absurd z z'
    · exact absurd ⟨_, _, f⟩ n'
    · exact absurd z' z
    · obtain rfl := f.unique f'
      obtain rfl := Sum.inr.inj (f.1.symm.trans f'.1)
      exact L.unique L' z
  simp only [rootDuration, rootPath, hv, hw] at key
  have hs := Prod.mk.inj (a2.trans b2.symm)
  rw [hv, hw]
  simp only [nodeShape, Sum.inr.injEq, Prod.mk.injEq]
  exact ⟨a1.trans b1.symm, hs.1, hs.2, a3.trans b3.symm, key.1, Prod.ext key.2 (a4.trans b4.symm)⟩

theorem New.unique (h : New i u e T) (h' : New i u e T') : nodeShape (T []) = nodeShape (T' []) := by
  have hc := h.1.trans h'.1.symm
  have s := h.2
  have s' := h'.2
  cases hv : T [] with
  | inl x => cases hw : T' [] with
    | inl y => rfl
    | inr w => rw [hv, hw] at hc; simp [core] at hc
  | inr v => cases hw : T' [] with
    | inl y => rw [hv, hw] at hc; simp [core] at hc
    | inr w =>
      have hs := Prod.mk.inj ((s v hv).trans (s' w hw).symm)
      rw [hv, hw] at hc
      simp only [core, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hc
      simp only [nodeShape, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨hc.1, hs.1, hs.2, hc.2.1, hc.2.2.1, hc.2.2.2⟩

theorem Rec.unique (h : Rec t i u e T) (h' : Rec t i u e T') : nodeShape (T []) = nodeShape (T' []) := by
  cases he : e.1 with
  | true => exact (h.1 he).unique (h'.1 he)
  | false => exact (h.2 he).unique (h'.2 he)

end CriticalFK.P1785
