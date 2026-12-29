import CriticalFK.P1598Shape

/-! P1598: charts with the same key, the same places and the same skeleton (numbers of steps, places of the pieces
and of the entered steps, births and numbers of the targets). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- Discrete data of one caller. -/
def skA (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((seenSteps c x P m a, if a = [] ∨ a = [0] then 0 else (childStep x a).getD 0),
    ((poolBirth x a).length, if readsTarget c a then (targetPoolIndex x a).elim 0 (· + 1) else 0))

def skR (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (q : MosaicRequest × ℕ) : ℕ × ℕ :=
  ((pc c x P m q.2 q.1).first, (pc c x P m q.2 q.1).last)

abbrev Skeleton := List ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ)

def skel (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Skeleton :=
  ((callers c).map (skA c P m x), (rq c).zipIdx.map (skR c P m x))

/-- The charts of one class. -/
def Cls (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (s : List (ℕ × ℕ)) (κ : Skeleton) : Set PalmSample :=
  {x | Good c K P m x ∧ rawChartKey c x P m = k ∧ places c x P m = s ∧ skel c P m x = κ}

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

theorem birth_take (x : PalmSample) (a : S12.Address) : poolBirth x a = a.take (poolBirth x a).length := by
  unfold poolBirth
  split
  · simp
  · simp

section
variable (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ)
include hx hy

theorem cls_key : rawChartKey c x P m = rawChartKey c y P m := hx.2.1.trans hy.2.1.symm
theorem cls_places : places c x P m = places c y P m := hx.2.2.1.trans hy.2.2.1.symm

theorem cls_caller {a : S12.Address} (ha : a ∈ callers c) : skA c P m x a = skA c P m y a := by
  have h := congrArg Prod.fst (hx.2.2.2.trans hy.2.2.2.symm)
  exact List.map_inj_left.1 h a ha

theorem cls_piece {i r} (hi : (rq c)[i]? = some r) :
    (pc c x P m i r).first = (pc c y P m i r).first ∧ (pc c x P m i r).last = (pc c y P m i r).last := by
  have h := congrArg Prod.snd (hx.2.2.2.trans hy.2.2.2.symm)
  have h2 := List.map_inj_left.1 h (r, i) (List.mem_zipIdx_iff_getElem?.2 hi)
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

theorem cls_stop {a : S12.Address} (ha : a ∈ callers c) : stopStep c x P m a = stopStep c y P m a := by
  have h := congrArg (fun q => q.1.1) (cls_caller hx hy ha)
  rw [← hx.1.seen_eq, ← hy.1.seen_eq]; exact h

theorem cls_child {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : childStep x b = childStep y b := by
  have h := congrArg (fun q => q.1.2) (cls_caller hx hy hb)
  simp only [skA, h1, h2, or_self, ite_false] at h
  have key : ∀ {w}, Good c K P m w → ∃ l, childStep w b = some l := by
    intro w G
    obtain ⟨d, hd⟩ := G.caller hb
    obtain ⟨u, hu⟩ := P1596.child_of h1 h2
    obtain ⟨c', l, e, -, h4, -⟩ := P1596.child_exists (n := b.dropLast) (s := u) (by rw [← hu]; exact hd)
    exact ⟨l, by rw [hu]; exact h4⟩
  obtain ⟨l, hl⟩ := key hx.1
  obtain ⟨l', hl'⟩ := key hy.1
  rw [hl, hl'] at h ⊢
  simpa using h

theorem cls_entered (a : S12.Address) : entered c x a = entered c y a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact cls_child hx hy hb h.1 h.2.1
  · rfl

theorem cls_birth {a : S12.Address} (ha : a ∈ callers c) :
    poolBirth x a = poolBirth y a ∧ (readsTarget c a → targetPoolIndex x a = targetPoolIndex y a) := by
  have h := cls_caller hx hy ha
  have h1 := congrArg (fun q => q.2.1) h
  have h2 := congrArg (fun q => q.2.2) h
  simp only [skA] at h1 h2
  refine ⟨by rw [birth_take x a, birth_take y a, h1], fun hr => ?_⟩
  simp only [hr, ite_true] at h2
  cases h3 : targetPoolIndex x a <;> cases h4 : targetPoolIndex y a <;> rw [h3, h4] at h2 <;> simp at h2 ⊢
  exact h2

theorem cls_sweep (a : S12.Address) (t : ℕ) (i : Fin c.key.schema.sweeps) : InSweep c x P m a t i ↔ InSweep c y P m a t i := by
  have h := cls_piece hx hy (s_spec i).1
  unfold InSweep sw
  rw [h.1, h.2]

theorem cls_jump (a : S12.Address) (t : ℕ) : AtJump c x P m a t ↔ AtJump c y P m a t := by
  constructor
  · rintro ⟨i, r, h1, h2, h3, h4⟩; exact ⟨i, r, h1, h2, h3, (cls_piece hx hy h1).1 ▸ h4⟩
  · rintro ⟨i, r, h1, h2, h3, h4⟩; exact ⟨i, r, h1, h2, h3, (cls_piece hx hy h1).1 ▸ h4⟩
end

/-! ## Sums over one item -/

/-- Possible items at one place. -/
def Lam (c : FiniteChartCode) (S : Set PalmSample) (a : S12.Address) (t : ℕ) : Set Item := {z | ∃ y ∈ S, stepAt c y a t = z}

/-- Items with a given move. -/
theorem move_sum (w : S08.RawMove) : ∑' z : Item, {z : Item | S08.forgetStep z.1 = w}.indicator mk z =
    ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde w) := by
  rw [ENNReal.tsum_prod', ← P529.marked_fiber_mass]
  refine tsum_congr fun st => ?_
  split_ifs with h
  · have e : ∀ D : S08.Filling, {z : Item | S08.forgetStep z.1 = w}.indicator mk (st, D) =
        ENNReal.ofReal (S08.markedWeight st) * S13.terminalAtomMass (some st.child) D := fun D =>
      indicator_of_mem (show ((st, D) : Item) ∈ {z : Item | S08.forgetStep z.1 = w} from h) _
    simp only [e]
    rw [ENNReal.tsum_mul_left, P529.terminal_mass_sum, mul_one]
  · rw [ENNReal.tsum_eq_zero]
    exact fun D => indicator_of_notMem (show ((st, D) : Item) ∉ {z : Item | S08.forgetStep z.1 = w} from h) _

theorem tsum_indicator_mono {α : Type*} {A B : Set α} (h : A ⊆ B) (F : α → ℝ≥0∞) : ∑' z, A.indicator F z ≤ ∑' z, B.indicator F z :=
  ENNReal.tsum_le_tsum fun z => indicator_le_indicator_of_subset h (fun _ => zero_le) z

/-- A step of a sweep. -/
theorem sweep_step_sum (hx : x ∈ Cls c K P m k s κ) {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} {i : Fin c.key.schema.sweeps}
    (h : InSweep c x P m a t i) : ∑' z, (Lam c (Cls c K P m k s κ) a t).indicator mk z ≤
      if c.sweepRetained i.val then mk (stepAt c x a t) else move (stepAt c x a t) := by
  have key : ∀ y ∈ Cls c K P m k s κ, (sweepItems c y P m i)[t - (sw c x P m i).first]? = some (stepAt c y a t) := by
    intro y hy
    have h1 := hy.1.sweep_item ((cls_sweep hx hy a t i).1 h) ha
    rw [show (sw c x P m i).first = (sw c y P m i).first from (cls_piece hx hy (s_spec i).1).1]
    exact h1.2
  split_ifs with hr
  · refine (tsum_indicator_mono (B := {stepAt c x a t}) ?_ mk).trans (le_of_eq ?_)
    · rintro z ⟨y, hy, rfl⟩
      have h1 := key y hy
      rw [← (share_sweep (cls_key hx hy) i).1 hr, key x hx] at h1
      exact (Option.some.inj h1).symm
    · rw [← tsum_subtype, tsum_singleton]
  · refine (tsum_indicator_mono (B := {z : Item | S08.forgetStep z.1 = S08.forgetStep (stepAt c x a t).1}) ?_ mk).trans
      (le_of_eq (move_sum _))
    rintro z ⟨y, hy, rfl⟩
    have h1 := congrArg (fun l : List S08.RawMove => l[t - (sw c x P m i).first]?) (share_sweep (cls_key hx hy) i).2
    simp only [List.getElem?_map, key x hx, key y hy, Option.map_some, Option.some.injEq] at h1
    exact h1.symm

end CriticalFK.P1598
