import CriticalFK.P466Arc
import CriticalFK.P466Tip
import CriticalFK.S44StatementsField

/-! P466, deterministic: two explorations from one source which agree until they are separated. `Fork` collects what is used of the two paths.
The time of separation `σ` is the first time at which the first path meets the arc between the targets; the component of the second target is
then a raw cut of the first path, with one access at the pinch point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P466
open CriticalFK.S05 CriticalFK.S07 CriticalFK.S44

/-- What is used of the two geometries `g` (towards `y`) and `g'` (towards `y'`). -/
structure Fork (x y y' : ℂ) (g g' : Geometry) : Prop where
  good : GoodMarks x y
  good' : GoodMarks x y'
  ne : y ≠ y'
  gen : P106.Gen g
  gen' : P106.Gen g'
  far : Tendsto (parentTrace (geometricMarks x y) g) atTop (𝓝 y)
  far' : Tendsto (parentTrace (geometricMarks x y') g') atTop (𝓝 y')
  miss : ∀ s, parentTrace (geometricMarks x y) g s ≠ y'
  miss' : ∀ s, parentTrace (geometricMarks x y') g' s ≠ y
  lt : ∀ j a b, g.excursion j = some (a, b) → a < b
  lt' : ∀ j a b, g'.excursion j = some (a, b) → a < b
  /-- loops do not touch the circle -/
  inner : ∀ j a b, g.excursion j = some (a, b) → ∀ t ∈ Icc a b, ‖parentTrace (geometricMarks x y) g t‖ < 1
  inner' : ∀ j a b, g'.excursion j = some (a, b) → ∀ t ∈ Icc a b, ‖parentTrace (geometricMarks x y') g' t‖ < 1
  gap : ∀ t, ZeroGap g t ↔ ¬ InTour g t
  gap' : ∀ t, ZeroGap g' t ↔ ¬ InTour g' t
  agree : ∀ s, targetCollar (targetComponent (geometricMarks x y) g s) y' → ∃ t, SameUntil x y y' g g' s t

/-- The past of a path meets a closed set for the first time. -/
theorem exists_first {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) {A : Set ℂ} (hA : IsClosed A) (h : ∃ t, γ t ∈ A) :
    γ (sInf {t : ℝ≥0 | γ t ∈ A}) ∈ A ∧ ∀ s < sInf {t : ℝ≥0 | γ t ∈ A}, γ s ∉ A := by
  have h1 : IsClosed {t : ℝ≥0 | γ t ∈ A} := hA.preimage hγ
  exact ⟨h1.csInf_mem h (OrderBot.bddBelow _), fun s hs k =>
    absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ {t : ℝ≥0 | γ t ∈ A} from k)) (not_le.2 hs)⟩

namespace Fork
variable {x y y' : ℂ} {g g' : Geometry}

theorem marks (F : Fork x y y' g g') : P112.Marks (geometricMarks x y) := F.good
theorem marks' (F : Fork x y y' g g') : P112.Marks (geometricMarks x y') := F.good'
theorem tame (F : Fork x y y' g g') : P103.Tame g := F.gen.tame
theorem tame' (F : Fork x y y' g g') : P103.Tame g' := F.gen'.tame
theorem zero (F : Fork x y y' g g') : g.full 0 = 0 := F.gen.full0
theorem zero' (F : Fork x y y' g g') : g'.full 0 = 0 := F.gen'.full0
theorem pasts (F : Fork x y y' g g') : Pasts (parentTrace (geometricMarks x y') g') := P466.pasts F.marks' F.gen'
theorem cont (F : Fork x y y' g g') : Continuous (parentTrace (geometricMarks x y) g) := P103.parentTrace_continuous _ F.tame
theorem cont' (F : Fork x y y' g g') : Continuous (parentTrace (geometricMarks x y') g') := P103.parentTrace_continuous _ F.tame'

theorem start {z : ℂ} {f : Geometry} (hm : GoodMarks x z) (ht : P103.Tame f) (h0 : f.full 0 = 0) :
    parentTrace (geometricMarks x z) f 0 = x := by
  have hd : P112.Marks (geometricMarks x z) := hm
  have hm1 : ‖P101.mid x z‖ = 1 := P101.mid_norm x z
  have hm0 : P101.mid x z ≠ 0 := P110.ne_zero_of_norm hm1
  rw [P112.trace_eq hd ht, h0]
  show x * P101.mid x z * (P101.mid x z * 0 + 1) / (0 + P101.mid x z) = x
  rw [mul_zero, zero_add, zero_add, mul_one, mul_div_cancel_right₀ _ hm0]

theorem ball {z : ℂ} {f : Geometry} (hm : GoodMarks x z) (ht : P103.Tame f) (s : ℝ≥0) :
    ‖parentTrace (geometricMarks x z) f s‖ ≤ 1 := by
  have hd : P112.Marks (geometricMarks x z) := hm
  have hi : 0 < (P101.mid x z).im := P101.mid_im hm.1 hm.2.1 hm.2.2
  rw [P112.trace_eq hd ht]
  rcases (ht.2 s).eq_or_lt with h | h
  · exact (P110.mo_real hm.1 (P101.mid_norm x z) hi h.symm).le
  · exact (P110.mo_lt hm.1 (P101.mid_norm x z) hi h).le

/-- **Separated exactly when the arc has been met.** -/
theorem collar_iff {z z' : ℂ} {f : Geometry} (hm : GoodMarks x z) (hm' : GoodMarks x z') (hne : z ≠ z') (ht : P103.Tame f)
    (h0 : f.full 0 = 0) (hmiss : ∀ s, parentTrace (geometricMarks x z) f s ≠ z') (s : ℝ≥0) :
    targetCollar (targetComponent (geometricMarks x z) f s) z' ↔
      ∀ r ≤ s, parentTrace (geometricMarks x z) f r ∉ arc x z z' := by
  have hd : P112.Marks (geometricMarks x z) := hm
  have hc := P103.parentTrace_continuous (geometricMarks x z) ht
  have hT := P112.target_spec hd ht s
  have hK : IsCompact (parentTrace (geometricMarks x z) f '' Icc 0 s) := isCompact_Icc.image hc
  constructor
  · intro h r hr hA
    refine disjoint_left.1 (disjoint_of_collar hm.1 hm.2.1 hm'.2.1 hm.2.2 hm'.2.2 hne
      (isPreconnected_Icc.image _ hc.continuousOn) ?_ ⟨0, ⟨le_rfl, zero_le⟩, start hm ht h0⟩ ?_ ?_
      (P112.comp_open hK.isClosed hT.1) (P112.comp_conn hT.1) (P112.comp_sub hT.1) hT.2 h) ⟨r, ⟨zero_le, hr⟩, rfl⟩ hA
    · rintro _ ⟨q, -, rfl⟩; exact mem_closedBall_zero_iff.2 (ball hm ht q)
    · rintro ⟨q, -, h⟩; exact P112.trace_ne hd ht q h
    · rintro ⟨q, -, h⟩; exact hmiss q h
  · intro h
    refine collar_of_disjoint hm.1 hm.2.1 hm'.2.1 hK.isClosed hT.1 (disjoint_left.2 ?_) hT.2
    rintro _ ⟨r, hr, rfl⟩; exact h r hr.2

theorem runs_of_same {s t : ℝ≥0} (h : SameUntil x y y' g g' s t) : ∃ φ, φ s = t ∧
    Runs (parentTrace (geometricMarks x y) g) (parentTrace (geometricMarks x y') g') φ s := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ, h4, h1, h2, h3, fun r hr => (h5 r hr).1⟩

/-- The first path meets the arc: otherwise the second one would follow it to `y`. -/
theorem hits (F : Fork x y y' g g') : ∃ t, parentTrace (geometricMarks x y) g t ∈ arc x y y' := by
  by_contra hno
  push Not at hno
  have hall : ∀ s, ∃ φ, Runs (parentTrace (geometricMarks x y) g) (parentTrace (geometricMarks x y') g') φ s := fun s => by
    obtain ⟨t, ht⟩ := F.agree s ((collar_iff F.good F.good' F.ne F.tame F.zero F.miss s).2 fun r _ => hno r)
    obtain ⟨φ, -, h⟩ := runs_of_same ht
    exact ⟨φ, h⟩
  choose Φ hΦ using hall
  let u : ℕ → ℝ≥0 := fun n => Φ n n
  have hu : ∀ n m : ℕ, n ≤ m → u n = Φ m n := fun n m h =>
    Runs.unique F.pasts (hΦ n) (hΦ m) le_rfl (Nat.cast_le.2 h)
  have hmo : Monotone u := fun n m h => by
    rw [hu n m h]
    exact (hΦ m).2.1.monotoneOn ⟨zero_le, Nat.cast_le.2 h⟩ ⟨zero_le, le_rfl⟩ (Nat.cast_le.2 h)
  have hlim : Tendsto (fun n => parentTrace (geometricMarks x y') g' (u n)) atTop (𝓝 y) :=
    (F.far.comp tendsto_natCast_atTop_atTop).congr fun n => ((hΦ n).2.2.2 n le_rfl).symm
  by_cases hb : BddAbove (range u)
  · exact F.miss' _ (tendsto_nhds_unique ((F.cont'.tendsto _).comp (tendsto_atTop_ciSup hmo hb)) hlim)
  · have h1 : Tendsto u atTop atTop := tendsto_atTop_atTop_of_monotone hmo fun b => by
      obtain ⟨_, ⟨n, rfl⟩, h⟩ := not_bddAbove_iff.1 hb b
      exact ⟨n, h.le⟩
    exact F.ne (tendsto_nhds_unique hlim (F.far'.comp h1))

/-- The time of separation. -/
def sep (x y y' : ℂ) (g : Geometry) : ℝ≥0 := sInf {t | parentTrace (geometricMarks x y) g t ∈ arc x y y'}

theorem sep_mem (F : Fork x y y' g g') : parentTrace (geometricMarks x y) g (sep x y y' g) ∈ arc x y y' :=
  (exists_first F.cont (arc_compact x y y').isClosed F.hits).1

theorem sep_before (F : Fork x y y' g g') : ∀ s < sep x y y' g, parentTrace (geometricMarks x y) g s ∉ arc x y y' :=
  (exists_first F.cont (arc_compact x y y').isClosed F.hits).2

theorem sep_pos (F : Fork x y y' g g') : 0 < sep x y y' g := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := F.sep_mem
  rw [h, start F.good F.tame F.zero] at h1
  exact source_notMem F.good.1 F.good.2.1 F.good'.2.1 F.good.2.2 F.good'.2.2 h1

theorem off_circle {f : Geometry} {z : ℂ} (hl : ∀ j a b, f.excursion j = some (a, b) → a < b)
    (hi : ∀ j a b, f.excursion j = some (a, b) → ∀ t ∈ Icc a b, ‖parentTrace (geometricMarks x z) f t‖ < 1)
    {t : ℝ≥0} (ht : ‖parentTrace (geometricMarks x z) f t‖ = 1) : ¬ InTour f t ∧ ¬ StartsTour f t ∧ ¬ isPositiveBirth f t := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, a, b, h, hab⟩; exact absurd ht (hi j a b h t (Ioo_subset_Icc_self hab)).ne
  · rintro ⟨j, b, h⟩; exact absurd ht (hi j t b h t ⟨le_rfl, (hl j t b h).le⟩).ne
  · rintro ⟨j, a, b, h, rfl⟩; exact absurd ht (hi j a t h t ⟨(hl j a t h).le, le_rfl⟩).ne

end Fork
end CriticalFK.P466
