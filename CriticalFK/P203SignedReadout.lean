import CriticalFK.P38HeightReadout
import CriticalFK.P38SubtreeReadout
import CriticalFK.S10DefsPalm
import Mathlib.MeasureTheory.Function.Floor

/-! The signed disk reader retains the physical midpoint modulo 4 lambda.
The point specifying the left side is fixed from the cell index, so it does
not record any unexposed field data. Positive increments put the bounded
cell on the right; negative increments put it on the left. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def midpointResidue (a b : ℝ) : ℤ := ⌊(a + b) / (2 * heightGap)⌋ % 4

theorem midpointResidue_period (a b : ℝ) (n : ℤ) :
    midpointResidue (a + (n : ℝ) * commonPeriod)
      (b + (n : ℝ) * commonPeriod) = midpointResidue a b := by
  have he : (a + (n : ℝ) * commonPeriod + (b + (n : ℝ) * commonPeriod)) /
      (2 * heightGap) = (a + b) / (2 * heightGap) + ((4 * n : ℤ) : ℝ) := by
    unfold commonPeriod
    push_cast
    field_simp [heightGap_pos.ne']
    ring
  unfold midpointResidue
  rw [he, Int.floor_add_intCast]
  omega

theorem midpointResidue_bounds (a b : ℝ) :
    0 ≤ midpointResidue a b ∧ midpointResidue a b < 4 :=
  ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

def nodeWall (U : Window) (c : ℝ) (h : Fld U) : List ℕ → S10.Wall
  | [] => defaultWall
  | i :: s =>
    let a := (nodeState U c h s).2
    let b := (nodeState U c h (i :: s)).2
    ⟨nestingLoopReader U c h (i :: s),
      if a < b then pole else pt (rationalPoint i), midpointResidue a b⟩

def signedNode (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : Option S10.Wall :=
  if s ≠ [] ∧ ActiveNode U c h s then some (nodeWall U c h s) else none

def signedDiskSystem (U : Window) (c : ℝ) (h : Fld U) : WallSystem := fun n =>
  match Encodable.decode₂ (List ℕ) n with
  | none => none
  | some s => signedNode U c h s

theorem signedDiskSystem_encode (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    signedDiskSystem U c h (Encodable.encode s) = signedNode U c h s := by
  simp only [signedDiskSystem, Encodable.decode₂_encode]

theorem occurs_signedDiskSystem (U : Window) (c : ℝ) (h : Fld U) (W : S10.Wall) :
    Occurs (signedDiskSystem U c h) W ↔
      ∃ s : List ℕ, s ≠ [] ∧ ActiveNode U c h s ∧ nodeWall U c h s = W := by
  constructor
  · rintro ⟨n, hn⟩
    unfold signedDiskSystem at hn
    cases hd : Encodable.decode₂ (List ℕ) n with
    | none => simp only [hd] at hn; cases hn
    | some s =>
      simp only [hd] at hn
      unfold signedNode at hn
      split_ifs at hn with hs
      · exact ⟨s, hs.1, hs.2, Option.some.inj hn⟩
  · rintro ⟨s, hn, ha, rfl⟩
    exact ⟨Encodable.encode s, by rw [signedDiskSystem_encode, signedNode, if_pos ⟨hn, ha⟩]⟩

theorem signedDiskSystem_slot (U : Window) (c : ℝ) (h : Fld U)
    (n : ℕ) (W : S10.Wall) :
    signedDiskSystem U c h n = some W ↔
      ∃ s : List ℕ, Encodable.encode s = n ∧ s ≠ [] ∧
        ActiveNode U c h s ∧ nodeWall U c h s = W := by
  constructor
  · intro hn
    unfold signedDiskSystem at hn
    cases hd : Encodable.decode₂ (List ℕ) n with
    | none => simp only [hd] at hn; cases hn
    | some s =>
      simp only [hd] at hn
      unfold signedNode at hn
      split_ifs at hn with hs
      exact ⟨s, Encodable.decode₂_eq_some.1 hd, hs.1, hs.2, Option.some.inj hn⟩
  · rintro ⟨s, rfl, hn, ha, rfl⟩
    rw [signedDiskSystem_encode, signedNode, if_pos ⟨hn, ha⟩]

theorem nodeWall_loop (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ)
    (hs : s ≠ []) : (nodeWall U c h s).loop = nestingLoopReader U c h s := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons i s => rfl

theorem nodeWall_level_bounds (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ)
    (hs : s ≠ []) :
    0 ≤ (nodeWall U c h s).level ∧ (nodeWall U c h s).level < 4 := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons i s => exact midpointResidue_bounds _ _

theorem measurable_nodeWall (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => nodeWall U p.1 p.2 s) := by
  cases s with
  | nil => exact measurable_const
  | cons i s =>
    have ha := (measurable_nodeState hF U s).snd
    have hb := (measurable_nodeState hF U (i :: s)).snd
    apply measurable_comap_iff.mpr
    exact (measurable_nestingLoopReader hF hU (i :: s)).prodMk
      ((measurable_const.ite (measurableSet_lt ha hb) measurable_const).prodMk
        ((measurable_of_countable (fun n : ℤ => n % 4)).comp
          (((ha.add hb).div_const (2 * heightGap)).floor)))

theorem measurable_someWall : Measurable (some : S10.Wall → Option S10.Wall) := by
  refine measurable_generateFrom fun A hA => ?_
  rcases hA with rfl | ⟨B, hB, rfl⟩
  · have he : (some : S10.Wall → Option S10.Wall) ⁻¹' {none} = ∅ := by
      ext W
      simp
    rw [he]
    exact MeasurableSet.empty
  · rwa [(Option.some_injective S10.Wall).preimage_image]

theorem measurable_signedNode (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => signedNode U p.1 p.2 s) :=
  (measurable_someWall.comp (measurable_nodeWall hF hU s)).ite
    ((MeasurableSet.const _).inter (measurableSet_activeNode hF U s)) measurable_const

theorem measurable_signedDiskSystem (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) :
    Measurable (fun p : ℝ × Fld U => signedDiskSystem U p.1 p.2) := by
  apply measurable_pi_iff.2
  intro n
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => simpa only [signedDiskSystem, hd] using
      (measurable_const : Measurable (fun _ : ℝ × Fld U => (none : Option S10.Wall)))
  | some s => simpa only [signedDiskSystem, hd] using measurable_signedNode hF hU s

theorem nodeWall_append (U : Window) (c : ℝ) (h : Fld U)
    {s : List ℕ} (hs : s ≠ []) (t : List ℕ) :
    nodeWall U c h (s ++ t) =
      nodeWall (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons i s =>
    simp only [nodeWall, List.cons_append]
    rw [show i :: (s ++ t) = (i :: s) ++ t from rfl,
      nestingLoopReader_append, nodeState_append, nodeState_append]

theorem nodeWall_period {U : Window} {c : ℝ} {h : Fld U} (n : ℤ)
    (hh : ∀ s, ActiveNode U c h s →
      HeightCompatible ((n : ℝ) * commonPeriod) (nodeState U c h s).1
        (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h))
    (s : List ℕ) (hs : ActiveNode U c h s) :
    nodeWall U (c + (n : ℝ) * commonPeriod)
      (fieldHeightEquiv U ((n : ℝ) * commonPeriod) h) s = nodeWall U c h s := by
  cases s with
  | nil => rfl
  | cons i s =>
    have hp := (heightCompatible_tree hh s).2 hs.1
    have hc := (heightCompatible_tree hh (i :: s)).2 hs
    simp only [nodeWall, nestingLoopReader, hp, hc, add_lt_add_iff_right,
      midpointResidue_period]

theorem signedDiskSystem_period {U : Window} {c : ℝ} {h : Fld U} (n : ℤ)
    (hh : ∀ s, ActiveNode U c h s →
      HeightCompatible ((n : ℝ) * commonPeriod) (nodeState U c h s).1
        (nodeState U c h s).2 (restrictField (nodeState U c h s).1 h)) :
    signedDiskSystem U (c + (n : ℝ) * commonPeriod)
      (fieldHeightEquiv U ((n : ℝ) * commonPeriod) h) = signedDiskSystem U c h := by
  funext j
  unfold signedDiskSystem
  cases hd : Encodable.decode₂ (List ℕ) j with
  | none => rfl
  | some s =>
    simp only [signedNode, (heightCompatible_tree hh s).1]
    split_ifs with hs
    · rw [nodeWall_period n hh s hs.2]
    · rfl

theorem ae_signedDiskSystem_periods (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n : ℤ,
      signedDiskSystem U (c + (n : ℝ) * commonPeriod)
        (fieldHeightEquiv U ((n : ℝ) * commonPeriod) h) = signedDiskSystem U c h := by
  apply ae_all_iff.2
  intro n
  exact (s43_ae_node_heightCompatible hF hU c ((n : ℝ) * commonPeriod)).mono
    fun h hh => signedDiskSystem_period n hh

end CriticalFK.P203
