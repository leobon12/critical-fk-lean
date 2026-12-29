import CriticalFK.P1291Resume
import CriticalFK.P1345Cov
import CriticalFK.P1597Main
import CriticalFK.P865Affine
import CriticalFK.P1598Weights

/-! P1598: one caller as a chain of perimeters, and what its code reads. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- Perimeter after a step. -/
def nx (s : ℕ) (z : Item) : ℕ := match z.1 with
  | .bridge _ j => s - (j + 2)
  | .face _ runs => s + runs.length - 2

/-- The step is possible at perimeter s. -/
def Fit (s : ℕ) (z : Item) : Prop := match z.1 with
  | .bridge _ j => j + 4 ≤ s
  | .face _ runs => 0 < runs.length ∧ 2 ≤ s + runs.length

variable {x : PalmSample} {a : S12.Address}

def perim (x : PalmSample) (a : S12.Address) (l : ℕ) : ℕ :=
  ((mosaicState x a l).map (·.disk.filling.1)).getD 0

theorem perim_eq {l : ℕ} {z} (h : mosaicState x a l = some z) : perim x a l = z.disk.filling.1 := by
  simp [perim, h]

theorem length_fit {b b' : S08.SideLengths} {st : F14.Step} {D : S08.Filling} (h : S08.lengthStep b st = some b') :
    Fit b.perimeter (st, D) ∧ b'.perimeter = nx b.perimeter (st, D) := by
  cases st with
  | bridge s j =>
    simp only [S08.lengthStep] at h
    split_ifs at h with h1
    cases h
    have h2 := P160.get_perimeter b s
    rw [P160.set_perimeter]
    simp only [Fit, nx]
    omega
  | face s runs =>
    simp only [S08.lengthStep] at h
    split_ifs at h with h1
    cases h
    have h2 := P160.get_perimeter b s
    rw [P160.set_perimeter]
    simp only [Fit, nx]
    omega

theorem trace_step {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) (D : S08.Filling) :
    Fit (perim x a l) (e.step, D) ∧ perim x a (l+1) = nx (perim x a l) (e.step, D) ∧
      e.step.child = e.child.filling.1 := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨z, hz, hv, -, -, hz'⟩ := P872.step_data hc he
  obtain ⟨h1, h2, -, h3, -⟩ := hv
  rw [perim_eq hz, perim_eq hz', P656.valid_perimeter h1, P656.valid_perimeter h2]
  refine ⟨(length_fit h3).1, (length_fit h3).2, ?_⟩
  have h4 := P865.child_size he
  cases hs : e.step with
  | bridge s j => exact h4.1 s j hs
  | face s runs => exact h4.2 s runs hs

/-- Rooting at the slot 0 changes nothing. -/
theorem reroot_zero {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (h : 0 < D.filling.1) :
    (D.rerootAt 0).filling = D.filling := by
  obtain ⟨E, r, h1, h2⟩ := P1291.rerootAt_root D h
  rw [h1]
  have h3 : P480.Rer 0 D.filling D.filling :=
    ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by
      simp [Nat.mod_eq_of_lt hm]⟩
  exact P480.Rer.left_unique (⟨r, h2⟩ : P480.Rer 0 E D.filling) h3

theorem frame_active (b : List ℕ) (hb : 0 < b.length) (t : ℕ) : (S08.SlotFrame.active (frameAt b 0 t)) = b[0]?.getD 0 := by
  unfold frameAt
  dsimp only
  have h1 : t % b.length < b.length := Nat.mod_lt _ hb
  rw [List.getElem?_rotate (Nat.mod_lt _ hb)]
  congr 2
  rcases Nat.eq_zero_or_pos (t % b.length) with h | h
  · simp [h]
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : b.length - t % b.length < b.length),
      show b.length - t % b.length + t % b.length = b.length by omega, Nat.mod_self]

/-- A caller which is not fresh starts at the root of its disk. -/
theorem start_pointed {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x a = some c)
    (hf : c.fresh = false) (hp : 0 < c.disk.filling.1) {z} (hz : mosaicState x a 0 = some z) :
    z.pointedDisk.filling = c.disk.filling := by
  have hs := P1345.source_old a hc hf
  simp only [mosaicState, hc, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at hz
  subst hz
  have hb : 0 < c.disk.boundary.length := by rw [P656.boundary_length]; exact hp
  unfold PeelState.pointedDisk
  dsimp only
  rw [hs, frame_active _ hb]
  have h0 : c.disk.boundary.idxOf (c.disk.boundary[0]?.getD 0) = 0 := by
    cases h : c.disk.boundary with
    | nil => simp [h] at hb
    | cons u l => simp
  rw [h0]
  exact reroot_zero _ hp

/-- One entry of the code. -/
def codeItem (E : List ℕ) (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) : Item :=
  (e.step, if l ∈ E then ⟨0,S03.pointDisk⟩ else e.child.filling)

variable {c : FanCaller (ST1.representative x.2.1.1.1)} {L : ℕ} {E : List ℕ} {s t : Bool}

theorem code_size (hc : mosaicCaller x a = some c) : (codeOf x.2.1 c L E s t).size = perim x a 0 := by
  simp [codeOf, perim, mosaicState, hc]

theorem code_length (hc : mosaicCaller x a = some c) :
    (codeOf x.2.1 c L E s t).steps.length = min L (mosaicTrace x a).length := by
  simp [codeOf, mosaicTrace, hc]

theorem code_steps (hc : mosaicCaller x a = some c) (l : ℕ) :
    (codeOf x.2.1 c L E s t).steps[l]? = if l < L then ((mosaicTrace x a)[l]?).map (codeItem E l) else none := by
  simp only [codeOf, mosaicTrace, hc, Option.map_some, Option.getD_some, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_take]
  split_ifs with h
  · cases (callerTrace x.2.1 c)[l]? <;> simp [codeItem]
  · simp

theorem code_rest (hc : mosaicCaller x a = some c) :
    (codeOf x.2.1 c L E s t).rest =
      if min L (mosaicTrace x a).length = 0 then c.disk.filling else
        ((mosaicState x a (min L (mosaicTrace x a).length)).map (·.pointedDisk.filling)).getD c.disk.filling := by
  have ht : mosaicTrace x a = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [ht]
  simp only [codeOf, List.getLast?_eq_getElem?, List.length_take]
  by_cases h : min L (callerTrace x.2.1 c).length = 0
  · rw [ite_eq_left h]
    have h0 : (callerTrace x.2.1 c).take L = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [List.length_take]; exact h
    simp [h0]
  · rw [ite_eq_right h]
    simp only [mosaicState, hc, Option.bind_eq_bind, Option.bind_some, ite_eq_right h, List.getElem?_take]
    rw [ite_eq_left (by omega)]
    cases (callerTrace x.2.1 c)[min L (callerTrace x.2.1 c).length - 1]? <;> simp

theorem state_exists (hc : mosaicCaller x a = some c) {l : ℕ} (hl : l ≤ (mosaicTrace x a).length) :
    ∃ z, mosaicState x a l = some z := by
  rcases Nat.eq_zero_or_pos l with rfl | h
  · simp [mosaicState, hc]
  · have : l - 1 < (mosaicTrace x a).length := by omega
    obtain ⟨z, -, -, -, -, hz⟩ := P872.step_data hc (List.getElem?_eq_getElem this)
    rw [Nat.sub_add_cancel h] at hz
    exact ⟨_, hz⟩

theorem rest_size (hc : mosaicCaller x a = some c) :
    (codeOf x.2.1 c L E s t).rest.1 = perim x a (min L (mosaicTrace x a).length) := by
  rw [code_rest hc]
  split_ifs with h
  · rw [h]; simp [perim, mosaicState, hc]
  · obtain ⟨z, hz⟩ := state_exists hc (min_le_right L _)
    rw [perim_eq hz, hz]
    simp only [Option.map_some, Option.getD_some, PeelState.pointedDisk, EmbeddedDisk.rerootAt]
    split_ifs <;> rfl

end CriticalFK.P1598
