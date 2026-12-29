import CriticalFK.P201Core
import CriticalFK.P38SubtreeReadout
import CriticalFK.P38CellTransfer
import CriticalFK.S43Statements

/-! Every finite generation of the actual full-layer construction is a
revealed local set. This is an iteration of P201's filling theorem on the
original field sample space; it does not posit a new family of fields. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def generationLayer (U : Window) (c : ℝ) : ℕ → Fld U → Layer
  | 0 => rootLayer U c
  | n + 1 => P201.fillA U univ (P201.HH (2 * heightGap) (2 * heightGap))
      (generationLayer U c n)

def generationBound (c : ℝ) (n : ℕ) : ℝ :=
  |c| + (n + 1 : ℕ) * (2 * heightGap)

theorem generationBound_nonneg (c : ℝ) (n : ℕ) : 0 ≤ generationBound c n := by
  have hg := P201.gap_pos
  unfold generationBound
  positivity

theorem generationBound_succ (c : ℝ) (n : ℕ) :
    generationBound c (n + 1) = generationBound c n + 2 * heightGap := by
  unfold generationBound
  push_cast
  ring

theorem generationLayer_reveals (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) :
    P201.IsRev U (gffLaw U (fun _ => c))
      (Icc (-generationBound c n) (generationBound c n)) (generationLayer U c n) := by
  letI := P201.gff_prob hU.2 c
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  induction n with
  | zero =>
    apply (P201.tv_rev hU.2 (rootLayer_map hF.1 hU c)).mono
    intro s hs
    have hc := abs_le.1 (le_refl |c|)
    rcases hs with rfl | rfl
    · change -(|c| + (0 + 1 : ℕ) * (2 * heightGap)) ≤ c - 2 * heightGap ∧
        c - 2 * heightGap ≤ |c| + (0 + 1 : ℕ) * (2 * heightGap)
      norm_num
      constructor <;> linarith
    · change -(|c| + (0 + 1 : ℕ) * (2 * heightGap)) ≤ c + 2 * heightGap ∧
        c + 2 * heightGap ≤ |c| + (0 + 1 : ℕ) * (2 * heightGap)
      norm_num
      constructor <;> linarith
  | succ n ih =>
    have hB := generationBound_nonneg c (n + 1)
    have hstep := P201.fill (B := generationBound c (n + 1)) hU.2 hB
      (fun s (hs : s ∈ Icc (-generationBound c n) (generationBound c n)) =>
        (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith))
      measurableSet_Icc MeasurableSet.univ
      (P201.filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith)) ih
      (fun s hs _ => by
        rw [generationBound_succ]
        obtain ⟨hl, hr⟩ := hs
        constructor <;> rw [abs_le] <;> constructor <;> linarith)
    apply hstep.mono
    rintro s (⟨_, hs⟩ | ⟨t, ht, _, rfl | rfl⟩)
    · exact (hs (mem_univ s)).elim
    · rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := ht
      constructor <;> linarith
    · rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := ht
      constructor <;> linarith

theorem ae_generation_filling_regular (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n : ℕ,
      P201.GR U univ (P201.recA U univ
        (P201.HH (2 * heightGap) (2 * heightGap)) (generationLayer U c n) h) := by
  letI := P201.gff_prob hU.2 c
  apply ae_all_iff.2
  intro n
  have hr := generationLayer_reveals hF hU c n
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hf := P201.ae_cellGood hU.2 (generationBound_nonneg c n)
    (fun s hs => abs_le.2 hs) measurableSet_Icc MeasurableSet.univ
    (P201.filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith)) hr
  filter_upwards [hr.reg, hf] with h hh hk
  exact ⟨hh, fun i hi hs => (hk i ⟨hi, hs⟩).1⟩

end CriticalFK.P203
