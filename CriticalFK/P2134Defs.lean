import CriticalFK.P2123Ring
import CriticalFK.P1648Born
import CriticalFK.P1683

/-! P2134: late stages at which nothing listed comes right after a designated ring. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2134
open S08 I01 S03 P873 P872 P865 P1514

/-- Right after a designated ring step there is no other designated jump, no birth of a named caller and no mark. -/
structure Loose (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  jump : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → isRing r = true → ∀ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' → r'.isJump = true → r'.address = r.address →
    firstAt x P m q i' ≠ firstAt x P m q i + 1
  birth : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → isRing r = true → ∀ s, Occurs q (child r.address s) → birthStep x r.address s ≠ firstAt x P m q i + 1
  mark : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → isRing r = true → ∀ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' → ∀ (lo hi : ℚ) (k : ℕ), MosaicTime.mark lo hi k ∈ r'.times → lo < hi →
    0 ≤ mosaicTime m (MosaicTime.mark lo hi k) → ⌊F05.peelingTime P * mosaicTime m (MosaicTime.mark lo hi k)⌋₊ ≠ firstAt x P m q i + 1

end CriticalFK.P2134
