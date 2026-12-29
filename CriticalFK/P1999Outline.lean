import CriticalFK.P1999Law
import CriticalFK.P651Finite
import CriticalFK.P1999Small
import CriticalFK.P1948Plan

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P1948 P526 P1768

/-- the same caller, the same answers -/
def Answers : Prop := ∀ (k : ℕ) (x y : FiniteSample k) (π : Equiv.Perm (Dart (ST4.size k)))
  (h : Carries π (representative x.1.1) (representative y.1.1)) (c : FanCaller (representative x.1.1)) (d : FanCaller (representative y.1.1)),
  Same x y h c d → ∀ T, reading x c T = reading y d T

/-- two caps of one disk -/
def CapStep : Prop := ∀ (p : ℕ) (_ : 0 < p) (E : Disk p) (n : ℕ) (x y : ST1.Sample (ST4.size n)) (a b : Flag (ST4.size n))
  (e : TutteSide (representative x.1) ≃ RingDart E pointDisk) (e' : TutteSide (representative y.1) ≃ RingDart E pointDisk),
  let J : JoinedDisk p E := ⟨n,x,a,e⟩
  let K : JoinedDisk p E := ⟨n,y,b,e'⟩
  J.Exact → K.Exact → ∃ (π : Equiv.Perm (Dart (ST4.size n))) (h : Carries π (representative x.1) (representative y.1)) (f : SeedKey → SeedKey),
    Function.Injective f ∧ f (1,K.interior.key,0) = (1,J.interior.key,0) ∧ ∀ s : Seeds,
      Same (x,s) (y,s ∘ f) h (capCaller J s) (capCaller K (s ∘ f)) ∧ ∀ P unit, capTurned J s P unit = capTurned K (s ∘ f) P unit

/-- Two caps of one disk show the same, up to a change of the names of the seeds. -/
theorem cap_step (hA : Answers) (hC : CapStep) {p : ℕ} (hp : 0 < p) {E : Disk p} (J K : JoinedDisk p E) (hJ : J.Exact) (hK : K.Exact) :
    ∃ f : SeedKey → SeedKey, Function.Injective f ∧ (∀ s, capSlot K (s ∘ f) = capSlot J s) ∧ ∀ (s : Seeds) (P unit : ℝ) (T : (ℕ → ℝ) × (ℕ → ℝ)),
      (capTurned J s P unit,reading (J.sample,s) (capCaller J s) T) = (capTurned K (s ∘ f) P unit,reading (K.sample,s ∘ f) (capCaller K (s ∘ f)) T) := by
  have hn := same_index J K
  obtain ⟨n,x,a,e⟩ := J
  obtain ⟨m,y,b,e'⟩ := K
  obtain rfl : n = m := hn
  obtain ⟨π,h,f,h1,h2,h3⟩ := hC p hp E n x y a b e e' hJ hK
  refine ⟨f,h1,fun s => ?_,fun s P unit T => ?_⟩
  · unfold capSlot sourceSeed
    rw [Function.comp_apply, h2]
  · exact Prod.ext ((h3 s).2 P unit) (hA n (x,s) (y,s ∘ f) π h _ _ (h3 s).1 T)

end CriticalFK.P1999
