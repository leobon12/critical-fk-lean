import CriticalFK.P70InverseEncoding

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem coloring_unique {m : ℕ+} (T : Decorated m) {c d : Dart m → Bool}
    (hc : IsColoring T c) (hd : IsColoring T d) (hr : c (root m) = d (root m)) : c = d := by
  have hs : ∀ a, (c (edgeFlip m a) = d (edgeFlip m a)) ↔ c a = d a := by
    intro a
    rw [coloring_flip hc, coloring_flip hd]
    by_cases ha : a.1 ∈ T.2 <;> simp [ha]
  have hv : ∀ a, (c (T.1.val a) = d (T.1.val a)) ↔ c a = d a := by
    intro a; rw [hc.1, hd.1]
  funext a
  have he := reachable_invariant (clusterGraph T.1.val Finset.univ) (fun a => c a = d a)
    (fun x y hxy => ?_) (T.1.property.1 (root m) a)
  · exact Eq.mp he hr
  · apply propext
    rcases hxy.2 with (hxy | hxy) | (hxy | hxy)
    · rw [← hxy]; exact (hv x).symm
    · rw [← hxy.2]; exact (hs x).symm
    · rw [← hxy]; exact hv y
    · rw [← hxy.2]; exact hs y

theorem OccurrenceEncoding.color {n m : ℕ+} {M : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (a : Dart m) :
    sphereColor T h a = sideColor M (enc.darts a) := by
  have hc : IsColoring T (fun a => sideColor M (enc.darts a)) := by
    constructor
    · intro a; dsimp only; rw [enc.rotation, sideColor_rotate]
    · intro a; dsimp only; rw [enc.flip, sideColor_flip]; exact enc.crossed a
  have he := coloring_unique T (sphereColor_spec T h).1 hc (by
    rw [(sphereColor_spec T h).2.1, enc.root_eq]; rfl)
  exact congrFun he a

#print axioms coloring_unique
end CriticalFK.P70
