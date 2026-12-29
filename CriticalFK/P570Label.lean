import CriticalFK.P570Gain
import CriticalFK.P570Counting

/-! (9.11), p.170: overlap in space gives overlap in time, and the total weight of the outputs of all labels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

theorem actualShell_injective : Function.Injective actualShell := by
  rintro ⟨n, a, b, l⟩ ⟨n', a', b', l'⟩ h
  simp only [actualShell, S15.gridShell, S15.Shell.mk.injEq] at h
  obtain ⟨h1, -, h3, h4⟩ := h
  subst h3 h4
  have hr : (((shellGeometry.gridMesh * (shellGeometry.base : ℝ) ^ (-(n : ℤ)) : ℝ)) : ℂ) ≠ 0 := by
    norm_num [shellGeometry]
  have h2 : (a : ℂ) + (b : ℂ) * Complex.I = (a' : ℂ) + (b' : ℂ) * Complex.I := by
    apply mul_left_cancel₀ hr
    push_cast at h1 ⊢
    exact h1
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  subst hre him
  rfl

/-- At most M codes for each of the n recipes. -/
theorem entry_overlap {M n : ℕ} {cs : Finset S15.GridCode} (al : S15.GridCode → Prop)
    (h : S15.OverlapAtMost shellGeometry M ((cs.filter al).image actualShell)) (S : Finset ℕ)
    (hS : ∀ e ∈ S, e ∈ (cs ×ˢ Finset.range n).image (Encodable.encode (α := VisitEntry)) ∧ al (entryOf e).1)
    (i : ℤ) (hi : ∀ e ∈ S, (actualShell (entryOf e).1).label = i) (z : ℂ) :
    (S.filter (fun e => z ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1))).card ≤ M * n := by
  let T := (cs.filter al).filter (fun c => (actualShell c).label = i ∧
    z ∈ S15.enlargedDisk shellGeometry (actualShell c))
  have hT : T.card ≤ M := by
    refine le_trans (le_of_eq ?_) (h i z)
    rw [← Finset.card_image_of_injective T actualShell_injective]
    congr 1
    ext s
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨c, h1, rfl⟩, h2⟩
    · rintro ⟨⟨c, h1, rfl⟩, h2⟩; exact ⟨c, ⟨h1, h2⟩, rfl⟩
  calc _ ≤ (T ×ˢ Finset.range n).card := by
        refine Finset.card_le_card_of_injOn entryOf (fun e he => ?_) (fun e he e' he' hee => ?_)
        · obtain ⟨he, hz⟩ := Finset.mem_filter.1 he
          obtain ⟨h1, h2⟩ := hS e he
          have hl := hi e he
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
          rw [entryOf_encode] at h2 hz hl ⊢
          obtain ⟨p1, p2⟩ := Finset.mem_product.1 hp
          exact Finset.mem_coe.2 (Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨p1, h2⟩, hl, hz⟩, p2⟩)
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hS e (Finset.mem_filter.1 he).1).1
          obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (hS e' (Finset.mem_filter.1 he').1).1
          rw [entryOf_encode, entryOf_encode] at hee
          rw [hee]
    _ ≤ _ := by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_right _ hT

/-- The sum over the labels N..2N, when the weight in one label is at most k. -/
theorem sum_labels {ι : Type*} (S : Finset ι) (label : ι → ℤ) {N : ℕ} (hN : 1 ≤ N) (w : ℤ → ℝ) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ e ∈ S, (N : ℤ) ≤ label e ∧ label e ≤ 2 * N)
    (hw : ∀ i, ((S.filter (fun e => label e = i)).card : ℝ) * w i ≤ k) :
    ∑ e ∈ S, w (label e) ≤ 2 * N * k := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (N : ℤ) (2 * N)) (g := label)
    (fun e he => Finset.mem_Icc.2 (h e he))]
  calc _ ≤ ∑ _i ∈ Finset.Icc (N : ℤ) (2 * N), k := by
        refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hw i)
        rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        refine mul_le_mul_of_nonneg_right ?_ hk
        have : (2 * (N : ℤ) + 1 - N).toNat ≤ 2 * N := by omega
        exact_mod_cast this

end CriticalFK.P570
