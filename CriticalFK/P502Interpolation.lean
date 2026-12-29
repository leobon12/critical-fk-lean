import CriticalFK.P502Readout
import CriticalFK.P368Flags
import Mathlib.Topology.LocallyFinite

/-! Continuity of the fixed finite flag-edge interpolation. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P502
open I01

theorem edgeTriangle_continuous : Continuous edgeTriangle := by
  exact ((continuous_const.max (continuous_const.min continuous_id)).prodMk
    continuous_const).subtype_mk _

@[simp] theorem edgeTriangle_zero : edgeTriangle 0 = ST1.triangleCorner 0 := by
  apply Subtype.ext
  norm_num [edgeTriangle, ST1.triangleCorner]

@[simp] theorem edgeTriangle_one : edgeTriangle 1 = ST1.triangleCorner 1 := by
  apply Subtype.ext
  norm_num [edgeTriangle, ST1.triangleCorner]

theorem liftEdge_continuous {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) :
    Continuous (liftEdge c d) := by
  unfold liftEdge
  apply Continuous.if_le
  · exact (P368.inclusion_continuous _ _).comp
      (edgeTriangle_continuous.comp (continuous_const.mul continuous_id))
  · exact (P368.inclusion_continuous _ _).comp
      (edgeTriangle_continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  · exact continuous_id
  · exact continuous_const
  · intro t ht
    rw [ht]
    norm_num
    exact (P368.side _ 0 _ _ (by simp [ST1.barycentric, ST1.triangleCorner])).symm

@[simp] theorem liftEdge_zero {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) :
    liftEdge c d 0 = liftVertex c d := by
  simp [liftEdge, liftVertex, P418.vertexPoint_mk]

@[simp] theorem liftEdge_one {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) :
    liftEdge c d 1 = liftVertex c (flipCode d) := by
  simp only [liftEdge]
  norm_num
  rw [P418.corner_flag]
  obtain ⟨d,b⟩ := d
  cases b <;>
    simp [liftVertex, P418.vertexPoint_mk, ST1.across, ST1.edgeFlip, dartOf, flipCode]

/-- Concatenate finitely many continuous real edge curves with matching endpoints,
using the exact floor selector used by `walkPoint`. -/
theorem continuous_floor_path {X : Type*} [TopologicalSpace X] (N : ℕ) (hN : 0 < N)
    (E : ℕ → ℝ → X) (v : X) (hE : ∀ i, Continuous (E i))
    (hj : ∀ i, i+1 < N → E i 1 = E (i+1) 0) (hend : E (N-1) 1 = v) :
    Continuous (fun u : ℝ => if u ≤ 0 then E 0 0 else if (N:ℝ) ≤ u then v
      else E ⌊u⌋₊ (u-⌊u⌋₊)) := by
  let F : ℝ → X := fun u => if u ≤ 0 then E 0 0 else if (N:ℝ) ≤ u then v
      else E ⌊u⌋₊ (u-⌊u⌋₊)
  have hseg (i : ℕ) (hi : i < N) : EqOn F (fun u => E i (u-i)) (Icc (i:ℝ) (i+1)) := by
    intro u hu
    have hu0 : 0 ≤ u := (Nat.cast_nonneg i).trans hu.1
    by_cases hz : u ≤ 0
    · have he : u = 0 := le_antisymm hz hu0
      have hi0 : i = 0 := by
        exact_mod_cast (show (i:ℝ) = 0 by linarith [hu.1, Nat.cast_nonneg (α := ℝ) i])
      subst u; subst i
      simp [F]
    · by_cases he : u = (i:ℝ)+1
      · subst u
        have hiN : i+1 ≤ N := hi
        by_cases hiN' : i+1 = N
        · have hi' : i = N-1 := by omega
          simp only [F, if_neg hz]
          rw [if_pos (by exact_mod_cast hiN'.ge)]
          simpa [hi'] using hend.symm
        · have hiN'' : i+1 < N := by omega
          have hn : ¬ (N:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (not_le.mpr hiN'')
          simp only [F, if_neg hz, if_neg hn]
          have hf : ⌊(i:ℝ)+1⌋₊ = i+1 := by
            rw [← Nat.cast_add_one, Nat.floor_natCast]
          rw [hf]
          simp only [Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left]
          exact (hj i hiN'').symm
      · have hlt : u < (i:ℝ)+1 := lt_of_le_of_ne hu.2 he
        have hf : ⌊u⌋₊ = i := (Nat.floor_eq_iff hu0).mpr ⟨hu.1, hlt⟩
        have hn : ¬ (N:ℝ) ≤ u := by
          have : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
          linarith
        simp only [F, if_neg hz, if_neg hn, hf]
  have hmiddle : ContinuousOn F (Icc 0 (N:ℝ)) := by
    have hcover : (⋃ i : Fin N, Icc (i.val:ℝ) (i.val+1)) = Icc 0 (N:ℝ) := by
      ext u
      simp only [mem_iUnion, mem_Icc]
      constructor
      · rintro ⟨i, hu1, hu2⟩
        exact ⟨(Nat.cast_nonneg i.val).trans hu1,
          hu2.trans (by exact_mod_cast i.isLt)⟩
      · rintro ⟨hu0, huN⟩
        by_cases h : u = N
        · refine ⟨⟨N-1, by omega⟩, ?_, ?_⟩ <;> rw [h]
          · exact_mod_cast (show N-1 ≤ N by omega)
          · exact_mod_cast (show N ≤ N-1+1 by omega)
        · have hlt : u < N := lt_of_le_of_ne huN h
          have hf : ⌊u⌋₊ < N := (Nat.floor_lt hu0).mpr hlt
          exact ⟨⟨⌊u⌋₊, hf⟩, Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
    rw [← hcover]
    apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
    intro i
    exact ((hE i).comp (continuous_id.sub continuous_const)).continuousOn.congr (hseg i i.isLt)
  have hlo : ContinuousOn F (Iic 0) :=
    (continuous_const : Continuous fun _ : ℝ => E 0 0).continuousOn.congr (by
      intro u hu; exact if_pos hu)
  have hhi : ContinuousOn F (Ici (N:ℝ)) :=
    (continuous_const : Continuous fun _ : ℝ => v).continuousOn.congr (by
    intro u hu
    have : ¬ u ≤ 0 := by
      have hnr : (0:ℝ) < N := by exact_mod_cast hN
      change (N:ℝ) ≤ u at hu
      linarith
    simp [F, this, show (N:ℝ) ≤ u from hu])
  have hall := (hlo.union_of_isClosed hmiddle isClosed_Iic isClosed_Icc).union_of_isClosed
    hhi (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have he : Iic (0:ℝ) ∪ Icc 0 (N:ℝ) ∪ Ici (N:ℝ) = univ := by
    ext u
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases h : u ≤ 0
    · exact Or.inl (Or.inl h)
    · by_cases h' : u ≤ N
      · exact Or.inl (Or.inr ⟨le_of_not_ge h, h'⟩)
      · exact Or.inr (le_of_not_ge h')
  rw [he] at hall
  exact continuousOn_univ.mp hall

theorem liftWalk_continuous {k : ℕ} (x : FiniteSample k) (w : WalkCode)
    (hw : w.Valid x) : Continuous (liftWalk x.1.1 w) := by
  change Continuous (fun t => liftWalk x.1.1 w t)
  by_cases he : w.steps = []
  · simpa [liftWalk, he] using
      (continuous_const : Continuous fun _ : ℝ => liftVertex x.1.1 w.start)
  have hn : 0 < w.steps.length := List.length_pos_iff.mpr he
  have hnr : (0:ℝ) < w.steps.length := by exact_mod_cast hn
  have hjoin (i : ℕ) (hi : i < w.steps.length) :
      liftEdge x.1.1 (w.at i) 1 = liftVertex x.1.1 (w.at (i+1)) := by
    rw [liftEdge_one]
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) (hw.2.2.2 i hi)
  have hp := continuous_floor_path w.steps.length hn
    (fun i => liftEdge x.1.1 (w.at i)) (liftVertex x.1.1 (w.at w.steps.length))
    (fun i => liftEdge_continuous _ _) (fun i hi => by rw [hjoin i (by omega), liftEdge_zero])
    (by simpa [Nat.sub_add_cancel hn] using hjoin (w.steps.length-1) (by omega))
  convert hp.comp (show Continuous (fun t : ℝ => t * (w.steps.length:ℝ)) from
    continuous_id.mul continuous_const) using 1
  funext t
  have h0 : t * (w.steps.length:ℝ) ≤ 0 ↔ t ≤ 0 := by
    simpa only [zero_mul] using
      (show t * (w.steps.length:ℝ) ≤ 0 * w.steps.length ↔ t ≤ 0 from
        mul_le_mul_iff_left₀ hnr)
  have h1 : (w.steps.length:ℝ) ≤ t * w.steps.length ↔ 1 ≤ t := by
    nth_rw 1 [← one_mul (w.steps.length:ℝ)]
    exact mul_le_mul_iff_left₀ hnr
  simp only [Function.comp_def, liftWalk, List.isEmpty_iff, he, Bool.false_eq_true,
    if_false, h0, h1]

#print axioms liftWalk_continuous
end CriticalFK.P502
