import CriticalFK.S48StatementsSphere
import CriticalFK.P114Shift

/-! P495: boundary orientation uniformly over a moving root. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P495
open S48 S09 ST3

theorem ringFlag_lt {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2}
    {i : ℕ} {s : Bool} {t} (h : ringFlag J i s = some t) : i < D.1 := by
  by_contra hn
  simp [ringFlag, hn] at h

theorem finite_positive_bound {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) : ∃ ε > 0, ∀ x ∈ S, ε ≤ f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ε, hε, he⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min ε (f a), lt_min hε (hf a (Finset.mem_insert_self a S)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (he x hx)

/-- Compactness upgrades the pointwise orientation threshold to a family of labels. -/
theorem boundaryOrientation_compact (hO : CriticalFK.S48.BoundaryOrientation)
    {T : Type*} [TopologicalSpace T] [CompactSpace T] (y : T → LoopDisk)
    (hy : ∀ t, RegularDisk (y t))
    (hc : Continuous (fun p : T × I => (OnePoint.some ((y p.1).label p.2) : Sphere))) :
    ∃ ε > 0, ∃ K : ℕ, ∀ t (D : S08.Filling) (F : Frame D), K ≤ D.1 →
      BoundaryNear ε F (y t) → PositivePlacement (capSample F.cap) F.place := by
  choose δ hδ K hK using fun t => hO (y t) (hy t)
  let U : T → Set T := fun t => {u | ∀ r : I,
    dist (OnePoint.some ((y u).label r) : Sphere) (OnePoint.some ((y t).label r)) < δ t / 2}
  have hU (t : T) : U t ∈ 𝓝 t := by
    have h : ∀ᶠ u in 𝓝 t, ∀ r ∈ (univ : Set I),
        dist (OnePoint.some ((y u).label r) : Sphere) (OnePoint.some ((y t).label r)) < δ t / 2 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro r _
      have hct : Continuous (fun p : T × I =>
          (OnePoint.some ((y t).label p.2) : Sphere)) :=
        hc.comp (continuous_const.prodMk continuous_snd)
      exact (hc.continuousAt.dist hct.continuousAt).eventually_lt continuousAt_const
        (by simpa using half_pos (hδ t))
    exact h.mono fun u hu r => hu r (mem_univ r)
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover U fun t _ => hU t
  obtain ⟨ε, hε, he⟩ := finite_positive_bound S (fun t => δ t / 2)
    (fun t _ => half_pos (hδ t))
  refine ⟨ε, hε, S.sup K, fun t D F hsize hn => ?_⟩
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.1 (hS (mem_univ t))
  apply hK u D F ((Finset.le_sup hu).trans hsize)
  intro i s a ha p hp
  have hi : i < D.1 := ringFlag_lt ha
  have hk : (0 : ℝ) < D.1 := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hir : (i : ℝ) / D.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hk.le, (div_le_one hk).2 (by exact_mod_cast hi.le)⟩
  have h₁ := hn i s a ha p hp
  have h₂ := htu ⟨(i : ℝ) / D.1, hir⟩
  have h₃ := dist_triangle (F.place (spot F.cap a p))
    (OnePoint.some ((y t).label ((i : ℝ) / D.1)))
    (OnePoint.some ((y u).label ((i : ℝ) / D.1)))
  have hεu := he u hu
  dsimp only at h₂
  linarith

/-- Re-rooting changes neither the field nor the loop collection. -/
def rerootDisk (y : LoopDisk) (t : ℝ) : LoopDisk := ((y.1.1, y.label t), y.2)

theorem rerootDisk_regular {y : LoopDisk} (hy : RegularDisk y) (t : ℝ) :
    RegularDisk (rerootDisk y t) :=
  ⟨mem_sphere_zero_iff_norm.2
    (P91.label_mem y.length (mem_sphere_zero_iff_norm.1 hy.1) t), hy.2⟩

theorem rerootDisk_label {y : LoopDisk} (hy : RegularDisk y) (t u : ℝ) :
    (rerootDisk y t).label u = y.label (t + u) :=
  P114.label_add zero_lt_one hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1) t u

theorem rerootDisk_fract (y : LoopDisk) (t : ℝ) : rerootDisk y (Int.fract t) = rerootDisk y t := by
  unfold rerootDisk LoopDisk.label
  rw [P91.label_fract]

theorem boundaryOrientation_roots (hO : CriticalFK.S48.BoundaryOrientation)
    {y : LoopDisk} (hy : RegularDisk y) :
    ∃ ε > 0, ∃ K : ℕ, ∀ t (D : S08.Filling) (F : Frame D), K ≤ D.1 →
      BoundaryNear ε F (rerootDisk y t) → PositivePlacement (capSample F.cap) F.place := by
  have hc : Continuous (fun p : I × I =>
      (OnePoint.some ((rerootDisk y p.1).label p.2) : Sphere)) := by
    simp_rw [rerootDisk_label hy]
    exact OnePoint.continuous_coe.comp ((P91.label_cont zero_lt_one hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1)).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨ε, hε, K, hK⟩ := boundaryOrientation_compact hO (fun t : I => rerootDisk y t)
    (fun t => rerootDisk_regular hy t) hc
  refine ⟨ε, hε, K, fun t D F hk hn => ?_⟩
  apply hK ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ D F hk
  simpa only [rerootDisk_fract] using hn

#print axioms boundaryOrientation_roots
end CriticalFK.P495
