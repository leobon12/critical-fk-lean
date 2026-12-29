import CriticalFK.S08StatementsPeeling
import CriticalFK.P160Incidence

/-! L5.10c. No hypothesis. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P160
open S08 S03

theorem vertex_zero {p : ℕ} (hp : p = 0) (D : Disk p) (x y : FillingVertex ⟨p, D⟩) : x = y := by
  rcases D with u | T
  · rfl
  · exact absurd hp T.2.property.1.ne'

theorem ring_incidence {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l)
    (T : ColoredSphere) (root : ST1.Dart T.1) (h : RingAssembly w D E T root) :
    RingIncidence w D E T := by
  obtain ⟨hpos, e, h1, h2, -, -⟩ := h
  let i₀ : Fin (k+l) := ⟨0, hpos⟩
  let s : RingDart D E → ST1.Vertex (ST1.representative T.2.val).1.val :=
    fun x => sphereVertex T (e.symm x)
  have ht : ∀ a, e ((ST1.representative T.2.val).1.val.symm a) = turn w D E (e a) := by
    intro a
    rw [turn, ← h1, ← h2, face_flip]
  have hs : ∀ x, s (turn w D E x) = s x := by
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    simp only [s, ← ht, Equiv.symm_apply_apply]
    exact mk_symm _ _
  obtain ⟨L, hL⟩ := vertex_lift (ST1.representative T.2.val).1.val
    (fun a => originVertex w D E (e a)) (fun a => by rw [ht, originVertex_turn])
  have hLs : ∀ x, L (s x) = originVertex w D E x := by
    intro x
    exact (hL (e.symm x)).trans (by rw [Equiv.apply_symm_apply])
  obtain ⟨i, hi, hi0, hic⟩ := disk_lift D (fun a => s (.inl (.inl a))) (s (.inr (i₀, true)))
    (blue_descent s hs)
  obtain ⟨j, hj, hj0, hjc⟩ := disk_lift E (fun a => s (.inl (.inr a))) (s (.inr (i₀, false)))
    (red_descent s hs)
  have hLi : ∀ v, L (i v) = .inl v := by
    intro v
    rcases hic v with h0 | ⟨a, rfl⟩
    · rw [hi0 h0, hLs]; exact congrArg Sum.inl (vertex_zero h0 D _ _)
    · rw [hi, hLs]; rfl
  have hLj : ∀ v, L (j v) = .inr v := by
    intro v
    rcases hjc v with h0 | ⟨a, rfl⟩
    · rw [hj0 h0, hLs]; exact congrArg Sum.inr (vertex_zero h0 E _ _)
    · rw [hj, hLs]; rfl
  refine ⟨e, h1, h2, ⟨i, fun x y hxy => ?_⟩, ⟨j, fun x y hxy => ?_⟩, hi, hj, ?_, ?_, ?_⟩
  · have := congrArg L hxy
    rw [hLi, hLi] at this; exact Sum.inl.inj this
  · have := congrArg L hxy
    rw [hLj, hLj] at this; exact Sum.inr.inj this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have : L (j y) = L (i x) := congrArg L hy
    rw [hLi, hLj] at this; cases this
  · intro v a hv hn
    have h3 : Sum.inl v = originVertex w D E (e a) :=
      (hLi v).symm.trans ((congrArg L hv).trans (hL a))
    rcases ha : e a with (d | d) | ⟨m, _ | _⟩
    · exact absurd ⟨d, ha⟩ hn
    · rw [ha] at h3; cases h3
    · rw [ha] at h3; cases h3
    · rw [ha] at h3; cases h3; exact boundaryVertex_intrinsic D _
  · intro v a hv hn
    have h3 : Sum.inr v = originVertex w D E (e a) :=
      (hLj v).symm.trans ((congrArg L hv).trans (hL a))
    rcases ha : e a with (d | d) | ⟨m, _ | _⟩
    · rw [ha] at h3; cases h3
    · exact absurd ⟨d, ha⟩ hn
    · rw [ha] at h3; cases h3; exact boundaryVertex_intrinsic E _
    · rw [ha] at h3; cases h3

theorem L5_10c_of : S08.L5_10c := by
  refine ⟨fun A B C e => ⟨?_, ?_, ?_⟩, ?_, fun k l w D E T root h => ring_incidence w D E T root h,
    ⟨()⟩⟩
  · exact fun a b h => Sum.inl.inj (e.injective h)
  · exact fun a b h => Sum.inr.inj (e.injective h)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    cases e.injective hb
  · rintro D E V inside outside h _ ⟨⟨v, rfl⟩, ⟨a, ha⟩⟩
    exact ⟨v, h v a ha.symm, rfl⟩

end CriticalFK.P160
