import CriticalFK.P2085Twin
import CriticalFK.P2081Circle

/-! P2216, part 1: an arc of a rim by length (`arc_form`): it is closed, its length is the difference of the fractions times the total, and off two points it is, near each of its points, the whole curve. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2216
open S11 S04 P223
open P2085 (lng lng_atom)
open P91 (cdf circleFrom_mem)
open P1480 (turnTo)

variable {q : QuantumChart} {D : Window}

theorem circle_cB {w : ℂ} (h : w ∈ boundaryCircle) : w ∈ cB := mem_cB.2 (le_of_eq h)

/-- An arc by length, in one of the two directions, is an arc by angle. -/
theorem arc_angle {ν : Measure ℂ} {s : ℝ} {x : ℂ} (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) (l : Bool) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u < w) (h2 : w ≤ 1) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ (fun T => boundaryLabel ν x (turnTo l T)) '' Icc u w = circleFrom x '' Icc α β ∧ (ν (circleFrom x '' Icc α β)).toReal = (w - u) * s := by
  have key : ∀ {u w : ℝ}, 0 ≤ u → u < w → w ≤ 1 → ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ boundaryLabel ν x '' Icc u w = circleFrom x '' Icc α β ∧
      (ν (circleFrom x '' Icc α β)).toReal = (w - u) * s := by
    intro u w h0 h1 h2
    obtain ⟨α, hα, rfl⟩ := P91.cdf_surj hs H hx (t := u) ⟨h0, h1.le.trans h2⟩
    obtain ⟨β, hβ, rfl⟩ := P91.cdf_surj hs H hx (t := w) ⟨h0.trans h1.le, h2⟩
    have hab := ((P91.cdf_strict hs H hx).lt_iff_lt hα hβ).1 h1
    refine ⟨α, β, hα.1, hab, hβ.2, P2081.label_image hs H hx hα hβ, ?_⟩
    have e : ν (circleFrom x '' Icc α β) = ν (circleFrom x '' Ico α β) := by
      refine le_antisymm ?_ (measure_mono (image_mono Ico_subset_Icc_self))
      rw [← Ico_union_right hab.le, image_union, image_singleton]
      exact (measure_union_le _ _).trans (by rw [H.2.2.1, add_zero])
    rw [e, P2081.arc_length hs H hx hα.1 hab.le hβ.2]; ring
  cases l with
  | false => simpa only [turnTo, Bool.false_eq_true, ite_false] using key h0 h1 h2
  | true =>
    obtain ⟨α, β, a1, a2, a3, a4, a5⟩ := key (u := 1 - w) (w := 1 - u) (by linarith) (by linarith) (by linarith)
    refine ⟨α, β, a1, a2, a3, ?_, by rw [a5]; ring⟩
    rw [← a4, ← image_const_sub_Icc, image_image]
    simp only [turnTo, ite_true]

/-- What is used of an arc J of the curve C with the length m: total t. -/
structure Arc (m : Measure Sph) (C J : Set Sph) (t : ℝ) : Prop where
  closed : IsClosed J
  sub : J ⊆ C
  length : (m J).toReal = t
  ends : ∃ E : Set Sph, E.Finite ∧ ∀ y ∈ J \ E, ∃ G : Set Sph, IsOpen G ∧ y ∈ G ∧ C ∩ G ⊆ J

theorem arc_form (h : Fits q D) (g : GoodDisk q.disk) {p : ℂ} (hp : p ∈ boundaryCircle) (l : Bool) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u < w) (h2 : w ≤ 1) :
    Arc (lng q) (q.embed '' boundaryCircle) ((fun T => q.embed (boundaryLabel (q.disk.2.2 : Measure ℂ) p (turnTo l T))) '' Icc u w)
      ((w - u) * ((q.disk.2.2 : Measure ℂ) univ).toReal) := by
  obtain ⟨s, hs, H⟩ := g.circle
  obtain ⟨α, β, a0, a1, a2, a3, a4⟩ := arc_angle hs H hp l h0 h1 h2
  have e : (fun T => q.embed (boundaryLabel (q.disk.2.2 : Measure ℂ) p (turnTo l T))) '' Icc u w = q.embed '' (circleFrom p '' Icc α β) := by rw [← a3, image_image]
  have cc : Continuous (circleFrom p) := P91.continuous_circleFrom p
  have hsub : circleFrom p '' Icc α β ⊆ boundaryCircle := by rintro _ ⟨v, -, rfl⟩; exact circleFrom_mem hp v
  have hcl : ∀ c d : ℝ, IsClosed (q.embed '' (circleFrom p '' Icc c d)) := fun c d => ((isCompact_Icc.image cc).image q.continuous_embed).isClosed
  rw [e]
  refine ⟨hcl _ _, image_mono hsub, ?_, {q.embed (circleFrom p α), q.embed (circleFrom p β)}, (finite_singleton _).insert _, ?_⟩
  · rw [H.2.1, ENNReal.toReal_ofReal hs.le, ← a4, lng, Measure.map_apply q.continuous_embed.measurable (hcl _ _).measurableSet]
    congr 1
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 H.1] with x hx
    have hx : x ∈ boundaryCircle := not_not.1 hx
    refine propext ⟨?_, fun k => mem_image_of_mem _ k⟩
    rintro ⟨y, hy, ey⟩
    exact h.2 (circle_cB (hsub hy)) (circle_cB hx) ey ▸ hy
  · rintro _ ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hn⟩
    have n1 : v ≠ α := fun k => hn (.inl (by rw [k]))
    have n2 : v ≠ β := fun k => hn (.inr (by rw [k]; rfl))
    have v1 := lt_of_le_of_ne hv.1 n1.symm
    have v2 := lt_of_le_of_ne hv.2 n2
    refine ⟨(q.embed '' (circleFrom p '' Icc β (α + 1)))ᶜ, (hcl _ _).isOpen_compl, ?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, ey⟩
      obtain ⟨m, hm⟩ := P2081.from_eq hp (h.2 (circle_cB (circleFrom_mem hp y)) (circle_cB (circleFrom_mem hp v)) ey)
      have m1 : (0 : ℝ) < m := by linarith [hy.1]
      have m2 : (m : ℝ) < 1 := by linarith [hy.2]
      have m3 : 0 < m := by exact_mod_cast m1
      have m4 : m < 1 := by exact_mod_cast m2
      omega
    · rintro _ ⟨⟨c, hc, rfl⟩, hG⟩
      refine mem_image_of_mem _ ?_
      by_contra hno
      have t0 := P91.turn_mem p c
      have t1 := P91.circleFrom_turn hp hc
      rcases lt_or_ge (turn p c) α with k | k
      · refine hG ⟨c, ⟨turn p c + (1 : ℤ), ⟨by push_cast; linarith [t0.1], by push_cast; linarith⟩, by rw [P2081.from_int, t1]⟩, rfl⟩
      · rcases le_or_gt (turn p c) β with k' | k'
        · exact hno ⟨_, ⟨k, k'⟩, t1⟩
        · exact hG ⟨c, ⟨turn p c, ⟨k'.le, by linarith [t0.2]⟩, t1⟩, rfl⟩

end CriticalFK.P2216
#print axioms CriticalFK.P2216.arc_form
