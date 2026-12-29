import CriticalFK.P366Geometry
import Mathlib.Topology.Connected.LocallyPathConnected

/-! P365: filled hulls of circuits, seen from a far point `P`. Two hulls which
meet are nested, or the circuits meet. No Jordan curve theorem is used. -/
noncomputable section
open Set Metric Topology
namespace CriticalFK.P365

theorem compl_closedBall (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) : IsPreconnected (closedBall c ρ)ᶜ := by
  have hconn : IsConnected ((sphere (0 : ℂ) 1) ×ˢ (Ioi ρ)) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : ℂ × ℝ => c + (p.2 : ℂ) * p.1)
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_fst)).continuousOn
  convert himg.isPreconnected using 1
  ext x
  simp only [mem_compl_iff, mem_closedBall, not_le, mem_image, mem_prod, mem_sphere_zero_iff_norm,
    mem_Ioi, Prod.exists]
  constructor
  · intro hx
    have hpos : 0 < dist x c := lt_of_le_of_lt hρ hx
    refine ⟨(x - c) / (dist x c : ℂ), dist x c, ⟨?_, hx⟩, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
        div_self hpos.ne']
    · have : (dist x c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
      ring
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hs, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact lt_of_lt_of_le ht (le_abs_self t)

theorem frontier_component {X : Set ℂ} (hX : IsClosed X) {p q : ℂ}
    (hq : q ∈ frontier (connectedComponentIn Xᶜ p)) : q ∈ X := by
  by_contra hn
  have ho : IsOpen (connectedComponentIn Xᶜ p) := hX.isOpen_compl.connectedComponentIn
  have ho' : IsOpen (connectedComponentIn Xᶜ q) := hX.isOpen_compl.connectedComponentIn
  rw [ho.frontier_eq] at hq
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hq.1 _ ho' (mem_connectedComponentIn hn)
  have h1 := connectedComponentIn_eq hv1
  have h2 := connectedComponentIn_eq hv2
  exact hq.2 (h2 ▸ h1 ▸ mem_connectedComponentIn hn)

/-- Everything which `X` separates from `P`, together with `X`. -/
def hull (P : ℂ) (X : Set ℂ) : Set ℂ := (connectedComponentIn Xᶜ P)ᶜ

theorem subset_hull (P : ℂ) (X : Set ℂ) : X ⊆ hull P X :=
  fun _ hx h => connectedComponentIn_subset _ _ h hx

theorem hull_sub_of_disjoint {P : ℂ} {X Y : Set ℂ} (hP : P ∉ X)
    (h : Disjoint Y (connectedComponentIn Xᶜ P)) : hull P Y ⊆ hull P X := by
  apply compl_subset_compl.2
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
  · exact mem_connectedComponentIn hP
  · exact fun z hz hzY => (disjoint_left.1 h) hzY hz

/-- Meeting hulls: the sets meet, or one hull contains the other. -/
theorem hull_trichotomy {P : ℂ} {X Y : Set ℂ} (hX : IsClosed X) (hY : IsClosed Y)
    (cX : IsPreconnected X) (cY : IsPreconnected Y) (hPX : P ∉ X) (hPY : P ∉ Y)
    (hm : (hull P X ∩ hull P Y).Nonempty) :
    (X ∩ Y).Nonempty ∨ hull P X ⊆ hull P Y ∨ hull P Y ⊆ hull P X := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hXY : Disjoint X Y := disjoint_iff_inter_eq_empty.2 h0
  have hYU : Y ⊆ connectedComponentIn Xᶜ P := by
    by_contra hn
    apply h2
    apply hull_sub_of_disjoint hPX
    rw [disjoint_left]
    intro z hz hzU
    apply hn
    rw [connectedComponentIn_eq hzU]
    exact cY.subset_connectedComponentIn hz (fun u hu hu' => (disjoint_left.1 hXY) hu' hu)
  have hXU : X ⊆ connectedComponentIn Yᶜ P := by
    by_contra hn
    apply h1
    apply hull_sub_of_disjoint hPY
    rw [disjoint_left]
    intro z hz hzU
    apply hn
    rw [connectedComponentIn_eq hzU]
    exact cX.subset_connectedComponentIn hz (fun u hu hu' => (disjoint_left.1 hXY) hu hu')
  obtain ⟨z, hzX, hzY⟩ := hm
  have zX : z ∉ X := fun h => hzY (hXU h)
  have zY : z ∉ Y := fun h => hzX (hYU h)
  have key : ∀ {A B : Set ℂ}, z ∉ A → z ∉ B → z ∈ hull P A →
      B ⊆ connectedComponentIn Aᶜ P →
      connectedComponentIn Aᶜ z ⊆ connectedComponentIn Bᶜ z := by
    intro A B hA hB hzA hBA
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hA)
    intro u hu huB
    apply hzA
    rw [connectedComponentIn_eq (hBA huB), ← connectedComponentIn_eq hu]
    exact mem_connectedComponentIn hA
  have he : connectedComponentIn Xᶜ z = connectedComponentIn Yᶜ z :=
    (key zX zY hzX hYU).antisymm (key zY zX hzY hXU)
  have hne : (frontier (connectedComponentIn Xᶜ z)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨z, mem_connectedComponentIn zX⟩, fun h => hzX ?_⟩
    have : P ∈ connectedComponentIn Xᶜ z := h ▸ mem_univ P
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn zX
  obtain ⟨q, hq⟩ := hne
  have q1 := frontier_component hX hq
  have q2 := frontier_component hY (he ▸ hq)
  exact (disjoint_left.1 hXY) q1 q2

/-- The hull of a set in a closed disc stays in this disc. -/
theorem hull_sub_ball {P c : ℂ} {X : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hX : X ⊆ closedBall c R) (hP : P ∉ closedBall c R) : hull P X ⊆ closedBall c R := by
  intro z hz
  by_contra hn
  exact hz ((compl_closedBall c hR).subset_connectedComponentIn
    hP (compl_subset_compl.2 hX) hn)

/-- A separating set fills the closed inner disc. -/
theorem ball_sub_hull {P c : ℂ} {X : Set ℂ} {r R : ℝ} (hr : 0 < r) (hX : IsClosed X)
    (hin : ∀ x ∈ X, r < dist x c) (hP : R < dist P c) (hPX : P ∉ X)
    (hsep : ∀ p : C(unitInterval, ℂ), dist (p 0) c < r → R < dist (p 1) c →
      ∃ s, p s ∈ X) : closedBall c r ⊆ hull P X := by
  intro z hz hzU
  have h1 : closedBall c r ⊆ connectedComponentIn Xᶜ P := by
    rw [connectedComponentIn_eq hzU]
    exact (convex_closedBall c r).isPreconnected.subset_connectedComponentIn hz
      fun u hu huX => absurd (hin u huX) (not_lt.2 hu)
  have hc : c ∈ connectedComponentIn Xᶜ P := h1 (mem_closedBall_self hr.le)
  have hPU : P ∈ connectedComponentIn Xᶜ P := mem_connectedComponentIn hPX
  have ho : IsOpen (connectedComponentIn Xᶜ P) := hX.isOpen_compl.connectedComponentIn
  have hpc := (ho.isConnected_iff_isPathConnected).1
    ⟨⟨P, hPU⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨p, hp⟩ := hpc.joinedIn c hc P hPU
  obtain ⟨s, hs⟩ := hsep p.toContinuousMap (by simpa using hr) (by simpa using hP)
  exact connectedComponentIn_subset _ _ (hp s) hs

end CriticalFK.P365
