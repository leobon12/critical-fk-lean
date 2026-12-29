import CriticalFK.F06Definitions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Controlled joining over compact connected target sets

This is the first paragraph of the proof of Lemma 5.15. It does not need sphere topology,
continuity of the maps, or even path connectedness of the target set.
-/

namespace CriticalFK.F06

open Set Metric

/-- An equivalence relation which relates all sufficiently close points is universal on a
connected metric space. This is the finite-chain principle used in the lifting argument. -/
theorem relation_of_close {Z : Type*} [MetricSpace Z] [PreconnectedSpace Z]
    (R : Z → Z → Prop) (hrefl : ∀ z, R z z)
    (_hsymm : ∀ {z w}, R z w → R w z)
    (htrans : ∀ {z w v}, R z w → R w v → R z v)
    {δ : ℝ} (hδ : 0 < δ) (hclose : ∀ z w, dist z w < δ → R z w)
    (z w : Z) : R z w := by
  let A : Set Z := {v | R z v}
  have hA : IsOpen A := Metric.isOpen_iff.2 fun a ha => by
    refine ⟨δ, hδ, fun b hb => ?_⟩
    exact htrans ha (hclose a b (by simpa [dist_comm] using hb))
  have hAc : IsOpen Aᶜ := Metric.isOpen_iff.2 fun a ha => by
    refine ⟨δ, hδ, fun b hb hab => ?_⟩
    exact ha (htrans hab (hclose b a hb))
  have hwhole : A = univ := (show IsClopen A from
    ⟨by simpa only [compl_compl] using hAc.isClosed_compl, hA⟩).eq_univ
    ⟨z, hrefl z⟩
  change w ∈ A
  rw [hwhole]
  trivial

/-- The first paragraph of the proof, strengthened from path connected to connected sets.
All lifts of a compact connected set join inside any prescribed open neighborhood. -/
theorem compact_connected_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hconn : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X n, G n x ∈ K → G n y ∈ K →
      JoinedIn (G n ⁻¹' U) x y := by
  classical
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨δ, hδ, N₁, hjoin⟩ := hlift (r / 2) (by positivity)
  let a := min δ r / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a ≤ δ / 8 := by dsimp [a]; linarith [min_le_left δ r]
  have har : a ≤ r / 8 := by dsimp [a]; linarith [min_le_right δ r]
  obtain ⟨N₂, hnet⟩ := hdense a ha
  refine ⟨max N₁ N₂, fun n hn x y hx hy => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have near : ∀ z : K, ∃ v : X n, dist (G n v) z < a := fun z => hnet n hn₂ z
  choose L hL using near
  have inside : ∀ z ∈ K, ∀ v : X n, dist (G n v) z < r → G n v ∈ U := by
    intro z hz v hv
    exact hrU (mem_thickening_iff.2 ⟨z, hz, hv⟩)
  have join : ∀ (z : K) (v w : X n), dist (G n v) z < a →
      dist (G n v) (G n w) < δ → JoinedIn (G n ⁻¹' U) v w := by
    intro z v w hv hvw
    obtain ⟨p, hp⟩ := hjoin n hn₁ v w hvw
    refine ⟨p, fun t => inside z z.property (p t) ?_⟩
    have ht := dist_triangle (G n (p t)) (G n v) (z : Y)
    have ht' := hp t
    linarith
  have close : ∀ z w : K, dist z w < δ / 2 →
      JoinedIn (G n ⁻¹' U) (L z) (L w) := by
    intro z w hzw
    apply join z (L z) (L w) (hL z)
    have h1 := dist_triangle (G n (L z)) (z : Y) (G n (L w))
    have h2 := dist_triangle (z : Y) (w : Y) (G n (L w))
    have h3 := hL z
    have h4 : dist (w : Y) (G n (L w)) < a := by simpa [dist_comm] using hL w
    change dist (z : Y) (w : Y) < δ / 2 at hzw
    linarith
  have : PreconnectedSpace K := Subtype.preconnectedSpace hconn.isPreconnected
  have all : ∀ z w : K, JoinedIn (G n ⁻¹' U) (L z) (L w) := by
    apply relation_of_close (Z := K) (fun z w => JoinedIn (G n ⁻¹' U) (L z) (L w))
      (fun z => JoinedIn.refl (inside z z.property (L z)
      (lt_of_lt_of_le (hL z) (by linarith))))
      (fun h => h.symm) (fun h h' => h.trans h') (by positivity : 0 < δ / 2) close
  have left : JoinedIn (G n ⁻¹' U) x (L ⟨G n x, hx⟩) := by
    apply join ⟨G n x, hx⟩ x (L ⟨G n x, hx⟩) (by simpa using ha)
    have h := hL ⟨G n x, hx⟩
    rw [dist_comm] at h
    exact h.trans_le (by linarith)
  have right : JoinedIn (G n ⁻¹' U) y (L ⟨G n y, hy⟩) := by
    apply join ⟨G n y, hy⟩ y (L ⟨G n y, hy⟩) (by simpa using ha)
    have h := hL ⟨G n y, hy⟩
    rw [dist_comm] at h
    exact h.trans_le (by linarith)
  exact (left.trans (all ⟨G n x, hx⟩ ⟨G n y, hy⟩)).trans right.symm

end CriticalFK.F06
