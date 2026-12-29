import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

/-! P1491: sets in a sequence of spaces `X n`, read through charts `h n` in one metric space. If the regions `C n` are
uniformly locally connected in the chart (`Linked`) and fill a connected compact set `Q` more and more densely, then all
points near `Q` lie in one connected part of `C n` near `Q`. So no connectivity has to be proved for finite pieces. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1491

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {Y : Type*} [PseudoMetricSpace Y]

/-- Two points of the region which are close in the chart lie in a small connected part of the region. -/
def Linked (C : ∀ n, Set (X n)) (h : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ C n, ∀ q ∈ C n, dist (h n p) (h n q) < δ →
    ∃ S ⊆ C n, IsPreconnected S ∧ p ∈ S ∧ q ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, dist (h n a) (h n b) < ε

/-- Every point of `Q` is approached by points of the regions. -/
def Dense (C : ∀ n, Set (X n)) (h : ∀ n, X n → Y) (Q : Set Y) : Prop :=
  ∀ u ∈ Q, ∀ ε > 0, ∀ᶠ n in atTop, ∃ p ∈ C n, dist (h n p) u < ε

/-- A chain through a net of a connected set. -/
theorem net_chain {Q : Set Y} (hQ : IsPreconnected Q) {δ : ℝ} {t : Set Y} (htQ : t ⊆ Q)
    (hc : ∀ u ∈ Q, ∃ v ∈ t, dist u v < δ) {A : Set Y} (hA : A ⊆ t) (hne : A.Nonempty)
    (hs : ∀ u ∈ A, ∀ v ∈ t, dist u v < 2 * δ → v ∈ A) : A = t := by
  by_contra hAt
  obtain ⟨w, hw, hwA⟩ : ∃ w ∈ t, w ∉ A := by
    by_contra hcon; push Not at hcon; exact hAt (hA.antisymm hcon)
  obtain ⟨a, ha⟩ := hne
  have h0 : ∀ u ∈ t, 0 < δ := fun u hu => by
    obtain ⟨v, -, h⟩ := hc u (htQ hu); exact dist_nonneg.trans_lt h
  let U := ⋃ u ∈ A, Metric.ball u δ
  let V := ⋃ u ∈ t \ A, Metric.ball u δ
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hV : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hcov : Q ⊆ U ∪ V := fun u hu => by
    obtain ⟨v, hv, h⟩ := hc u hu
    by_cases hvA : v ∈ A
    · exact .inl (mem_biUnion hvA h)
    · exact .inr (mem_biUnion ⟨hv, hvA⟩ h)
  obtain ⟨z, -, hz1, hz2⟩ := hQ U V hU hV hcov
    ⟨a, htQ (hA ha), mem_biUnion ha (Metric.mem_ball_self (h0 a (hA ha)))⟩
    ⟨w, htQ hw, mem_biUnion ⟨hw, hwA⟩ (Metric.mem_ball_self (h0 w hw))⟩
  obtain ⟨u, hu, h1⟩ := mem_iUnion₂.1 hz1
  obtain ⟨v, hv, h2⟩ := mem_iUnion₂.1 hz2
  refine hv.2 (hs u hu v hv.1 ?_)
  rw [Metric.mem_ball] at h1 h2
  calc dist u v ≤ dist u z + dist z v := dist_triangle _ _ _
    _ < 2 * δ := by rw [dist_comm u z]; linarith

/-- **Thickening.** All points of the region near a connected compact set lie in one connected part of the region near it. -/
theorem thicken {C : ∀ n, Set (X n)} {h : ∀ n, X n → Y} (hL : Linked C h) {Q : Set Y} (hD : Dense C h Q)
    (hQ : IsCompact Q) (hc : IsPreconnected Q) (hne : Q.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ E ⊆ C n, (∀ p ∈ E, ∃ u ∈ Q, dist (h n p) u < δ) →
      ∃ S ⊆ C n, IsConnected S ∧ E ⊆ S ∧ ∀ p ∈ S, ∃ u ∈ Q, dist (h n p) u < ε := by
  obtain ⟨δ₀, hδ₀, hlink⟩ := hL (ε/2) (half_pos hε)
  set δ : ℝ := min (δ₀/8) (ε/8) with hδdef
  have hδ : 0 < δ := by positivity
  have hd1 : δ ≤ δ₀/8 := min_le_left _ _
  have hd2 : δ ≤ ε/8 := min_le_right _ _
  obtain ⟨t, htQ, htf, htc⟩ := hQ.finite_cover_balls hδ
  have hcov : ∀ u ∈ Q, ∃ v ∈ t, dist u v < δ := fun u hu => by
    obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (htc hu); exact ⟨v, hv, h⟩
  refine ⟨δ, hδ, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ u ∈ t, ∃ p ∈ C n, dist (h n p) u < δ :=
    (htf.eventually_all).2 fun u hu => hD u (htQ hu) δ hδ
  filter_upwards [hlink, hall] with n h1 h2 E hE hEQ
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨u0, hu0, -⟩ := hcov q0 hq0
  have : Nonempty (X n) := ⟨(h2 u0 hu0).choose⟩
  choose! g hgC hgd using h2
  let P : Set (X n) := E ∪ g '' t
  have hPC : P ⊆ C n := union_subset hE (image_subset_iff.2 fun u hu => hgC u hu)
  have hPQ : ∀ p ∈ P, ∃ u ∈ Q, dist (h n p) u < δ := by
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact hEQ p hp
    · exact ⟨u, htQ hu, hgd u hu⟩
  let S : Set (X n) := ⋃₀ {L | L ⊆ C n ∧ IsPreconnected L ∧ (∀ a ∈ L, ∀ b ∈ L, dist (h n a) (h n b) < ε/2) ∧ (L ∩ P).Nonempty}
  have hlk : ∀ p ∈ P, ∀ q ∈ P, dist (h n p) (h n q) < δ₀ → ∃ L ⊆ S, IsPreconnected L ∧ p ∈ L ∧ q ∈ L := by
    intro p hp q hq hpq
    obtain ⟨L, hLC, hL1, hpL, hqL, hL2⟩ := h1 p (hPC hp) q (hPC hq) hpq
    exact ⟨L, subset_sUnion_of_mem ⟨hLC, hL1, hL2, p, hpL, hp⟩, hL1, hpL, hqL⟩
  have hPS : P ⊆ S := fun p hp => by
    obtain ⟨L, hL, -, h3, -⟩ := hlk p hp p hp (by rwa [dist_self])
    exact hL h3
  let A : Set Y := {u ∈ t | ∃ L ⊆ S, IsPreconnected L ∧ g u0 ∈ L ∧ g u ∈ L}
  have hA : A = t := by
    refine net_chain hc htQ hcov (fun u hu => hu.1) ⟨u0, hu0, ?_⟩ ?_
    · obtain ⟨L, h3, h4, h5, -⟩ := hlk _ (.inr ⟨u0, hu0, rfl⟩) _ (.inr ⟨u0, hu0, rfl⟩) (by rwa [dist_self])
      exact ⟨L, h3, h4, h5, h5⟩
    · rintro u ⟨hu, L, hL1, hL2, hL3, hL4⟩ v hv huv
      have h3 : dist (h n (g u)) (h n (g v)) < δ₀ := by
        have := dist_triangle4 (h n (g u)) u v (h n (g v))
        have e1 := hgd u hu
        have e2 := hgd v hv
        rw [dist_comm] at e2
        linarith
      obtain ⟨L', h4, h5, h6, h7⟩ := hlk _ (.inr ⟨u, hu, rfl⟩) _ (.inr ⟨v, hv, rfl⟩) h3
      exact ⟨hv, L ∪ L', union_subset hL1 h4, hL2.union (g u) hL4 h6 h5, .inl hL3, .inr h7⟩
  have hreach : ∀ p ∈ P, ∃ L ⊆ S, IsPreconnected L ∧ g u0 ∈ L ∧ p ∈ L := by
    intro p hp
    obtain ⟨u, hu, h3⟩ := hPQ p hp
    obtain ⟨v, hv, h4⟩ := hcov u hu
    obtain ⟨-, L, hL1, hL2, hL3, hL4⟩ : v ∈ A := hA ▸ hv
    have h5 : dist (h n (g v)) (h n p) < δ₀ := by
      have := dist_triangle4 (h n (g v)) v u (h n p)
      have e1 := hgd v hv
      rw [dist_comm] at h3 h4
      linarith
    obtain ⟨L', h6, h7, h8, h9⟩ := hlk _ (.inr ⟨v, hv, rfl⟩) p hp h5
    exact ⟨L ∪ L', union_subset hL1 h6, hL2.union (g v) hL4 h8 h7, .inl hL3, .inr h9⟩
  have hS : IsPreconnected S := by
    refine isPreconnected_of_forall (g u0) fun y hy => ?_
    obtain ⟨L, hL, hyL⟩ := hy
    have hLS : L ⊆ S := subset_sUnion_of_mem hL
    obtain ⟨-, hL1, -, p, hpL, hpP⟩ := hL
    obtain ⟨L', h3, h4, h5, h6⟩ := hreach p hpP
    exact ⟨L' ∪ L, union_subset h3 hLS, .inl h5, .inr hyL, h4.union p h6 hpL hL1⟩
  refine ⟨S, sUnion_subset fun L hL => hL.1, ⟨⟨g u0, hPS (.inr ⟨u0, hu0, rfl⟩)⟩, hS⟩, subset_union_left.trans hPS, ?_⟩
  rintro y ⟨L, ⟨-, -, hL2, p, hpL, hpP⟩, hyL⟩
  obtain ⟨u, hu, h3⟩ := hPQ p hpP
  refine ⟨u, hu, ?_⟩
  have := dist_triangle (h n y) (h n p) u
  have := hL2 y hyL p hpL
  linarith

/-- The part of a connected set outside of a closed set `K`, with a connected part of `K` which contains all contacts. -/
theorem cut_connected {Z : Type*} [TopologicalSpace Z] {F K Q : Set Z} (hF : IsPreconnected F) (hK : IsClosed K)
    (hQ : IsConnected Q) (hlim : closure (F \ K) ∩ K ⊆ Q) (hne : (F ∩ K).Nonempty) :
    IsConnected (F \ K ∪ Q) := by
  refine ⟨hQ.nonempty.mono subset_union_right, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  -- the open set which misses `Q` cuts `F` in a clopen part
  have key : ∀ U V : Set Z, IsOpen U → IsOpen V → F \ K ∪ Q ⊆ U ∪ V → (F \ K ∪ Q) ∩ (U ∩ V) = ∅ → Q ⊆ U →
      F \ K ∪ Q ⊆ U := by
    intro U V hU hV hcov hdis hQU
    have hQV : Disjoint Q V := by
      rw [Set.disjoint_left]; intro x hx hxV
      exact (hdis ▸ (⟨.inr hx, hQU hx, hxV⟩ : x ∈ (F \ K ∪ Q) ∩ (U ∩ V)) : x ∈ (∅ : Set Z))
    let B := (F \ K) ∩ V
    let W : Set Z := (closure B)ᶜ
    have hBK : closure B ∩ K = ∅ := by
      rw [eq_empty_iff_forall_notMem]; rintro x ⟨hx, hxK⟩
      have hxQ : x ∈ Q := hlim ⟨closure_mono inter_subset_left hx, hxK⟩
      have hxU := hQU hxQ
      obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.1 hx U hU hxU
      exact (hdis ▸ (⟨.inl hyB.1, hyU, hyB.2⟩ : y ∈ (F \ K ∪ Q) ∩ (U ∩ V)) : y ∈ (∅ : Set Z))
    have hcF : ∀ x ∈ F, x ∈ closure B → x ∈ B := by
      intro x hxF hx
      have hxK : x ∉ K := fun hk => (hBK ▸ (⟨hx, hk⟩ : x ∈ closure B ∩ K) : x ∈ (∅ : Set Z))
      refine ⟨⟨hxF, hxK⟩, ?_⟩
      rcases hcov (.inl ⟨hxF, hxK⟩) with hxU | hxV
      · obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.1 hx U hU hxU
        exact ((hdis ▸ (⟨.inl hyB.1, hyU, hyB.2⟩ : y ∈ (F \ K ∪ Q) ∩ (U ∩ V)) : y ∈ (∅ : Set Z))).elim
      · exact hxV
    by_cases hB : B.Nonempty
    · exfalso
      obtain ⟨b, hb⟩ := hB
      obtain ⟨k, hkF, hkK⟩ := hne
      have hkB : k ∉ closure B := fun hx => (hBK ▸ (⟨hx, hkK⟩ : k ∈ closure B ∩ K) : k ∈ (∅ : Set Z))
      obtain ⟨z, hzF, hz1, hz2⟩ := hF (Kᶜ ∩ V) W (hK.isOpen_compl.inter hV) isClosed_closure.isOpen_compl
        (fun x hx => by
          by_cases hxB : x ∈ closure B
          · have := hcF x hx hxB; exact .inl ⟨this.1.2, this.2⟩
          · exact .inr hxB) ⟨b, hb.1.1, hb.1.2, hb.2⟩ ⟨k, hkF, hkB⟩
      exact hz2 (subset_closure ⟨⟨hzF, hz1.1⟩, hz1.2⟩)
    · rintro x (hx | hx)
      · rcases hcov (.inl hx) with h1 | h1
        · exact h1
        · exact (hB ⟨x, hx, h1⟩).elim
      · exact hQU hx
  intro U V hU hV hcov hdis
  have hQ2 := isPreconnected_iff_subset_of_disjoint.1 hQ.isPreconnected U V hU hV (subset_union_right.trans hcov)
    (subset_empty_iff.1 (hdis ▸ inter_subset_inter_left _ subset_union_right))
  rcases hQ2 with h1 | h1
  · exact .inl (key U V hU hV hcov hdis h1)
  · exact .inr (key V U hV hU (by rwa [union_comm V U]) (by rwa [inter_comm V U]) h1)

end CriticalFK.P1491
