import CriticalFK.P1179Plan

/-! P1375: finite cell approximations, with both empty-set directions explicit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1375
open I01

/-- Directed nearness, without an infimum or an empty-set convention. -/
def Near (ε : ℝ) (A B : Set ST1.Sphere) : Prop :=
  ∀ z ∈ A, ∃ w ∈ B, dist z w < ε

theorem Near.trans {ε δ : ℝ} {A B C : Set ST1.Sphere}
    (h : Near ε A B) (h' : Near δ B C) : Near (ε + δ) A C := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := h z hz
  obtain ⟨v, hv, hwv⟩ := h' w hw
  exact ⟨v, hv, (dist_triangle _ _ _).trans_lt (add_lt_add hzw hwv)⟩

theorem Near.mono {ε δ : ℝ} {A B : Set ST1.Sphere}
    (h : Near ε A B) (he : ε ≤ δ) : Near δ A B :=
  fun z hz => (h z hz).imp fun _ hw => ⟨hw.1, hw.2.trans_le he⟩

/-- A finite union of the primary cells in one finite map. -/
def cellUnion (p : PrimaryData Unit) (F : Finset S12.Address) (j : ℕ) :
    Set ST1.Sphere := ⋃ a ∈ F, finitePrimaryCell p () j a

/-- Cauchy in directed nearness. Quantifying over both indices supplies symmetry. -/
def SetCauchy (A : ℕ → Set ST1.Sphere) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, Near ε (A j) (A k)

/-- Pointwise eventual approximation of a compact set is uniform. This
works also for the empty compact set and makes no nonempty-set convention. -/
theorem compact_reverse {K : Set ST1.Sphere} (hK : IsCompact K)
    {A : ℕ → Set ST1.Sphere}
    (h : ∀ z ∈ K, ∀ ε > 0, ∀ᶠ j in atTop, ∃ w ∈ A j, dist z w < ε) :
    ∀ ε > 0, ∀ᶠ j in atTop, Near ε K (A j) := by
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨F, hF, hcover⟩ := hK.elim_nhds_subcover
    (fun z => Metric.ball z (ε / 2)) (fun z _ => Metric.ball_mem_nhds z he)
  have hN : ∀ᶠ j in atTop, ∀ z ∈ F, ∃ w ∈ A j, dist z w < ε / 2 :=
    (eventually_all_finset F).mpr fun z hz => h z (hF z hz) _ he
  filter_upwards [hN] with j hj z hz
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hcover hz)
  obtain ⟨w, hw, hvw⟩ := hj v hv
  refine ⟨w, hw, ?_⟩
  have hzv : dist z v < ε / 2 := hzv
  linarith [dist_triangle z v w]

/-- A common two-sided set limit implies the pairwise Cauchy estimate. -/
theorem cauchy_of_limit {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, Near ε (A j) K ∧ Near ε K (A j)) :
    SetCauchy A := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / 2) (by positivity))
  refine ⟨N, fun j hj k hk => ?_⟩
  exact ((hN j hj).1.trans (hN k hk).2).mono (by linarith)

theorem cellCauchy_iff (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks) (i : ℕ) :
    P1179.CellCauchy p h m i ↔ SetCauchy (P1179.observationCell p h m i) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun j hj k hk => (hN j hj k hk).1⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun j hj k hk => ⟨hN j hj k hk, ?_⟩⟩
    intro w hw
    obtain ⟨z, hz, hd⟩ := hN k hk j hj w hw
    exact ⟨z, hz, by rwa [dist_comm]⟩

theorem union_cauchy {p : PrimaryData Unit}
    (hc : ∀ a, SetCauchy (fun j => finitePrimaryCell p () j a))
    (F : Finset S12.Address) : SetCauchy (cellUnion p F) := by
  intro ε hε
  choose N hN using fun a => hc a ε hε
  refine ⟨F.sup N, ?_⟩
  intro j hj k hk z hz
  obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨w, hw, hd⟩ := hN a j ((Finset.le_sup ha).trans hj)
    k ((Finset.le_sup ha).trans hk) z hz
  exact ⟨w, mem_iUnion₂.mpr ⟨a, ha, hw⟩, hd⟩

/-- Arbitrarily accurate, eventually stable finite unions of primary cells. -/
def Approximable (p : PrimaryData Unit) (A : ℕ → Set ST1.Sphere) : Prop :=
  ∀ ε > 0, ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
    Near ε (A j) (cellUnion p F j) ∧ Near ε (cellUnion p F j) (A j)

theorem cauchy_of_approximable {p : PrimaryData Unit} {A : ℕ → Set ST1.Sphere}
    (hc : ∀ a, SetCauchy (fun j => finitePrimaryCell p () j a))
    (ha : Approximable p A) : SetCauchy A := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨F, hF⟩ := ha (ε / 3) he
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF
  obtain ⟨M, hM⟩ := union_cauchy hc F (ε / 3) he
  refine ⟨max N M, ?_⟩
  intro j hj k hk
  have hjN := (le_max_left N M).trans hj
  have hkN := (le_max_left N M).trans hk
  have hjM := (le_max_right N M).trans hj
  have hkM := (le_max_right N M).trans hk
  exact (((hN j hjN).1.trans (hM j hjM k hkM)).trans
    (hN k hkN).2).mono (by linarith)

/-- Two-sided whole-cell control and finite terminal covers suffice. The
selection file separates the chronological and spatial cover obligations. -/
theorem terminal_cauchy_outline (p : PrimaryData Unit)
    (hc : ∀ a, SetCauchy (fun j => finitePrimaryCell p () j a))
    (ha : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1179.EventuallyValid p h m →
      ∀ i a t, (mosaicRequests h)[i]? = some (.terminal a t) →
        Approximable p (P1179.observationCell p h m i)) :
    P1179.CaseCauchy p 2 := by
  intro h
  filter_upwards [ha h] with m hm hv i r hi hr
  cases r with
  | terminal a t =>
    exact (cellCauchy_iff p h m i).mpr (cauchy_of_approximable hc (hm hv i a t hi))
  | fresh | sweep | bridge | face | chunk | central => cases hr

end CriticalFK.P1375
#print axioms CriticalFK.P1375.terminal_cauchy_outline
#print axioms CriticalFK.P1375.compact_reverse
#print axioms CriticalFK.P1375.cauchy_of_limit
