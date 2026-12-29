import CriticalFK.P62BoundaryGluing

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

def Both {U : Window} (I : Set ℝ) (a b : ℕ → ℝ) (h : Fld U) : Prop :=
  Good I a h ∧ (∀ n, EdgeEvent (b n) I h) ∧ Limit I b h (selected I a h)

theorem both_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a b : ℕ → ℝ} (ha : ∀ n, a n < 2) (hb : ∀ n, b n < 2)
    (hta : Tendsto a atTop (𝓝 2)) (htb : Tendsto b atTop (𝓝 2))
    {h : Fld U} (H : Both I a b h) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points U ∪ onLine I)) : Both I a b (h + regular U w) := by
  refine ⟨good_add hI ha hta H.1 hw, fun n => (edge_weyl hI (H.2.1 n) hw).1, ?_⟩
  rw [selected_add hI ha hta H.1 hw]
  exact limit_add hI hb htb H.2.2 H.2.1 hw

theorem local_empty {μ : Measure ℝ} (H : S04.LocalFiniteOn ∅ μ) : μ = 0 :=
  Measure.measure_univ_eq_zero.mp (by simpa using H.1)

theorem limit_empty {U : Window} {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (h : Fld U) :
    Limit ∅ a h 0 := by
  have he n := local_empty (below_local (ha n) ∅ h)
  exact ⟨by simp, by simp, fun f _ _ _ => by simp only [he, integral_zero_measure]; exact tendsto_const_nhds⟩

theorem disk_selected (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {z r : ℝ} (hr : 0 < r) : ∀ᵐ Z ∂S01.diskLaw z r,
      selected (edgeInterval z r) a (S03F1.evenFld (halfBallW z r) Z) = boundaryReference z r Z := by
  obtain ⟨b, hb, hl⟩ := disk_subsequence hE hr (fun n => (ha n).2) ht
  filter_upwards [disk_good ha (tendsto_nhds_of_tendsto_nhdsWithin ht) H z r, hl] with Z hZ hl
  exact (limit_subseq hZ.1 hb).unique isOpen_Ioo hl

theorem disk_both_subsequence (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    (z r : ℝ) {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo (0 : ℝ) 2)
    (hbt : Tendsto b atTop (𝓝[<] 2)) : ∃ c : ℕ → ℕ, StrictMono c ∧
      ∀ᵐ Z ∂S01.diskLaw z r, Both (edgeInterval z r) a (b ∘ c) (S03F1.evenFld (halfBallW z r) Z) := by
  by_cases hr : 0 < r
  · obtain ⟨c, hc, hl⟩ := disk_subsequence hE hr (fun n => (hb n).2) hbt
    refine ⟨c, hc, ?_⟩
    filter_upwards [disk_good ha (tendsto_nhds_of_tendsto_nhdsWithin ht) H z r,
      disk_selected hE ha ht H hr, disk_edge (fun n => hb (c n)), hl] with Z hg he hb hl
    exact ⟨hg, hb, by rwa [he]⟩
  · have he : edgeInterval z r = ∅ := Ioo_eq_empty_of_le (by linarith)
    refine ⟨id, strictMono_id, ?_⟩
    filter_upwards [disk_good ha (tendsto_nhds_of_tendsto_nhdsWithin ht) H z r,
      disk_edge hb] with Z hg hbg
    refine ⟨hg, hbg, ?_⟩
    rw [he, local_empty (selected_local ∅ a _)]
    exact limit_empty (fun n => (hb n).2) _

theorem dom_subsequence (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {z r : ℝ} {P : Measure (Fld (halfBallW z r))} (hd : DomMixed z r P)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo (0 : ℝ) 2) (hbt : Tendsto b atTop (𝓝[<] 2)) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ᵐ h ∂P, Both (edgeInterval z r) a (b ∘ c) h := by
  obtain ⟨c, hc, hl⟩ := disk_both_subsequence hE ha ht H z r hb hbt
  refine ⟨c, hc, transfer_dom (Q := Both (edgeInterval z r) a (b ∘ c)) ?_ hl hd⟩
  intro h w hw hh
  exact both_add (S03A9A.flat_half z r) (fun n => (ha n).2) (fun n => (hb (c n)).2)
    (tendsto_nhds_of_tendsto_nhdsWithin ht)
    ((tendsto_nhds_of_tendsto_nhdsWithin hbt).comp hc.tendsto_atTop) hh hw

theorem dom_probability (hE : E1_Existence) {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) (ht : Tendsto a atTop (𝓝[<] 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {z r : ℝ} {P : Measure (Fld (halfBallW z r))} [IsFiniteMeasure P] (hd : DomMixed z r P) :
    S04.LocalMeasureProbability P (edgeInterval z r) (𝓝[<] 2)
      (fun γ => S04.boundaryBelow γ (edgeInterval z r)) (selected (edgeInterval z r) a) := by
  apply localWeak_of_subseq (fun γ => measurable_below γ (S03A9A.flat_half z r))
  intro b hb hbt
  obtain ⟨c, hc, hl⟩ := dom_subsequence hE ha ht H hd hb hbt
  exact ⟨c, hc, hl.mono fun _ hh => hh.2.2⟩

end CriticalFK.P62.Boundary
