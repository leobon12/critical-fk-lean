import CriticalFK.P1856Reading

/-! P1856: if every candidate is glued like the actual scene near the test, then all candidates have nearly the same costs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

/-- The buffered region of the test does not come near ∞. -/
def Good (q k : ℕ) : Prop := closure (tests q k).confinement ⊆ range (pt : ℂ → ST1.Sphere)

theorem confinement_eq (q k : ℕ) : (tests q k).confinement = region (testCode q).2.1 (slack k) := rfl

theorem zone_compact {q k : ℕ} (h : Good q k) : IsCompact (Zone q k) :=
  OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' isClosed_closure.isCompact h

theorem conf_anti (q : ℕ) {k l : ℕ} (h : k ≤ l) : (tests q l).confinement ⊆ (tests q k).confinement := by
  rw [confinement_eq, confinement_eq]
  exact P704.region_mono _ (slack_anti h)

theorem conf_near (q : ℕ) {k l : ℕ} {r : ℝ} (h : slack l + r ≤ slack k) {p y : ST1.Sphere} (hy : y ∈ (tests q l).confinement)
    (hp : dist p y ≤ r) : p ∈ (tests q k).confinement := by
  rw [confinement_eq] at hy ⊢
  simp only [region, mem_iUnion, Metric.mem_ball] at hy ⊢
  obtain ⟨v, hv, hy⟩ := hy
  exact ⟨v, hv, by linarith [dist_triangle p y (rationalCenter v)]⟩

theorem slack_strict {k l : ℕ} (h : k < l) : slack l < slack k :=
  one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

theorem zone_inside {q k l : ℕ} (hg : Good q k) (h : k < l) : Inside (Zone q l) (Zone q k) := by
  have h1 : closure (tests q l).confinement ⊆ (tests q k).confinement := by
    rw [confinement_eq, confinement_eq]
    exact P704.region_closure _ (slack_strict h)
  have hl : Good q l := (closure_mono (conf_anti q h.le)).trans hg
  refine ⟨zone_compact hl, zone_compact hg, (preimage_mono h1).trans ?_⟩
  exact interior_maximal (preimage_mono subset_closure)
    ((P571.region_open _ _).preimage OnePoint.continuous_coe)

/-! Two scenes. -/

theorem Scene.Near.mono {S : Scene} {Z Z' : Set ℂ} (h : Z ⊆ Z') {a : Spot} (ha : S.Near Z a) : S.Near Z' a :=
  Set.Nonempty.mono (inter_subset_inter_right _ (image_mono h)) ha

theorem Scene.Covers.mono {S : Scene} {Z Z' : Set ℂ} (h : Z ⊆ Z') (hS : S.Covers Z') : S.Covers Z :=
  ⟨fun t ht => hS.1 t (Set.Nonempty.mono (inter_subset_inter_right _ (image_mono h)) ht),
    fun i p hp hn => hS.2 i p hp (Set.Nonempty.mono (inter_subset_inter_right _ (image_mono h)) hn)⟩

theorem Scene.Fine.mono {S : Scene} {η η' : ℝ} (h : η ≤ η') (hS : S.Fine η) : S.Fine η' :=
  fun t p hp q hq => (hS t p hp q hq).trans h

theorem Scene.Certified.mono {S : Scene} {η η' : ℝ} {Z : Set ℂ} {Λ : List Entry} {d : Data} (h : η ≤ η') (hS : S.Certified η Z Λ d) :
    S.Certified η' Z Λ d :=
  ⟨hS.fit, hS.data, hS.fine.mono h, hS.covers, hS.located.1, fun i n hq hn => by
    obtain ⟨e, he, h1, h2⟩ := hS.located.2 i n hq hn
    exact ⟨e, he, h1, h2.trans h⟩⟩

theorem Scene.AlikeAt.symm {S S' : Scene} {a : Spot} (h : S.AlikeAt S' a) : S'.AlikeAt S a :=
  ⟨h.1.symm, fun c => ⟨(h.2 c).1.symm, (h.2 c).2.1.symm, fun i => ((h.2 c).2.2 i).symm⟩⟩

theorem Scene.Agree.symm {S S' : Scene} {δ : ℝ} {Z : Set ℂ} (h : S.Agree S' δ Z) : S'.Agree S δ Z :=
  ⟨h.fits.symm, h.fine.symm, h.covers.symm, fun a ha => (h.alike a ha.symm).symm,
    fun a ha p hp q hq => by rw [dist_comm]; exact h.close a ha.symm q hq p hp⟩

/-- Two candidates which are glued alike near Z₁ agree there. -/
theorem agree_of {S S' : Scene} {η δ : ℝ} {Z Z₁ : Set ℂ} {Λ : List Entry} {d : Data} (hη : 0 ≤ η) (hδ : 2 * η ≤ δ) (hZ : Z₁ ⊆ Z)
    (h : S.Certified η Z Λ d) (h' : S'.Certified η Z Λ d) (ha : S.Alike S' Z₁) : S.Agree S' δ Z₁ := by
  refine ⟨⟨h.fit, h'.fit⟩, ⟨h.fine.mono (by linarith), h'.fine.mono (by linarith)⟩, ⟨h.covers.mono hZ, h'.covers.mono hZ⟩, ha, ?_⟩
  rintro ⟨i, n, b⟩ hn p hp q hq
  obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ Λ, e.1 = (i,n) ∧ (e.2.2.2 : ℝ) ≤ η := by
    rcases hn with hn | hn
    · exact h.located.2 i n trivial ⟨b, hn.mono hZ⟩
    · exact h'.located.2 i n trivial ⟨b, hn.mono hZ⟩
  have h3 := h.located.1 e he b
  have h4 := h'.located.1 e he b
  rw [h1] at h3 h4
  have h5 := Metric.mem_ball.1 (h3 hp)
  have h6 := Metric.mem_ball.1 (h4 hq)
  linarith [dist_triangle_right p q (rationalCenter e.2)]

/-- How fine the scenes have to be for the test q with buffer number k. -/
theorem settled_of (hT : ∀ e, Transfers e) {q k : ℕ} (hk : 1 ≤ k) (hg : Good q k) : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ (n : ℕ) (d : Data)
    (Λ : List Entry) (S : Scene), 1 / ((n : ℝ) + 1) ≤ η₁ → S ∈ Candidates n q k d Λ →
      (∀ S' ∈ Candidates n q k d Λ, S.Alike S' (Zone q (2*k))) → Settled n q k d Λ := by
  choose κ hκ hT using hT
  let κ₀ := max (κ false) (κ true)
  have hκ0 (e : Bool) : κ e ≤ κ₀ := by cases e; exacts [le_max_left _ _, le_max_right _ _]
  have hκ1 : 1 ≤ κ₀ := (hκ false).trans (hκ0 false)
  let γ := min (slack (2*k) - slack (2*k+1)) (min (slack (2*k+1) - slack (3*k+2)) (slack (3*k+2) - slack (4*k+3)))
  have hγ : 0 < γ := lt_min (sub_pos.2 (slack_strict (by omega))) (lt_min (sub_pos.2 (slack_strict (by omega)))
    (sub_pos.2 (slack_strict (by omega))))
  have g1 : γ ≤ slack (2*k) - slack (2*k+1) := min_le_left _ _
  have g2 : γ ≤ slack (2*k+1) - slack (3*k+2) := (min_le_right _ _).trans (min_le_left _ _)
  have g3 : γ ≤ slack (3*k+2) - slack (4*k+3) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := γ / κ₀
  have hδ : 0 < δ := div_pos hγ (by linarith)
  have hκδ (e : Bool) : κ e * δ ≤ γ := by
    calc κ e * δ ≤ κ₀ * δ := mul_le_mul_of_nonneg_right (hκ0 e) hδ.le
      _ = γ := mul_div_cancel₀ γ (by linarith)
  have hsub : Zone q (2*k) ⊆ Zone q k := preimage_mono (closure_mono (conf_anti q (by omega)))
  have hreg (e : Bool) (l : ℕ) (hl : 2*k+1 ≤ l) (p y : ST1.Sphere) (hy : y ∈ (tests q l).confinement)
      (hp : dist p y ≤ κ e * δ) : p ∈ pt '' Zone q (2*k) := by
    have h1 : p ∈ (tests q (2*k)).confinement :=
      conf_near q (r := κ e * δ) (l := 2*k+1) (by linarith [hκδ e]) (conf_anti q hl hy) hp
    obtain ⟨w, rfl⟩ := hg (closure_mono (conf_anti q (by omega)) (subset_closure h1))
    exact ⟨w, subset_closure h1, rfl⟩
  refine ⟨δ / 2, by positivity, fun n d Λ S hn hS hA S₁ h1 S₂ h2 e => ?_⟩
  have hη : (0:ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have a1 : S.Agree S₁ δ (Zone q (2*k)) := agree_of hη (by linarith) hsub hS h1 (hA S₁ h1)
  have a2 : S₂.Agree S δ (Zone q (2*k)) := (agree_of hη (by linarith) hsub hS h2 (hA S₂ h2)).symm
  have e1 := hT e S S₁ δ (Zone q (2*k)) q (3*k+2) (2*k+1) hδ a1 (fun p y hy hp => hreg e _ le_rfl p y hy hp)
    (by change slack (3*k+2) + κ e * δ ≤ slack (2*k+1); linarith [hκδ e])
  have e2 := hT e S₂ S δ (Zone q (2*k)) q (4*k+3) (3*k+2) hδ a2 (fun p y hy hp => hreg e _ (by omega) p y hy hp)
    (by change slack (4*k+3) + κ e * δ ≤ slack (3*k+2); linarith [hκδ e])
  exact e1.trans e2

end CriticalFK.P1856
