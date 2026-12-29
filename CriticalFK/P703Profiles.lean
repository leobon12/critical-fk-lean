import CriticalFK.I01DefsSurface
import CriticalFK.P30Ten1
import CriticalFK.P546Reads

/-! P703: two families of charts which are uniformly close along a subsequence have the same
profiles, if all readings converge along the whole sequence (p. 150, "the same readings"). -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P703
open CriticalFK.S15 CriticalFK.I01

theorem region_near {c : RegionCode} {s s' : ℝ} {x y : ST1.Sphere} (hx : x ∈ region c s')
    (h : dist y x ≤ s - s') : y ∈ region c s := by
  simp only [region, mem_iUnion, Metric.mem_ball] at hx ⊢
  obtain ⟨v, hv, hx⟩ := hx
  exact ⟨v, hv, by linarith [dist_triangle y x (rationalCenter v)]⟩

/-- A path near an accepted path is accepted by the test with a larger buffer. -/
theorem accepts_near (q : ℕ) {k k' : ℕ} {p p' : ℝ → ST1.Sphere}
    (h : ∀ t, dist (p' t) (p t) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k' : ℝ) + 1))
    (hp : (tests q k').Accepts p) : (tests q k).Accepts p' := by
  obtain ⟨vis, hvis, hport, hconf, hsub⟩ := hp
  refine ⟨vis, hvis, fun i => ⟨(hport i).1, region_near (hport i).2 (h _)⟩, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact region_near (hconf ⟨t, ht, rfl⟩) (h t)
  · intro e he
    change e ∈ (bufferedTest (testCode q) k).subpaths at he
    obtain ⟨t, ht, hte⟩ := List.mem_filterMap.1 he
    split_ifs at hte with hl
    obtain rfl := Option.some.inj hte
    have := hsub (⟨t.1, hl.1⟩, ⟨t.2.1, hl.2⟩, region t.2.2 (1 / ((k' : ℝ) + 1))) (by
      change _ ∈ (bufferedTest (testCode q) k').subpaths
      exact List.mem_filterMap.2 ⟨t, ht, dite_eq_left hl⟩)
    refine ⟨this.1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact region_near (this.2 ⟨u, hu, rfl⟩) (h u)

theorem cost_le {W : ℕ → Type*} {a b : S12.ObservationArray W} {n q k k' : ℕ}
    (h : b.test n q k' ⊆ a.test n q k) (hc : a.cost = b.cost) : a.value n q k ≤ b.value n q k' :=
  le_iInf fun w => (iInf_le _ (⟨w.1, h w.2⟩ : a.test n q k)).trans (by rw [hc])

variable {X : ℕ → Σ k : ℕ, FiniteSample k} {f g : ℕ → C(ST1.Sphere, ST1.Sphere)}

theorem mem_passage (T : ℕ → ℝ) (j q k : ℕ) (w : WalkCode) :
    w ∈ (placedPassage X f T).test j q k ↔
      w.Valid (X j).2 ∧ (tests q k).Reads fun t => f j (walkPoint (X j).2 w t) := Iff.rfl

theorem mem_length (T : ℕ → ℝ) (j q k : ℕ) (γ : Curve ST1.Sphere) :
    γ ∈ (placedLength f T).family j q k ↔
      (tests q k).Accepts fun t => f j (S12.curveRead γ t) := by
  have e : (S12.curveRead ((f j).comp γ)) = fun t => f j (S12.curveRead γ t) := by
    funext t; unfold S12.curveRead; first | rfl | (split_ifs <;> rfl)
  change (tests q k).Accepts (S12.curveRead ((f j).comp γ)) ↔ _
  rw [e]

/-- Both charts are homeomorphisms, so a closed walk stays closed. -/
def Homeos (f : ℕ → C(ST1.Sphere, ST1.Sphere)) : Prop := ∀ j, ∃ A : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f j z = A z

theorem passage_le (T : ℕ → ℝ) (q : ℕ) {k k' j : ℕ} (hf : Homeos f) (hg : Homeos g)
    (h : ∀ z, dist (f j z) (g j z) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k' : ℝ) + 1)) :
    (placedPassage X f T).value j q k ≤ (placedPassage X g T).value j q k' := by
  refine cost_le (fun w hw => ?_) rfl
  rw [mem_passage] at hw ⊢
  obtain ⟨A, hA⟩ := hf j
  obtain ⟨B, hB⟩ := hg j
  refine ⟨hw.1, accepts_near q (fun t => h (walkPoint (X j).2 w t)) hw.2.1, ?_⟩
  have := P546.loops_near (B.symm.trans A) (c := testCode q) (a := 1 / ((k' : ℝ) + 1)) (b := 1 / ((k : ℝ) + 1)) (fun z => by
    have := h (B.symm z)
    rwa [hA, hB, Homeomorph.apply_symm_apply] at this) hw.2.2
  simp only [hA, hB, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this ⊢
  exact this

theorem length_le (T : ℕ → ℝ) (q : ℕ) {k k' j : ℕ}
    (h : ∀ z, dist (f j z) (g j z) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k' : ℝ) + 1)) :
    (placedLength f T).value j q k ≤ (placedLength g T).value j q k' := by
  refine P30.extremalLength_anti _ fun γ hγ => ?_
  rw [mem_length] at hγ ⊢
  exact accepts_near q (fun t => h (S12.curveRead γ t)) hγ

/-- One stage. -/
theorem values_le (T : CostUnits) (a q : ℕ) {k k' j : ℕ} (hf : Homeos f) (hg : Homeos g)
    (h : ∀ z, dist (f j z) (g j z) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k' : ℝ) + 1)) :
    (valuesOf X f T j a q k).1 ≤ (valuesOf X g T j a q k').1 ∧
      (valuesOf X f T j a q k).2 ≤ (valuesOf X g T j a q k').2 :=
  ⟨passage_le _ q hf hg h, length_le _ q h⟩

theorem profiles_eq (T : CostUnits) {v w : StageValues} (hfh : Homeos f) (hgh : Homeos g)
    (hf : Tendsto (valuesOf X f T) atTop (𝓝 v)) (hg : Tendsto (valuesOf X g T) atTop (𝓝 w))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, dist (f (φ j) z) (g (φ j) z) ≤ ε) :
    profilesOf X f T = profilesOf X g T := by
  have hf' := fun a q k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf a) q) k
  have hg' := fun a q k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg a) q) k
  have pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k => by
    rw [sub_pos]; apply one_div_lt_one_div_of_lt <;> push_cast <;> [positivity; linarith]
  have h1 : ∀ a q k, (v a q k).1 ≤ (w a q (k + 1)).1 ∧ (v a q k).2 ≤ (w a q (k + 1)).2 := by
    intro a q k
    have e := (h _ (pos k)).mono fun j hj => values_le (X := X) T a q hfh hgh hj
    exact ⟨le_of_tendsto_of_tendsto ((hf' a q k).comp hφ).fst_nhds
        ((hg' a q (k + 1)).comp hφ).fst_nhds (e.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto ((hf' a q k).comp hφ).snd_nhds
        ((hg' a q (k + 1)).comp hφ).snd_nhds (e.mono fun _ h => h.2)⟩
  have h2 : ∀ a q k, (w a q k).1 ≤ (v a q (k + 1)).1 ∧ (w a q k).2 ≤ (v a q (k + 1)).2 := by
    intro a q k
    have e := (h _ (pos k)).mono fun j hj =>
      values_le (X := X) (f := g) (g := f) T a q hgh hfh fun z => (dist_comm _ _).trans_le (hj z)
    exact ⟨le_of_tendsto_of_tendsto ((hg' a q k).comp hφ).fst_nhds
        ((hf' a q (k + 1)).comp hφ).fst_nhds (e.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto ((hg' a q k).comp hφ).snd_nhds
        ((hf' a q (k + 1)).comp hφ).snd_nhds (e.mono fun _ h => h.2)⟩
  have e1 : ∀ a q, ⨆ k, (v a q k).1 = ⨆ k, (w a q k).1 := fun a q => le_antisymm
    (iSup_le fun k => (h1 a q k).1.trans (le_iSup (fun k => (w a q k).1) _))
    (iSup_le fun k => (h2 a q k).1.trans (le_iSup (fun k => (v a q k).1) _))
  have e2 : ∀ a q, ⨆ k, (v a q k).2 = ⨆ k, (w a q k).2 := fun a q => le_antisymm
    (iSup_le fun k => (h1 a q k).2.trans (le_iSup (fun k => (w a q k).2) _))
    (iSup_le fun k => (h2 a q k).2.trans (le_iSup (fun k => (v a q k).2) _))
  have lim : ∀ (f : ℕ → C(ST1.Sphere, ST1.Sphere)) (v : StageValues),
      Tendsto (valuesOf X f T) atTop (𝓝 v) → profilesOf X f T = fun a q =>
        ((⨆ k, (v a q k).1, ⨆ k, (v a q k).1), (⨆ k, (v a q k).2, ⨆ k, (v a q k).2)) := by
    intro f v hf
    have hf' := fun a q k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf a) q) k
    funext a q
    have p1 : ∀ k, Tendsto (fun j => (placedPassage X f (T.passage a)).value j q k) atTop
        (𝓝 (v a q k).1) := fun k => (hf' a q k).fst_nhds
    have p2 : ∀ k, Tendsto (fun j => (placedLength f (T.length a)).value j q k) atTop
        (𝓝 (v a q k).2) := fun k => (hf' a q k).snd_nhds
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact iSup_congr fun k => (p1 k).liminf_eq
    · exact iSup_congr fun k => (p1 k).limsup_eq
    · exact iSup_congr fun k => (p2 k).liminf_eq
    · exact iSup_congr fun k => (p2 k).limsup_eq
  rw [lim f v hf, lim g w hg]
  funext a q
  rw [e1, e2]

end CriticalFK.P703
