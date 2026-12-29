import CriticalFK.P873Keys

/-! P873: the explicit chart of one caller, from the cuts of the node (`NodeCuts`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

/-- The explicit chart treats every step once, at one sample. No geometry. -/
def BlockSteps (x : PalmSample) : Prop :=
  ∀ (P : ℝ) (n a : S12.Address) (κ κ' : ℚ) (s : ℝ) (D : ℕ) (cuts : List Cut) (u : Seeds) c,
    1 < P → mosaicCaller x n = some c → finiteCaller x a = some c → 0 < κ → 0 < κ' → 0 < D →
    InteriorSeeds u → (∀ e ∈ cuts, ∀ lo hi, e = .time lo hi → 0 ≤ lo ∧ lo < hi) →
    CutsGood x a P κ s u cuts →
    (∀ f, jumpIndices x a (palmBlue x) κ' f = jumpIndices x a P κ f) →
    (∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) → ∃ (i : ℕ) (e : _), (jumpIndices x a P κ f)[r]? = some i ∧
      (requestTrace x a)[i]? = some e ∧ 0 < e.child.filling.1) →
    (∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs → κ * P < stepSize e.step →
      8 * D ≤ runs.length) →
    ∃ pos T, StepChart x P u n (chartBlock n κ D cuts) (kidLabels κ' cuts) pos T

/-- The same for any mark keys `g`; the clock cuts read the seeds `pull (g 0) u`. -/
def KeyedSteps (x : PalmSample) : Prop :=
  ∀ (g : ℕ → ℕ → ℕ) (P : ℝ) (n a : S12.Address) (κ κ' : ℚ) (s : ℝ) (D : ℕ) (cuts : List Cut) (u : Seeds) c,
    1 < P → mosaicCaller x n = some c → finiteCaller x a = some c → 0 < κ → 0 < κ' → 0 < D →
    InteriorSeeds u → (∀ e ∈ cuts, ∀ lo hi, e = .time lo hi → 0 ≤ lo ∧ lo < hi) →
    CutsGood x a P κ s (pull (g 0) u) cuts →
    (∀ f, jumpIndices x a (palmBlue x) κ' f = jumpIndices x a P κ f) →
    (∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) → ∃ (i : ℕ) (e : _), (jumpIndices x a P κ f)[r]? = some i ∧
      (requestTrace x a)[i]? = some e ∧ 0 < e.child.filling.1) →
    (∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs → κ * P < stepSize e.step →
      8 * D ≤ runs.length) →
    ∃ pos T, StepChart x P u n (keyedBlock g n κ D cuts) (kidLabels κ' cuts) pos T

/-- From step numbers to geometry (`P872.Gap4` at one sample). -/
def StepGeometry (x : PalmSample) : Prop :=
  ∀ (P : ℝ) (u : Seeds) (n : S12.Address) (b : Block) (K : Finset ℕ) (pos : ℕ → ℕ) (T : ℕ),
    StepChart x P u n b K pos T → ChartAt x P u n b K

variable {Ω : Type} [MeasurableSpace Ω]

/-- The explicit chart is fine if the last cut is late (`t`), the gaps and the cutoff are small
(`s`) and the rings are cut into many slices (`D`). -/
def ChartFine (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a, Present p ω a → ∀ δ : ℝ, 0 < δ → ∃ t s : ℝ, 0 < t ∧
    (∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧ 0 < s ∧
    ∀ I κ κ' cuts kid B, NodeCuts p ω a t s I κ κ' cuts kid B → ∃ D : ℕ, 0 < D ∧
      (∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs, e.step = .face side runs →
        κ * p.scale j < stepSize e.step → 8 * D ≤ runs.length) ∧
      ∀ n, Follows p ω n a → FineBlock p ω δ (keyedBlock (ownKeys n) n κ D cuts)

theorem eventually_getElem {α : Type} {l : List α} {Q : ℕ → α → ℕ → Prop}
    (h : ∀ (f : ℕ) b, l[f]? = some b → ∀ᶠ j in atTop, Q f b j) :
    ∀ᶠ j in atTop, ∀ (f : ℕ) b, l[f]? = some b → Q f b j := by
  have h1 : ∀ᶠ j in atTop, ∀ f : Fin l.length, Q f l[f] j :=
    eventually_all.mpr fun f => h f _ (List.getElem?_eq_getElem f.2)
  filter_upwards [h1] with j hj f b hb
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact hj ⟨f, hf⟩

/-- From the cuts of a node to its fine chart. -/
theorem fineChart_of {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop)
    (hx : ∀ j, KeyedSteps (p.finite j ω)) (hg : ∀ j, StepGeometry (p.finite j ω)) (hf : ChartFine p ω) {a : S12.Address}
    (ha : Present p ω a) (hex : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c)
    (I : Finset ℕ) (hN : ∀ t s : ℝ, 0 < t →
      (∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) → 0 < s →
      ∃ κ κ' cuts kid B, NodeCuts p ω a t s I κ κ' cuts kid B)
    {δ : ℝ} (hδ : 0 < δ) {n : S12.Address} (hn : Follows p ω n a) : FineChart p ω δ n a I := by
  obtain ⟨t, s, ht, htv, hs, H⟩ := hf a ha δ hδ
  obtain ⟨κ, κ', cuts, kid, B, hc⟩ := hN t s ht htv hs
  obtain ⟨D, hD, hbig, hfine⟩ := H I κ κ' cuts kid B hc
  obtain ⟨hκ, -, hκ', -⟩ := hc.pos
  -- each label has a cut
  have hcut : ∀ l ∈ kidLabels κ' cuts, ∃ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) ∧
      l = Encodable.encode (f, κ', r) := by
    intro l hl
    obtain ⟨e, he, hel⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
    cases e with
    | time lo hi => simp [cutLabel] at hel
    | jump f r => exact ⟨m, f, r, hm, (Option.some.inj hel).symm⟩
  have hfol : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) →
      Follows p ω (child n (Encodable.encode (f, κ', r))) (child a (kid m)) := by
    intro m f r hm
    filter_upwards [hn, hc.same, (hc.kids m f r hm).2] with j h1 h2 ⟨i, e, c, h3, h4, h5, h6, _⟩
    have hmc : mosaicCaller (p.finite j ω) n = some c := h1.trans h5
    have ht1 : mosaicTrace (p.finite j ω) n = requestTrace (p.finite j ω) a := by
      simp only [mosaicTrace, requestTrace, h1]
    have ht2 : mosaicJumpIndices (p.finite j ω) n (palmBlue (p.finite j ω)) κ' f =
        jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) κ' f := by
      simp only [mosaicJumpIndices, jumpIndices, ht1]
    rw [h6]
    exact mosaicCaller_jump hmc hκ' (by rw [ht2, jumpIndices_congr h2]; exact h3)
      (by rw [ht1]; exact h4)
  -- two cuts with one label have one child number: choose a cut for every label
  choose! M F R hM hl using hcut
  have hcutj : ∀ᶠ j in atTop, ∀ (m : ℕ) (e : Cut), cuts[m]? = some e → ∀ f r, e = .jump f r →
      ∃ i ev, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
        (requestTrace (p.finite j ω) a)[i]? = some ev ∧ 0 < ev.child.filling.1 := by
    refine eventually_getElem fun m e hm => ?_
    cases e with
    | time lo hi => exact Eventually.of_forall fun j f r h => by simp at h
    | jump f r =>
      filter_upwards [(hc.kids m f r hm).2] with j ⟨i, ev, c, h1, h2, _, _, h3⟩ f' r' h
      cases h
      exact ⟨i, ev, h1, h2, h3⟩
  have key : ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, ChartAt (p.finite j ω) (p.scale j) u n
      (keyedBlock (ownKeys n) n κ D cuts) (kidLabels κ' cuts) := by
    intro u hu
    filter_upwards [hn, hex, hc.good (pull (ownKeys n 0) u) (fun k => hu _), hc.same, hcutj, hbig, hP.eventually_gt_atTop 1]
      with j h1 ⟨c, h2⟩ h3 h4 h5 h6 h7
    obtain ⟨pos, T, hst⟩ := hx j (ownKeys n) _ n a κ κ' s D cuts u c h7 (h1.trans h2) h2 hκ hκ' hD hu hc.times
      h3 (jumpIndices_congr h4) (fun m f r hm => h5 m _ hm f r rfl) h6
    exact hg j _ _ _ _ _ _ _ hst
  refine ⟨keyedBlock (ownKeys n) n κ D cuts, kidLabels κ' cuts, fun l => kid (M l), keyed_named ..,
    keyed_marks ..,
    hfine n hn, key, fun l hl' => ?_, fun i hi hpi => ?_⟩
  · have h1 := hfol (M l) (F l) (R l) (hM l hl')
    rw [← hl l hl'] at h1
    exact ⟨(hc.kids _ _ _ (hM l hl')).1, h1⟩
  · obtain ⟨m, f, r, hm, rfl⟩ := hc.wanted i hi hpi
    have hmem : Encodable.encode (f, κ', r) ∈ kidLabels κ' cuts :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hm, rfl⟩)
    refine ⟨_, hmem, ?_⟩
    -- both cuts are the same jump, so the child is the same primary child
    have h1 := hl _ hmem
    have h2 := Encodable.encode_injective h1
    simp only [Prod.mk.injEq, true_and] at h2
    obtain ⟨hf', hr'⟩ := h2
    have h3 := hM _ hmem
    rw [← hf', ← hr'] at h3
    -- the same step, at one good sample, has one cut only
    obtain ⟨j, b, e, -, -, hg⟩ := (hc.good (fun _ => 1 / 2) fun _ => by norm_num).exists
    have mono : ∀ k l, k ≤ l → l ≤ cuts.length → e k ≤ e l := by
      intro k l hkl
      induction l, hkl using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ l _ ih =>
        intro hl
        obtain ⟨g1, g2, -⟩ := hg l _ (List.getElem?_eq_getElem (by omega))
        have g3 : b (l + 1) ≤ e (l + 1) := by
          cases hcl : cuts[l]'(by omega) with
          | time lo hi =>
            simp only [hcl, P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at g1
            omega
          | jump f r =>
            simp only [hcl, P872.Cut.steps, Option.map_eq_some_iff, Prod.mk.injEq] at g1
            obtain ⟨i, -, h1, h2⟩ := g1
            omega
        exact (ih (by omega)).trans (by omega)
    have uniq : ∀ k l : ℕ, k < l → cuts[k]? = some (.jump f r) → cuts[l]? = some (.jump f r) →
        False := by
      intro k l hkl hk hl
      obtain ⟨g1, -⟩ := hg k _ hk
      obtain ⟨g2, g3, -⟩ := hg l _ hl
      have h4 := Option.some.inj (g1.symm.trans g2)
      simp only [Prod.mk.injEq] at h4
      have hlen := (List.getElem?_eq_some_iff.mp hl).1
      have := mono (k + 1) l hkl hlen.le
      simp only [P872.Cut.steps, Option.map_eq_some_iff, Prod.mk.injEq] at g1
      obtain ⟨i, -, h5, h6⟩ := g1
      omega
    rcases lt_trichotomy (M (Encodable.encode (f, κ', r))) m with h | h | h
    · exact (uniq _ _ h h3 hm).elim
    · exact congrArg kid h
    · exact (uniq _ _ h hm h3).elim

end CriticalFK.P873
