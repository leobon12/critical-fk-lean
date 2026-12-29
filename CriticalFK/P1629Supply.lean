import CriticalFK.P1629Limits
import CriticalFK.P1629Unit

/-! P1629: the central ring and the fine charts of the callers as EXPLICIT blocks (`RingSupply`, `NodeSupply`, P1629Limits), at almost every sample, for random
size and for exactly n edges. The proof of `node_supply` is that of `P873.fineChart_of`, which hides the block. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01 P873
open P872 (Cut CutsGood InteriorSeeds StepChart ringBlock)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- One jump has one cut only. -/
theorem cuts_once {x : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {s : ℝ} {u : Seeds} {cuts : List Cut} (H : CutsGood x a P κ s u cuts) {f : Bool} {r : ℕ} :
    ∀ k l : ℕ, k < l → cuts[k]? = some (.jump f r) → cuts[l]? = some (.jump f r) → False := by
  obtain ⟨b, e, -, -, hg⟩ := H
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

theorem labels_nodup {κ' : ℚ} {cuts : List Cut}
    (h : ∀ (f : Bool) (r k l : ℕ), k < l → cuts[k]? = some (.jump f r) → cuts[l]? = some (.jump f r) → False) :
    (cuts.filterMap (cutLabel κ')).Nodup := by
  rw [List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
  intro k l hk hl hkl s hs t ht hst
  subst hst
  cases hck : cuts[k] with
  | time lo hi => rw [hck] at hs; cases hs
  | jump f r =>
    cases hcl : cuts[l] with
    | time lo hi => rw [hcl] at ht; cases ht
    | jump f' r' =>
      rw [hck] at hs
      rw [hcl] at ht
      have e := Encodable.encode_injective (Option.some.inj (hs.trans ht.symm))
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h f r k l hkl (by rw [List.getElem?_eq_getElem hk, hck]) (by rw [List.getElem?_eq_getElem hl, hcl])

/-- From the cuts of a node to its explicit fine chart. -/
theorem node_supply (hP : Tendsto p.scale atTop atTop)
    (hx : ∀ j, KeyedSteps (p.finite j ω)) (hg : ∀ j, StepGeometry (p.finite j ω)) (hf : ChartFine p ω) {a : S12.Address}
    (ha : Present p ω a) (hex : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c)
    (I : Finset ℕ) (hN : ∀ t s : ℝ, 0 < t →
      (∀ v, (p.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) → 0 < s →
      ∃ κ κ' cuts kid B, NodeCuts p ω a t s I κ κ' cuts kid B)
    {δ : ℝ} (hδ : 0 < δ) {n : S12.Address} (hn : Follows p ω n a) :
    ∃ κ κ' D cuts num, Chart p ω n a κ κ' D cuts num ∧ FineBlock p ω δ (keyedBlock (ownKeys n) n κ D cuts) ∧
      ∀ i ∈ I, Present p ω (child a i) → ∃ s ∈ kidLabels κ' cuts, num s = i := by
  obtain ⟨t, s, ht, htv, hs, H⟩ := hf a ha δ hδ
  obtain ⟨κ, κ', cuts, kid, B, hc⟩ := hN t s ht htv hs
  obtain ⟨D, hD, hbig, hfine⟩ := H I κ κ' cuts kid B hc
  obtain ⟨hκ, -, hκ', -⟩ := hc.pos
  have hcut : ∀ l ∈ kidLabels κ' cuts, ∃ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) ∧
      l = Encodable.encode (f, κ', r) := by
    intro l hl
    obtain ⟨e, he, hel⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
    cases e with
    | time lo hi => simp [cutLabel] at hel
    | jump f r => exact ⟨m, f, r, hm, (Option.some.inj hel).symm⟩
  have trace : ∀ j, mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a → mosaicTrace (p.finite j ω) n = requestTrace (p.finite j ω) a := by
    intro j h1
    simp only [mosaicTrace, requestTrace, h1]
  have hfol : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) →
      Follows p ω (child n (Encodable.encode (f, κ', r))) (child a (kid m)) := by
    intro m f r hm
    filter_upwards [hn, hc.same, (hc.kids m f r hm).2] with j h1 h2 ⟨i, e, c, h3, h4, h5, h6, _⟩
    have hmc : mosaicCaller (p.finite j ω) n = some c := h1.trans h5
    have ht1 := trace j h1
    have ht2 : mosaicJumpIndices (p.finite j ω) n (palmBlue (p.finite j ω)) κ' f =
        jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) κ' f := by
      simp only [mosaicJumpIndices, jumpIndices, ht1]
    rw [h6]
    exact mosaicCaller_jump hmc hκ' (by rw [ht2, jumpIndices_congr h2]; exact h3)
      (by rw [ht1]; exact h4)
  have uniq : ∀ (f : Bool) (r k l : ℕ), k < l → cuts[k]? = some (.jump f r) → cuts[l]? = some (.jump f r) → False := by
    intro f r
    obtain ⟨j, hj⟩ := (hc.good (fun _ => 1 / 2) fun _ => by norm_num).exists
    exact cuts_once hj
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
  refine ⟨κ, κ', D, cuts, fun l => kid (M l), ⟨⟨hκ, hκ', hD⟩, labels_nodup uniq, ?_, fun u hu => ?_, fun l hl' => ?_⟩, hfine n hn, fun i hi hpi => ?_⟩
  · filter_upwards [hn, hc.same] with j h1 h2 f
    have ht1 := trace j h1
    have := jumpIndices_congr h2 (f := f)
    simpa only [mosaicJumpIndices, jumpIndices, ht1] using this
  · filter_upwards [hn, hex, hc.good (pull (ownKeys n 0) u) (fun k => hu _), hc.same, hcutj, hbig, hP.eventually_gt_atTop 1]
      with j h1 ⟨c, h2⟩ h3 h4 h5 h6 h7
    obtain ⟨pos, T, hst⟩ := hx j (ownKeys n) _ n a κ κ' s D cuts u c h7 (h1.trans h2) h2 hκ hκ' hD hu hc.times
      h3 (jumpIndices_congr h4) (fun m f r hm => h5 m _ hm f r rfl) h6
    exact hg j _ _ _ _ _ _ _ hst
  · have h1 := hfol (M l) (F l) (R l) (hM l hl')
    rw [← hl l hl'] at h1
    exact ⟨(hc.kids _ _ _ (hM l hl')).1, h1⟩
  · obtain ⟨m, f, r, hm, rfl⟩ := hc.wanted i hi hpi
    have hmem : Encodable.encode (f, κ', r) ∈ kidLabels κ' cuts :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hm, rfl⟩)
    refine ⟨_, hmem, ?_⟩
    have h1 := hl _ hmem
    have h2 := Encodable.encode_injective h1
    simp only [Prod.mk.injEq, true_and] at h2
    obtain ⟨hf', hr'⟩ := h2
    have h3 := hM _ hmem
    rw [← hf', ← hr'] at h3
    rcases lt_trichotomy (M (Encodable.encode (f, κ', r))) m with h | h | h
    · exact (uniq _ _ _ _ h h3 hm).elim
    · exact congrArg kid h
    · exact (uniq _ _ _ _ h hm h3).elim

/-- `P872.ring_chart` with its block. -/
theorem ring_explicit (hscale : Tendsto p.scale atTop atTop)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair)) {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 L))
    (hr : P872.RingMesh p ω) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, 0 < N ∧ ∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
      RingAt (p.finite j ω) (p.scale j) u (ringBlock N) ∧ P872.BlockSmall p ω δ j u (ringBlock N) := by
  obtain ⟨⟨s, hs, hsl⟩, -⟩ := hr δ hδ
  obtain ⟨N, hNL⟩ := exists_nat_gt (6 * L / s)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hNL
  have hN : 0 < N := by exact_mod_cast hN'
  refine ⟨N, hN, fun u hu => ?_⟩
  filter_upwards [hsl, hscale.eventually_gt_atTop (max (2 / s) (4 * N / L)),
    hlim.eventually (lt_mem_nhds (show L / 2 < L by linarith)),
    hlim.eventually (gt_mem_nhds (show L < 2 * L by linarith))] with j h1 h2 h3 h4
  have hs1 : 2 / s < p.scale j := (le_max_left _ _).trans_lt h2
  have hs2 : 4 * N / L < p.scale j := (le_max_right _ _).trans_lt h2
  have hP : 0 < p.scale j := lt_trans (by positivity) hs1
  rw [lt_div_iff₀ hP] at h3
  rw [div_lt_iff₀ hP] at h4
  rw [div_lt_iff₀ hL] at hs2
  rw [div_lt_iff₀ hs] at hs1
  rw [div_lt_iff₀ hs] at hNL
  have hk : 2 * N ≤ palmBlue (p.finite j ω) := by
    have : (2 : ℝ) * N ≤ palmBlue (p.finite j ω) := by nlinarith
    exact_mod_cast this
  obtain ⟨e1, e2⟩ := P872.ring_at hP (hcut j) hu hN hk
  refine ⟨e1, fun i r hi => ?_⟩
  obtain ⟨lo, hi', hcell, hle⟩ := e2 i r hi
  rw [hcell]
  refine h1 lo hi' (hle.trans ?_)
  have h5 : (palmBlue (p.finite j ω) : ℝ) * (3 / (2 * N)) ≤ 3 * L * p.scale j / N := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hN']
    nlinarith
  have h6 : 3 * L * p.scale j / N ≤ s * p.scale j / 2 := by
    rw [div_le_div_iff₀ hN' two_pos]
    nlinarith
  nlinarith

/-- **The supplies at almost every sample.** -/
theorem supplies (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, Sample p ω ∧ RingSupply p ω ∧ NodeSupply p ω := by
  rcases hp with hp | ⟨n, hp⟩
  · have hp' : IsMarkedPrimaryExtraction p := ⟨hp, hm⟩
    filter_upwards [supply_ae CriticalFK.P1153.Gap1_of hp', P872.finite_ae hp P872.palm_ae, CriticalFK.P1153.Gap1_of Ω p hp',
      P872.labels_of_marked hp', P872.mesh_of_marked hp', hp.2.2.1.2.2.1, early_ae (requests_of_marked hp')]
      with ω ⟨hS, _⟩ h1 h3 h7 h8 h11 h13
    obtain ⟨⟨root, hr⟩, hL, -⟩ := h11
    refine ⟨hS, fun δ hδ => ?_, fun δ hδ a ha I n hn => ?_⟩
    · obtain ⟨N, hN, c⟩ := ring_explicit hS.scale (fun j => (h1 j).1) hL (P872.blue_limit hS.scale (fun j => (h1 j).1) hr (h7 []).2.2.2) h8.2.2.1 hδ
      exact ⟨N, hN, fun u hu => (c u hu).mono fun j hj => hj.2, fun u hu => (c u hu).mono fun j hj => hj.1⟩
    · obtain ⟨v, hv⟩ := ha
      exact node_supply hS.scale (fun j => keyedSteps _) (fun j P u n b K pos T h => P872.Gap4_of _ P u n b K pos T (h1 j).2 h)
        (chartFine_of hS.scale hS.flags h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1) ⟨v, hv⟩ (P874.node_limit hv (h7 a).2.2.2).2 I
        (fun t s ht htv hs => nodeCuts_of hS h13 (fun a v hv t s => h3 a v hv t s) hv I ht (htv v hv) hs) hδ hn
  · have hP := unit_scale hp
    have hS := unit_supply hp hm
    have hcut := unit_cut hp
    obtain ⟨-, -, -, hD, -, -, -, -, hlab, hexp, -, hreq, -⟩ := hp
    filter_upwards [hS, hcut, hlab, hexp, hD.2.2.1, hreq, early_ae hreq] with ω ⟨hS, _⟩ h1 h7 h8 h11 h13 h14
    have hnode := fun a => (h7 a).2.2.2
    obtain ⟨⟨root, hr⟩, hL, -⟩ := h11
    have hblue := P872.blue_limit hP (fun j => (h1 j).1) hr (hnode [])
    refine ⟨hS, fun δ hδ => ?_, fun δ hδ a ha I n hn => ?_⟩
    · obtain ⟨N, hN, c⟩ := ring_explicit hP (fun j => (h1 j).1) hL hblue h8.2.2.1 hδ
      exact ⟨N, hN, fun u hu => (c u hu).mono fun j hj => hj.2, fun u hu => (c u hu).mono fun j hj => hj.1⟩
    · obtain ⟨v, hv⟩ := ha
      exact node_supply hP (fun j => keyedSteps _) (fun j P u n b K pos T h => P872.Gap4_of _ P u n b K pos T (h1 j).2 h)
        (chartFine_of hP hS.flags h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1) ⟨v, hv⟩ (P874.node_limit hv (hnode a)).2 I
        (fun t s ht htv hs => nodeCuts_of hS h14 (fun a v hv t s ht htv hs =>
          P1153.stabilize hP hnode h8.2.2.2.1 hL hblue (P1153.requested hnode h13) hv (h8.2.1 a 1 one_pos v hv).1 ht htv hs) hv I ht (htv v hv) hs)
        hδ hn

end CriticalFK.P1629
#print axioms CriticalFK.P1629.supplies
