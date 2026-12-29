import CriticalFK.P1792Node
import CriticalFK.P1629Supply
import CriticalFK.P1630Defs
import CriticalFK.P1629Compiler

/-! P1792: `P1629.Gap1`: the chart of a present caller whose cuts are exactly the given bridges, in the order of time. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1792
open I01 P873 P1153
open P872 (Cut InteriorSeeds StepChart ringBlock)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The name of the bridge child at the time `τ`. -/
def label (κ' : ℚ) (g : ℝ≥0 → ℝ) (J : Finset ℝ≥0) (τ : ℝ≥0) : ℕ := Encodable.encode (false, κ', rk g J τ)

theorem label_inj {κ' : ℚ} {g : ℝ≥0 → ℝ} {J : Finset ℝ≥0} {τ τ' : ℝ≥0} (h : τ ∈ J) (h' : τ' ∈ J) (hg : g τ < 0) (hg' : g τ' < 0)
    (hl : label κ' g J τ = label κ' g J τ') : τ = τ' := by
  have h1 := Encodable.encode_injective hl
  simp only [Prod.mk.injEq, true_and] at h1
  exact rk_inj h h' (by rw [decide_eq_false hg.not_gt, decide_eq_false hg'.not_gt]) h1

theorem labels_eq (κ' : ℚ) (g : ℝ≥0 → ℝ) (J S : Finset ℝ≥0) :
    (bridgeCuts g J S).filterMap (cutLabel κ') = S.sort.map (label κ' g J) := by
  unfold bridgeCuts
  induction S.sort with
  | nil => rfl
  | cons τ l ih => simpa [cutLabel, label] using ih

theorem mem_labels {κ' : ℚ} {g : ℝ≥0 → ℝ} {J S : Finset ℝ≥0} {s : ℕ} :
    s ∈ kidLabels κ' (bridgeCuts g J S) ↔ ∃ τ ∈ S, label κ' g J τ = s := by
  simp [kidLabels, labels_eq]

/-- **The bridge charts at one sample.** -/
theorem supply_at (H : Sample p ω) (hb : RingBalance p ω) (hlife : ∀ a v, (p.limit ω).tree a = .inr v → life v ≠ ⊤)
    {L : ℝ} (hL : 0 < L) (hblue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 L))
    (hreq : ∀ a i, (∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (child a i) = some c) → Requested p ω a i)
    (hE : ∀ a i, Present p ω (child a i) → ∃ t ε, Early p ω a i t ε) : P1629.BridgeSupply p ω := by
  rintro a ⟨v, hv⟩ I hI n hn
  have hP := H.scale
  have hl0 := hlife a v hv
  obtain ⟨hcall, hlen, -⟩ := node_parts hP hv (H.node a) hl0
  set g := G (path v)
  set K : ℝ≥0 := ((life v).toReal + 2).toNNReal
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R :=
    fun ε hε => matched_ev hP hv (H.node a) hl0 hb hε
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite := fun η hη => finite_big _ K hη
  -- the times of the wanted bridges
  have htime : ∀ i ∈ I, ∃ τ ≤ K, g τ < 0 ∧ (τ : ℝ) < (life v).toReal ∧ Hits p ω a g K i τ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hI i hi
    obtain ⟨t, ε, he⟩ := hE a i h1
    obtain ⟨τ, q1, q2, q3, q4⟩ := bridge_time hP hM hfin
      (hreq a i ((H.alive h1).mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩).frequently) (H.alive h1) h2 he
    refine ⟨τ, q1, q2, ?_, q4⟩
    have h3 := ENNReal.toReal_strict_mono hl0 (he.2.1 v hv)
    rw [ENNReal.toReal_ofReal (τ.2.trans q3)] at h3
    exact q3.trans_lt h3
  choose! θ t1 t2 t3 t4 using htime
  set S := I.image θ with hSd
  have hS' : ∀ τ ∈ S, ∃ i ∈ I, θ i = τ := fun τ hτ => Finset.mem_image.mp hτ
  -- one cutoff below all of them
  obtain ⟨s, hs, hs'⟩ := margin S fun τ => |g τ|
  obtain ⟨κ, hκ, hκs, hne⟩ := cutoff_exists hfin hs
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hSep⟩ := sep_exists hfin hκ' hne
  have hneg : ∀ τ ∈ S, g τ < 0 := by rintro τ hτ; obtain ⟨i, hi, rfl⟩ := hS' τ hτ; exact t2 i hi
  have hSJ : S ⊆ J := by
    intro τ hτ
    have h1 := hs' τ hτ (abs_pos.mpr (hneg τ hτ).ne)
    obtain ⟨i, hi, rfl⟩ := hS' τ hτ
    exact ((hSep _ le_rfl).mem _).mpr ⟨t1 i hi, by linarith⟩
  have hpos : ∀ τ ∈ S, 0 < τ := by
    refine fun τ hτ => pos_iff_ne_zero.mpr ?_
    rintro rfl
    have := hneg 0 hτ
    rw [show g 0 = 0 from G_zero _] at this
    exact lt_irrefl _ this
  have hlt : ∀ τ ∈ S, (τ : ℝ) < (life v).toReal := by rintro τ hτ; obtain ⟨i, hi, rfl⟩ := hS' τ hτ; exact t3 i hi
  have hΛ : 0 < (life v).toReal := ENNReal.toReal_pos (H.life a v hv).ne' hl0
  have hsteps := steps_ev hP hM hΛ hlen hε₀ hSep hSJ hneg hpos hlt
  -- the unit of the blue length
  have hgap : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
      ε₀ / 2 ≤ abs ((stepSize e.step : ℝ) / p.scale j - κ) := by
    filter_upwards [hM _ (half_pos hε₀)] with j ⟨R, M⟩ e he
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    exact size_gap M (fun τ hτ => by linarith [(hSep _ le_rfl).gap τ hτ]) hi
  obtain ⟨q, hq, hqev⟩ := blue_cutoff hP hκ' hL hblue (half_pos hε₀) hgap
  -- the jumps in the finite traces
  have hjump : ∀ i ∈ I, ∀ᶠ j in atTop, ∃ l e c, (jumpIndices (p.finite j ω) a (p.scale j) κ false)[rk g J (θ i)]? = some l ∧
      (requestTrace (p.finite j ω) a)[l]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := by
    intro i hi
    obtain ⟨ε, h0, h⟩ := t4 i hi
    filter_upwards [hM _ (lt_min h0 hε₀), h _ (min_le_left ε ε₀), hP.eventually_gt_atTop 0] with j ⟨R, M⟩ h1 h2
    obtain ⟨l, e, c, q1, q2⟩ := h1 R M
    have h3 := jump_rank M (hSep _ (min_le_right ε ε₀)) h2 q1 (hSJ (Finset.mem_image_of_mem θ hi))
    rw [decide_eq_false (t2 i hi).not_gt] at h3
    exact ⟨l, e, c, h3, q2⟩
  have trace : ∀ j, mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a →
      mosaicTrace (p.finite j ω) n = requestTrace (p.finite j ω) a := fun j h1 => by
    simp only [mosaicTrace, requestTrace, h1]
  have hfol : ∀ i ∈ I, Follows p ω (child n (label q g J (θ i))) (child a i) := by
    intro i hi
    filter_upwards [hn, hqev, hjump i hi] with j h1 h2 ⟨l, e, c, h3, h4, h5, h6, _⟩
    have ht1 := trace j h1
    have ht2 : mosaicJumpIndices (p.finite j ω) n (palmBlue (p.finite j ω)) q false =
        jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) q false := by
      simp only [mosaicJumpIndices, jumpIndices, ht1]
    rw [h6]
    exact mosaicCaller_jump (h1.trans h5) hq (by rw [ht2, jumpIndices_congr h2]; exact h3) (by rw [ht1]; exact h4)
  have hbig : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs, e.step = .face side runs →
      (κ : ℝ) * p.scale j < stepSize e.step → 8 * 1 ≤ runs.length := by
    filter_upwards [hb a (κ / 2) (by positivity), hP.eventually_ge_atTop (16 / κ), hP.eventually_gt_atTop 0]
      with j h1 h2 h3 e he side runs hst hlt
    have h4 := abs_lt.mp (h1 e he side runs hst)
    rw [div_le_iff₀ hκ'] at h2
    rw [hst] at hlt
    simp only [stepSize, Nat.cast_max, lt_max_iff] at hlt
    have h5 : (8 : ℝ) ≤ runs.length := by rcases hlt with h | h <;> nlinarith
    exact_mod_cast h5
  let num : ℕ → ℕ := fun s => if h : ∃ i ∈ I, label q g J (θ i) = s then h.choose else 0
  have hnum : ∀ i ∈ I, num (label q g J (θ i)) = i := by
    intro i hi
    have h : ∃ i' ∈ I, label q g J (θ i') = label q g J (θ i) := ⟨i, hi, rfl⟩
    obtain ⟨h1, h2⟩ := h.choose_spec
    simp only [num, dite_eq_left h]
    have h3 := label_inj (hSJ (Finset.mem_image_of_mem θ h1)) (hSJ (Finset.mem_image_of_mem θ hi)) (t2 _ h1) (t2 i hi) h2
    have h4 := t4 _ h1
    rw [h3] at h4
    exact Hits.unique hM h4 (t4 i hi)
  have hlab : ∀ s, s ∈ kidLabels q (bridgeCuts g J S) ↔ ∃ i ∈ I, label q g J (θ i) = s := fun s => by
    rw [mem_labels]; simp [hSd]
  refine ⟨κ, q, bridgeCuts g J S, num, ⟨⟨hκ, hq, one_pos⟩, ?_, ?_, fun u hu => ?_, fun s hs => ?_⟩, fun c hc => ?_,
    fun i hi => ⟨_, (hlab _).mpr ⟨i, hi, rfl⟩, hnum i hi⟩⟩
  · rw [labels_eq]
    refine List.Nodup.map_on (fun τ hτ τ' hτ' h => ?_) (Finset.sort_nodup _ _)
    rw [Finset.mem_sort] at hτ hτ'
    exact label_inj (hSJ hτ) (hSJ hτ') (hneg τ hτ) (hneg τ' hτ') h
  · filter_upwards [hn, hqev] with j h1 h2 f
    have := jumpIndices_congr h2 (f := f)
    simpa only [mosaicJumpIndices, jumpIndices, trace j h1] using this
  · have hj : ∀ᶠ j in atTop, ∀ i ∈ I, _ := (eventually_all_finset I).mpr hjump
    filter_upwards [hn, hcall, hsteps, hqev, hj, hbig, hP.eventually_gt_atTop 1]
      with j h1 ⟨c, h2⟩ ⟨b, e, e0, e1, e2⟩ h4 h5 h6 h7
    obtain ⟨pos, T, hst⟩ := keyed_steps (p.finite j ω) (ownKeys n) (p.scale j) n a κ q 1 (bridgeCuts g J S) u c h7
      (h1.trans h2) h2 hκ hq one_pos hu (fun c hc lo hi h => by
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hc
        obtain ⟨τ, -, -, h'⟩ := bridgeCuts_get hm
        rw [h] at h'; cases h') e0 e1 (fun m c hc => ⟨(e2 m c hc).1 _, (e2 m c hc).2⟩) (jumpIndices_congr h4)
      (fun m f r hm => by
        obtain ⟨τ, hτ, -, h'⟩ := bridgeCuts_get hm
        cases h'
        obtain ⟨i, hi, rfl⟩ := hS' τ hτ
        obtain ⟨l, e, c, q1, q2, -, -, q3⟩ := h5 i hi
        exact ⟨l, e, q1, q2, q3⟩) h6
    exact P872.Gap4_of _ _ _ _ _ _ _ _ (H.cut j).2 hst
  · obtain ⟨i, hi, rfl⟩ := (hlab s).mp hs
    rw [hnum i hi]
    exact ⟨(hI i hi).1, hfol i hi⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hc
    obtain ⟨τ, -, -, h'⟩ := bridgeCuts_get hm
    exact ⟨_, h'⟩

/-- **Small nodes, bridges only.** -/
theorem Gap1_of : CriticalFK.P1629.Gap1 := by
  intro Ω _ p hp
  have hsup : ∀ᵐ ω ∂p.law, Sample p ω := by
    rcases hp with h | ⟨n, h, hm⟩
    · exact (P1629.supplies (.inl h.1) h.2).mono fun ω h => h.1
    · exact (P1629.supplies (.inr ⟨n, h⟩) hm).mono fun ω h => h.1
  have hreq : PrimaryRequests p := by
    rcases hp with h | ⟨n, h, -⟩
    · exact h.1.2.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
      exact h
  have hroot : ∀ᵐ ω ∂p.law, 0 < (p.limit ω).perimeter [] := by
    rcases hp with h | ⟨n, h, -⟩
    · exact h.1.2.2.1.2.2.1.mono fun ω h => h.2.1
    · exact h.2.2.2.1.2.2.1.mono fun ω h => h.2.1
  filter_upwards [hsup, hp.mesh, hreq, early_ae hreq, hroot] with ω H h1 h2 h3 h4
  obtain ⟨v, hv⟩ := H.present
  exact supply_at H h1.2.2.2.1 (fun a v hv => (h1.2.1 a 1 one_pos v hv).1) h4 (P1153.blue_limit H.scale hv (H.node []))
    (P1153.requested H.node h2) h3

end CriticalFK.P1792
#print axioms CriticalFK.P1792.Gap1_of
