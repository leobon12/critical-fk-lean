import CriticalFK.P2014Kind
import CriticalFK.P2014Birth
import CriticalFK.P1925Plan

/-! P2014. **The sides fix the kind** (`P1925.Gap1`). Near a typical scale all charts have the same numbers of large steps (`count_near`), so they agree in the
order of the cuts, the matching of the children and the ranks (`core_two`, `rank_two`). The births of the callers which are kept whole: two sequences of
charts with different births, taken in turn, are one row, along which births settle (`birth_settles`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2014
open I01 P1402 P1893 P1986
open P1302 (callers readsTarget)
open P1751 (requests)
open P1923 (lin lin_continuous keyForm centralForm isUp cutoffs Apart)
open P1960 (sizeForm cutForm forms)

variable {c : FiniteChartCode} {s : ChartScales} {P : ℕ → ℝ}

theorem rat_cut (j : ℕ) (κ : ℚ) : Ratl (cutForm c j κ) := (rat_size j).sub (rat_central.smul κ)

theorem rat_forms : ∀ w ∈ forms c, Ratl w := by
  rintro w (rfl | ⟨⟨j, κ⟩, -, rfl⟩ | ⟨⟨i, j⟩, -, rfl⟩)
  · exact rat_central
  · exact rat_cut j κ
  · exact (Ratl.key _).sub (Ratl.key _)

/-- The cutoffs in the names of the callers, in the unit of the central ring. -/
theorem thr_name (G : Generic c s) (h0 : 0 < lin c (centralForm c) s) {κ : ℚ} (hκ : κ ∈ cutoffs c) : Thr c s fun s' => κ * lin c (centralForm c) s' where
  cont := continuous_const.mul (lin_continuous c _)
  pos := mul_pos (by exact_mod_cast hκ.1) h0
  leap i hi a t ht := ((G.leaps i hi a t).2 ht).2 κ hκ
  size j r hj hr h := by
    refine gen_ne G (rat_cut j κ) (P1960.cut_ne hj hr κ) 0 ?_
    rw [cutForm, P1960.lin_sub, P1960.lin_smul, h]; simp

/-- The cutoffs of the requests. -/
theorem thr_request (G : Generic c s) {i : ℕ} {r : MosaicRequest} (hi : (requests c)[i]? = some r) (hr : r.isJump = true) (h0 : 0 < cutoff r) : Thr c s fun _ => (cutoff r : ℝ) where
  cont := continuous_const
  pos := by exact_mod_cast h0
  leap i' hi' a t ht := ((G.leaps i' hi' a t).2 ht).1 _ ⟨r, List.mem_of_getElem? hi, by cases r <;> simp_all [MosaicRequest.isJump, cutoff]⟩ h0
  size j r' hj hr' := by
    refine gen_ne G (rat_size j) ?_ _
    have := P1960.cut_ne hj hr' 0
    simpa [cutForm] using this

/-- The numbers which all charts near s have. -/
structure Dat (c : FiniteChartCode) (N : ℚ → Bool → ℕ → ℕ) (N' : ℕ → ℕ → ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  apart : Apart c P m x
  name : ∀ κ ∈ cutoffs c, ∀ up i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) → seg c P m x i r (large x r.address (κ * palmBlue x) up) = N κ up i
  request : ∀ (j : ℕ) (q : MosaicRequest), (requests c)[j]? = some q → q.isJump = true → ∀ i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
    seg c P m x i r (large x r.address (cutoff q * P) (isUp q)) = N' j i

theorem cutoff_pos {P : ℝ} {m : MosaicMarks} {x : PalmSample} (H : H22.Whole c P m x) {i : ℕ} {r : MosaicRequest} (hi : (requests c)[i]? = some r) (hr : r.isJump = true) : 0 < cutoff r := by
  have hv := (P1752.piece_valid H.1 hi).1.2.2.2
  rw [P562.readMosaicPiece_request] at hv
  cases r <;> first | (cases hr; done) | exact hv.1

/-- **One set of numbers near s.** -/
theorem dat_near (hc : c.Separable) (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (G : Generic c s) :
    ∃ N N', Whl c P s fun j m x => Dat c N N' (P j) m x := by
  have hf : ∀ w ∈ forms c, lin c w s ≠ 0 := fun w hw => by simpa using gen_ne G (rat_forms w hw) (P1960.forms_ne hc w hw) 0
  have ef : ∀ᶠ q : ℕ × ChartScales in atTop ×ˢ 𝓝 s, ∀ w ∈ forms c, lin c w q.2 ≠ 0 := (Filter.eventually_all_finite (P1960.forms_finite c)).2 fun w hw =>
    tendsto_snd.eventually ((lin_continuous c w).continuousAt.eventually_ne (hf w hw))
  have blue : ∀ {j m x}, H22.Whole c (P j) m x → P j * lin c (centralForm c) (keyScales c (P j) (rawChartKey c x (P j) m)) = palmBlue x := fun {j m x} H => by
    rw [P1960.lin_central H.1]; have := hP j; field_simp
  have h1 : ∀ κ : ℚ, ∀ up : Bool, ∃ N : ℕ → ℕ, κ ∈ cutoffs c → Whl c P s fun j m x => ∀ i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
      seg c (P j) m x i r (large x r.address (κ * palmBlue x) up) = N i := fun κ up => by
    by_cases hκ : κ ∈ cutoffs c
    swap
    · exact ⟨0, fun h => absurd h hκ⟩
    rcases lt_or_gt_of_ne (hf _ (.inl rfl)) with h0 | h0
    · refine ⟨0, fun _ => ?_⟩
      have e1 := (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s)).eventually ((lin_continuous c (centralForm c)).continuousAt.eventually_lt_const h0)
      refine e1.mono fun q h m x H hq => absurd h (not_lt.2 ?_)
      have h2 := blue H
      rw [hq] at h2
      have h3 : 0 < P q.1 := by linarith [hP q.1]
      by_contra h4
      push Not at h4
      have : P q.1 * lin c (centralForm c) q.2 < 0 := mul_neg_of_pos_of_neg h3 h4
      rw [h2] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg _))
    · obtain ⟨N, hN⟩ := count_near hP ht G (thr_name G h0 hκ) up
      refine ⟨N, fun _ => hN.mono fun q h m x H hq i r hi hr => ?_⟩
      rw [← h m x H hq i r hi hr, ← blue H]
      congr 2; ring
  choose N hN using h1
  have h2 : ∀ j : ℕ, ∃ N' : ℕ → ℕ, Whl c P s fun j' m x => ∀ q, (requests c)[j]? = some q → q.isJump = true → ∀ i r, (P1752.reqs c)[i]? = some r →
      (r.isSweep = true ∨ r.isJump = true) → seg c (P j') m x i r (large x r.address (cutoff q * P j') (isUp q)) = N' i := fun j => by
    rcases hj : (requests c)[j]? with _ | q
    · exact ⟨0, .of_forall fun _ m x _ _ q h => by simp at h⟩
    by_cases hq : q.isJump = true
    swap
    · exact ⟨0, .of_forall fun _ m x _ _ q' h h' => by cases h; exact absurd h' hq⟩
    by_cases h0 : 0 < cutoff q
    · obtain ⟨N', hN'⟩ := count_near hP ht G (thr_request G hj hq h0) (isUp q)
      refine ⟨N', hN'.mono fun z h m x H hz q' h1 _ i r hi hr => ?_⟩
      cases h1
      rw [← h m x H hz i r hi hr, mul_comm]
    · exact ⟨0, .of_forall fun _ m x H _ => absurd (cutoff_pos H hj hq) h0⟩
  choose N' hN' using h2
  have e1 := (Filter.eventually_all_finite (P1960.cutoffs_finite c)).2 fun κ hκ => Filter.eventually_all.2 fun up => hN κ up hκ
  have e2 := (Filter.eventually_all_finite (Set.finite_Iio (requests c).length)).2 fun j _ => hN' j
  refine ⟨N, N', ?_⟩
  filter_upwards [ef, e1, e2] with q g1 g2 g3 m x H hq
  refine ⟨P1960.apart_of H fun i j a ε ε' hi hj hij => ?_, fun κ hκ up => g2 κ hκ up m x H hq,
    fun j r hj hr => g3 j (List.getElem?_eq_some_iff.1 hj).1 m x H hq r hj hr⟩
  rw [hq]
  exact g1 _ (.inr (.inr ⟨(i, j), ⟨hij, ⟨a, ε, hi⟩, a, ε', hj⟩, rfl⟩))

/-- A chart with these numbers and given sides. -/
structure Has (c : FiniteChartCode) (N : ℚ → Bool → ℕ → ℕ) (N' : ℕ → ℕ → ℕ) (σ : List (List F14.Side)) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  one : 1 < P
  draft : Draft c P m x
  code : codeAt c P m x = c
  dat : Dat c N N' P m x
  side : (H22.layout c P m x).map Prod.fst = σ

variable {N : ℚ → Bool → ℕ → ℕ} {N' : ℕ → ℕ → ℕ} {σ : List (List F14.Side)}

theorem whole_of {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) (h : codeAt c P m x = c) : H22.Whole c P m x := ⟨⟨D.1, h⟩, D.2.2.1⟩

theorem Has.core (hc : c.Separable) {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} (h : Has c N N' σ P m x) (h' : Has c N N' σ P' m' y) :
    Core c P m x P' m' y :=
  core_two hc h.one h'.one h.draft h'.draft (whole_of h.draft h.code) (whole_of h'.draft h'.code) h.dat.apart h'.dat.apart (h'.side.trans h.side.symm)
    fun κ hκ up i r hi hr => (h.dat.name κ hκ up i r hi hr).trans (h'.dat.name κ hκ up i r hi hr).symm

theorem Has.rank {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} (h : Has c N N' σ P m x) (h' : Has c N N' σ P' m' y) : m'.2 = m.2 :=
  rank_two h.draft h'.draft (whole_of h.draft h.code) (whole_of h'.draft h'.code) h.dat.apart
    fun j q hj hq i r hi hr => (h.dat.request j q hj hq i r hi hr).trans (h'.dat.request j q hj hq i r hi hr).symm

/-- Two sequences of integers without relations, taken in turn. -/
theorem free_mix {Q Q' : ℕ → ℝ} {M M' : ℕ → MosaicMarks} {X X' : ℕ → PalmSample} (F : Free Q (RR c Q M X ∅) (lims c s))
    (F' : Free Q' (RR c Q' M' X' ∅) (lims c s)) : Free (inter Q Q') (RR c (inter Q Q') (inter M M') (inter X X') ∅) (lims c s) where
  scale := inter_tendsto F.scale F'.scale
  lim i := (inter_tendsto (F.lim i) (F'.lim i)).congr (inter_all (fun j => by simp only [inter_even, RR]) fun j => by simp only [inter_odd, RR])
  free := F.free

/-- **The births near s.** -/
theorem birth_near (hc : c.Separable) (bound : ℕ) (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop) (G : Generic c s) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ σ m x m' x', boundedChartMarks c bound m → boundedChartMarks c bound m' →
      KeyTypical c (P j) (keyOf c (P j) m x) → KeyTypical c (P j') (keyOf c (P j') m' x') → keyScales c (P j) (keyOf c (P j) m x) ∈ V →
      keyScales c (P j') (keyOf c (P j') m' x') ∈ V → Has c N N' σ (P j) m x → Has c N N' σ (P j') m' x' → ∀ a ∈ callers c, poolBirth x' a = poolBirth x a := by
  by_contra hn
  push Not at hn
  obtain ⟨B, hB⟩ := (𝓝 s).exists_antitone_basis
  have h1 : ∀ n : ℕ, ∃ V, IsOpen V ∧ s ∈ V ∧ V ⊆ B n := fun n => by
    obtain ⟨V, g1, g2, g3⟩ := mem_nhds_iff.1 (hB.mem n); exact ⟨V, g2, g3, g1⟩
  choose V v1 v2 v3 using h1
  have h2 := fun n => hn (V n) (v1 n) (v2 n) n
  choose J hJ J' hJ' σ M X M' X' b1 b2 t1 t2 k1 k2 g1 g2 a ha hne using h2
  -- all charts of one kind, one caller
  obtain ⟨φ, f1, f2⟩ := kinds bound (fun i => P (J i)) M X b1
  obtain ⟨ψ, p1, p2⟩ := kinds bound (fun i => P (J' (φ i))) (fun i => M' (φ i)) (fun i => X' (φ i)) fun i => b2 _
  obtain ⟨χ, q1, q2⟩ := subseq_of_finite (fun i => a (φ (ψ i))) (callers c).finite_toSet fun i => ha _
  set θ : ℕ → ℕ := fun i => φ (ψ (χ i))
  have hθ : Tendsto θ atTop atTop := (f1.comp (p1.comp q1)).tendsto_atTop
  have near : ∀ {K : ℕ → ChartScales}, (∀ n, K n ∈ V n) → Tendsto (fun i => K (θ i)) atTop (𝓝 s) := fun h => (hB.tendsto fun n => v3 n (h n)).comp hθ
  have up : ∀ {K : ℕ → ℕ}, (∀ n, n ≤ K n) → Tendsto (fun i => P (K (θ i))) atTop atTop := fun h => ht.comp ((tendsto_atTop_mono h tendsto_id).comp hθ)
  have R1 : Run c (fun i => P (J (θ i))) (fun i => M (θ i)) (fun i => X (θ i)) s :=
    ⟨hc, up hJ, fun i => hP _, fun i => (g1 _).draft, fun i j => f2 _ _, fun i => t1 _, G, near k1⟩
  have R2 : Run c (fun i => P (J' (θ i))) (fun i => M' (θ i)) (fun i => X' (θ i)) s :=
    ⟨hc, up hJ', fun i => hP _, fun i => (g2 _).draft, fun i j => p2 _ _, fun i => t2 _, G, near k2⟩
  have side : ∀ i, σ (θ i) = σ (θ 0) := fun i => by rw [← (g1 (θ i)).side, ← (g1 (θ 0)).side]; exact (R1.kind 0 i).side
  have all : ∀ i, Has c N N' (σ (θ 0)) (inter (fun i => P (J (θ i))) (fun i => P (J' (θ i))) i) (inter (fun i => M (θ i)) (fun i => M' (θ i)) i)
      (inter (fun i => X (θ i)) (fun i => X' (θ i)) i) :=
    inter_all (fun i => by simp only [inter_even]; rw [← side i]; exact g1 _) fun i => by simp only [inter_odd]; rw [← side i]; exact g2 _
  have R : Row c _ _ _ s := ⟨fun i => (all i).draft, fun i j => (all i).core hc (all j), free_mix (R1.free ∅) (R2.free ∅)⟩
  have ha' : ∀ i, a (θ i) = a (θ 0) := fun i => q2 i 0
  have hS := birth_settles R (ha (θ 0))
  -- a late index
  obtain ⟨i, hi⟩ : ∃ i, (poolBirth (X (θ i)) (a (θ 0)) ≠ a (θ 0) ↔ poolBirth (X' (θ i)) (a (θ 0)) ≠ a (θ 0)) := by
    rcases hS with hS | hS <;> obtain ⟨n, hn⟩ := eventually_atTop.1 hS <;> refine ⟨n, ?_⟩ <;> have e1 := hn (2 * n) (by omega) <;> have e2 := hn (2 * n + 1) (by omega) <;>
      simp only [inter_even, inter_odd] at e1 e2
    · exact iff_of_true e1 e2
    · exact iff_of_false e1 e2
  have hb := hne (θ i)
  have hab := ha (θ i)
  rw [ha' i] at hb hab
  refine hb ?_
  by_cases h : poolBirth (X (θ i)) (a (θ 0)) = a (θ 0)
  · rw [h]; exact not_not.1 fun h' => hi.2 h' h
  · have h' := hi.1 h
    obtain ⟨-, n1, n2⟩ := source_zero (g1 (θ i)).draft hab h
    rw [birth_parent (g1 (θ i)).draft hab h, birth_parent (g2 (θ i)).draft hab h']
    exact ((g1 (θ i)).core hc (g2 (θ i))).birth _ (P1988.parent_reads (g1 (θ i)).draft hab n1 n2)

/-- **`P1925.Gap1`: near a typical scale the sides fix the kind.** -/
theorem Gap1_of : CriticalFK.P1925.Gap1 := by
  intro c hc bound P hP ht
  refine ⟨fun _ _ => True, ?_, fun s G => ?_⟩
  · unfold Usual; simp
  obtain ⟨N, N', hD⟩ := dat_near hc hP ht G
  obtain ⟨V, v1, v2, n₀, hV⟩ := birth_near (N := N) (N' := N') hc bound hP ht G
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hD
  obtain ⟨n₁, hn⟩ := mem_atTop_sets.1 hA
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 hB
  refine ⟨V ∩ W, v1.inter w2, ⟨v2, w3⟩, max n₀ n₁, fun j hj j' hj' k k' hk _ hs hk' _ hs' σ m x m' x' g g' => ?_⟩
  have has : ∀ {j k m x}, max n₀ n₁ ≤ j → keyScales c (P j) k ∈ V ∩ W → P1925.Good c bound (P j) k m σ x → Has c N N' σ (P j) m x := fun {j k m x} hj hs g => by
    have e := g.key
    refine ⟨hP j, g.draft, g.code, ?_, g.side⟩
    exact hAB (show (j, keyScales c (P j) k) ∈ A ×ˢ B from ⟨hn _ ((le_max_right _ _).trans hj), w1 hs.2⟩) m x (whole_of g.draft g.code) (congrArg _ e)
  have h1 := has hj hs g
  have h2 := has hj' hs' g'
  have C := h1.core hc h2
  refine ⟨h1.rank h2, C.side, hV j ((le_max_left _ _).trans hj) j' ((le_max_left _ _).trans hj') σ m x m' x' g.marks g'.marks ?_ ?_ ?_ ?_ h1 h2, C.order, C.child⟩
  · rw [g.key]; exact hk.2
  · rw [g'.key]; exact hk'.2
  · rw [g.key]; exact hs.1
  · rw [g'.key]; exact hs'.1

end CriticalFK.P2014
#print axioms CriticalFK.P2014.Gap1_of
