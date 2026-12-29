import CriticalFK.P2091Own
import CriticalFK.P2091Window
import CriticalFK.P1987Plan

/-! P2091: **`P1987.Gap4`**: the ranks select in the twin the jumps which they select in x. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2091
open I01 P1402 P1893 P1987 P1923
open P1302 (callers childStep stopStep)
open P1751 (requests)
open P1752 (outerOf pieceOf)

variable {c : FiniteChartCode} {s : ChartScales}

/-! ## Cutoffs of the code -/

/-- Two integer forms, the second without the place i₀. -/
theorem free_two (hs : Generic c s) {v u : Fin c.firsts → ℤ} {i₀ : Fin c.firsts} (h1 : v i₀ ≠ 0) (h2 : u i₀ = 0) (κ : ℚ) :
    ∑ i, (v i : ℝ) * s.1 i ≠ κ * ∑ i, (u i : ℝ) * s.1 i := by
  intro h
  have hd : (κ.den : ℝ) ≠ 0 := by exact_mod_cast κ.den_nz
  have hκ : (κ.den : ℝ) * κ = κ.num := by exact_mod_cast Rat.den_mul_eq_num κ
  refine free_form hs (v := fun i => (κ.den : ℤ) * v i - κ.num * u i) (fun h0 => ?_) 0 ?_
  · have := congrFun h0 i₀
    simp only [h2, mul_zero, sub_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, κ.den_nz, false_or] at this
    exact h1 this
  · push_cast
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h, ← mul_assoc, hκ, sub_self]

/-- The form of a set of slices. -/
def sumForm (c : FiniteChartCode) (S : Finset ℕ) : Fin c.firsts → ℤ := fun i => ∑ j ∈ S, form c (.outer (chunkRank (requests c) j)) i

theorem sumForm_eq (hn : ∀ j, 0 ≤ sval c s (.outer j)) (S : Finset ℕ) : ∑ i, (sumForm c S i : ℝ) * s.1 i = ∑ j ∈ S, olim c s j := by
  unfold sumForm
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_sum, olim, max_eq_left (hn _)]

theorem sumForm_pos {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) {i : Fin c.firsts} (hi : form c (.outer (chunkRank (requests c) j)) i = 1) : sumForm c S i ≠ 0 := by
  have h : form c (.outer (chunkRank (requests c) j)) i ≤ sumForm c S i :=
    Finset.single_le_sum (f := fun j => form c (.outer (chunkRank (requests c) j)) i) (fun j _ => form_nonneg _ _) hj
  omega

theorem sumForm_zero {i : Fin c.firsts} {q : S12.CoordinateKey} (hi : c.key.schema.first[i] = q)
    (h : ∀ j ∈ midRing c, S12.CoordinateKey.outer (chunkRank (requests c) j) ≠ q) : sumForm c (midRing c) i = 0 :=
  Finset.sum_eq_zero fun j hj => form_at hi (h j hj)

/-- A ring slice is no slice of the central ring. -/
theorem outer_ne {i j : ℕ} {r} (hi : (requests c)[i]? = some r) (hr : P865.isRing r = true) (hj : j ∈ midRing c) :
    S12.CoordinateKey.outer (chunkRank (requests c) j) ≠ .outer (chunkRank (requests c) i) := by
  obtain ⟨t, u, h⟩ := mem_mid.1 hj
  intro he
  have h1 : j = i := P881.rank_inj MosaicRequest.isChunk _ h rfl hi (ring_jump hr).2.1 (S12.CoordinateKey.outer.inj he)
  subst h1
  rw [h, Option.some.injEq] at hi
  subst hi
  cases hr

/-- A cutoff κ · (a sum of central slices), or a rational number, is free. -/
theorem free_of (hs : Generic c s) (hn : ∀ j, 0 ≤ sval c s (.outer j)) {τ : ℝ} (h0 : 0 < τ)
    (h1 : ∀ i < c.key.schema.sweeps, ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) ≤ s.2.1 i → |P1923.leap (s.2.2 i) a t| ≠ τ)
    (h2 : (∃ ε : ℚ, τ = ε) ∨ ∃ κ : ℚ, τ = κ * ∑ j ∈ midRing c, olim c s j) : Free c s τ where
  pos := h0
  leap := h1
  last i hi a t ht := (hs.leaps i hi a t).1 ht
  bridge j a ε hj := by
    obtain ⟨i, g1, g2⟩ := form_one (P1960.bridge_mem hj)
    have g3 : form c (.bridge j) i ≠ 0 := by rw [g2]; exact one_ne_zero
    rw [← form_sum]
    rcases h2 with ⟨ε', rfl⟩ | ⟨κ, rfl⟩
    · exact free_form hs (fun h => g3 (congrFun h i)) ε'
    · rw [← sumForm_eq hn]
      exact free_two hs g3 (sumForm_zero g1 fun _ _ => by simp) κ
  ring S hS hr := by
    obtain ⟨j, hj⟩ := hS
    obtain ⟨r, hj', hr'⟩ := hr j hj
    obtain ⟨i, g1, g2⟩ := form_one (P1960.outer_mem' hj' (ring_jump hr').2.1)
    have g3 := sumForm_pos hj g2
    rw [← sumForm_eq hn]
    rcases h2 with ⟨ε', rfl⟩ | ⟨κ, rfl⟩
    · exact free_form hs (fun h => g3 (congrFun h i)) ε'
    · rw [← sumForm_eq hn]
      exact free_two hs g3 (sumForm_zero g1 fun _ hj => outer_ne hj' hr' hj) κ

/-! ## Numbers of a chart -/

variable {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem outer_nonneg (j : ℕ) : 0 ≤ val c (keyOf c P m x) (.outer j) := by
  unfold val firstValue
  split_ifs with h
  · have h2 : (rawChartKey c x P m).2.2.1 h.choose = mosaicFirstValue x P c.key.requests m (.outer j) := by
      simp only [rawChartKey, chartCoordinates]
      rw [h.choose_spec]
    rw [h2]
    simp only [mosaicFirstValue]
    cases pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j <;> simp
  · exact le_rfl

theorem blue_own (hx : c.Realized x P m) : palmBlue x = ∑ i ∈ midRing c, outerOf c (keyOf c P m x) i := by
  obtain ⟨pair, hp⟩ := P1960.root_cut hx
  have h := (P865.central_lengths (P865.adm_of hx.1) hp).1
  have e : P865.centrals (mosaicRequests c.key.requests) = midRing c := by
    ext i
    rw [mem_mid, P865.centrals, Finset.mem_filter]
    constructor
    · rintro ⟨-, r, g1, t, u, rfl⟩; exact ⟨t, u, g1⟩
    · rintro ⟨t, u, g1⟩; exact ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 g1).1, _, g1, t, u, rfl⟩
  rw [e] at h
  have h2 : (∑ i ∈ midRing c, (outerOf c (keyOf c P m x) i : ℤ)) = palmBlue x := by
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨t, u, g1⟩ := mem_mid.1 hi
    exact (outer_own g1 rfl).symm
  exact_mod_cast h2.symm

theorem cutoff_pos (hx : c.Realized x P m) {j : ℕ} {r : MosaicRequest} {ε : ℚ} {f : Bool} (hj : (requests c)[j]? = some r) (hr : jumpName r = some (ε, f)) :
    0 < ε ∧ ε ∈ jumpCutoffs c ∧ r.isJump = true := by
  have hv := ((P865.adm_of hx.1).valid j r hj).2.2.2
  rw [P562.readMosaicPiece_request] at hv
  have hm := List.mem_of_getElem? hj
  cases r with
  | bridge a ε' => cases hr; exact ⟨hv.1, ⟨_, hm, .inl ⟨a, .inl rfl⟩⟩, rfl⟩
  | face a ε' => cases hr; exact ⟨hv.1, ⟨_, hm, .inl ⟨a, .inr rfl⟩⟩, rfl⟩
  | chunk a ε' t u => cases hr; exact ⟨hv.1, ⟨_, hm, .inr ⟨a, t, u, rfl⟩⟩, rfl⟩
  | _ => cases hr

theorem name_jumps {j : ℕ} {r : MosaicRequest} {ε : ℚ} {f : Bool} (hj : (requests c)[j]? = some r) (hr : jumpName r = some (ε, f)) :
    designatedStep x P (requests c) m r.address j = (P1984.jumps ((mosaicTrace x r.address).map (·.step)) f (ε * P))[m.2[j]?.getD 0]? := by
  rw [← P1984.indices_jumps]
  cases r <;> cases hr <;> simp [designatedStep, hj, MosaicRequest.address]

/-! ## The theorem -/

/-- **`P1987.Gap4`: the names select the same jumps.** -/
theorem Gap4_of : CriticalFK.P1987.Gap4 := by
  intro c _ bound P hP hlim ok hQ s hs J M X J' K D
  have hl := hlim.comp D.chart.late
  have hl' := hlim.comp D.late
  have n1 := D.chart.near
  have n2 := D.near
  have real := fun i => ((D.chart.good i).2.1.whole (D.code i)).1
  have q1 : ∀ i, 1 < P (J i) := fun i => hP _
  have q2 : ∀ i, 1 < P (J' i) := fun i => hP _
  have hn : ∀ j, 0 ≤ sval c s (.outer j) := fun j => ge_of_tendsto' (val_lim (Q := fun i => P (J i)) n1 (.outer j)) fun i =>
    div_nonneg (by exact_mod_cast outer_nonneg j) (by linarith [q1 i])
  set lam := ∑ j ∈ midRing c, olim c s j with hlam
  have b1 : Tendsto (fun i => (palmBlue (X i) : ℝ) / P (J i)) atTop (𝓝 lam) :=
    (sum_lim (Q := fun i => P (J i)) q1 n1 (midRing c)).congr fun i => by rw [← blue_own (real i)]
  have b2 := sum_lim (Q := fun i => P (J' i)) q2 n2 (midRing c)
  -- the central form at s
  have hc : lin c (centralForm c) s = lam := by
    refine tendsto_nhds_unique ((((lin_continuous c (centralForm c)).tendsto s).comp n1).congr fun i => ?_) b1
    exact P1960.lin_central (real i)
  have hpos : 0 < lam := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => le_max_right _ _) fun h => ?_
    exact P1960.central_ne (real 0) (P1984.central_generic hs (hc.trans h.symm))
  have f1 : ∀ ε ∈ {ε ∈ jumpCutoffs c | 0 < ε}, Free c s (ε : ℝ) := fun ε h =>
    free_of hs hn (by exact_mod_cast h.2) (fun i hi a t ht => ((hs.leaps i hi a t).2 ht).1 ε h.1 h.2) (.inl ⟨ε, rfl⟩)
  have f2 : ∀ κ ∈ cutoffs c, Free c s (κ * lam) := fun κ h =>
    free_of hs hn (mul_pos (by exact_mod_cast h.1) hpos) (fun i hi a t ht => by rw [← hc]; exact ((hs.leaps i hi a t).2 ht).2 κ h) (.inr ⟨κ, rfl⟩)
  have t1 : ∀ (ε : ℚ) (Q : ℕ → ℝ), (∀ i, 1 < Q i) → Tendsto (fun i => (ε : ℝ) * Q i / Q i) atTop (𝓝 ε) := fun ε Q h =>
    tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ _ (by linarith [h i] : Q i ≠ 0)).symm
  have t2 : ∀ (κ : ℚ) (Q z : ℕ → ℝ), Tendsto (fun i => z i / Q i) atTop (𝓝 lam) → Tendsto (fun i => (κ : ℝ) * z i / Q i) atTop (𝓝 (κ * lam)) :=
    fun κ Q z h => (h.const_mul (κ : ℝ)).congr fun i => (mul_div_assoc _ _ _).symm
  have e1 := (eventually_all_finite ((P1984.jumpCutoffs_finite c).subset fun ε (h : ε ∈ {ε ∈ jumpCutoffs c | 0 < ε}) => h.1)).2 fun ε h =>
    (near_ev (Q := fun i => P (J i)) q1 hl n1 (f1 ε h) (t1 ε _ q1)).and (near_ev (Q := fun i => P (J' i)) q2 hl' n2 (f1 ε h) (t1 ε _ q2))
  have e2 := (eventually_all_finite (P1984.cutoffs_finite c)).2 fun κ h =>
    (near_ev (Q := fun i => P (J i)) q1 hl n1 (f2 κ h) (t2 κ _ _ b1)).and (near_ev (Q := fun i => P (J' i)) q2 hl' n2 (f2 κ h) (t2 κ _ _ b2))
  have e3 := window_ev (Q := fun i => P (J' i)) q2 hl' n2 hpos ((D.late.eventually hQ.small).mono fun i hi => hi _ (D.good i).2)
  filter_upwards [e1, e2, e3] with i g1 g2 g3 B hB
  have hd := (D.chart.good i).2.1
  have W := hd.whole (D.code i)
  have G := P1921.st_of W
  have p1 : 0 < P (J i) := by linarith [q1 i]
  have p2 : 0 < P (J' i) := by linarith [q2 i]
  refine ⟨fun b hb h1 h2 => ?_, fun j r ε f hj hr => ?_, g3 _ hB.middle.length (runs_sum G.adm hB.middle)⟩
  · obtain ⟨l, hl1, hl2⟩ := hB.born b hb h1 h2
    obtain ⟨f, κ, r, k1, k2, k3⟩ := (P1984.name_step h1 h2).1 hl1
    have hκ : κ ∈ cutoffs c := ⟨k2, b, hb, f, r, k1⟩
    refine ⟨f, κ, r, k1, k2, ?_⟩
    have hj : P1598.AtJump c (X i) (P (J i)) (M i) b.dropLast l :=
      (G.entered_iff (P1596.drop_mem hb h1 h2)).1 (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, hl1⟩)
    rw [hl2, hB.middle.length]
    exact rank_move p1 p2 hd (D.code i) hB (g2 κ hκ).1 (g2 κ hκ).2 hj k3
  · obtain ⟨k1, k2, k3⟩ := cutoff_pos W.1 hj hr
    have h1 := P1921.piece_desig G hj k3
    refine ⟨_, h1, ?_⟩
    refine rank_move p1 p2 hd (D.code i) hB (g1 ε ⟨k2, k1⟩).1 (g1 ε ⟨k2, k1⟩).2 ⟨j, r, hj, k3, rfl, rfl⟩ ?_
    rw [← name_jumps hj hr]; exact h1

end CriticalFK.P2091
#print axioms CriticalFK.P2091.Gap4_of
