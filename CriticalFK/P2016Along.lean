import CriticalFK.P2016Defs
import CriticalFK.P2089
import CriticalFK.P2091
import CriticalFK.P2092

/-! P2016. The pieces of `P1987` along a `Duel` without `IsProper`: the proofs of `P2089.Gap2_of`, `P2091.Gap4_of`, `P2092.Gap5_of`, which do not use that clause. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2016
open I01 P1402 P1893 P1987
open P1302 (callers readsTarget childStep stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut)

/-- `P2089.Gap2_of`. -/
theorem own_of : OwnBlueprint := by
  intro c hc bound P h1 hP ok _ s hs J M X J' K D
  have H : P1986.Run c (fun i => P (J i)) M X s := ⟨hc, hP.comp D.chart.late, fun j => h1 _, fun j => (D.chart.good j).2.1, D.kind,
    fun j => (D.chart.good j).2.2.1.2, hs, D.chart.near⟩
  have h2 : ∀ᶠ i in atTop, ∀ a ∈ (callers c).toFinset, poolBirth (X 0) a ≠ a → ∃ v, P1988.May (X i) a v := by
    refine (eventually_all_finset _).2 fun a ha => ?_
    by_cases hf : poolBirth (X 0) a = a
    · exact .of_forall fun _ h => absurd hf h
    · exact (P2089.may_ev H (List.mem_toFinset.1 ha) hf).mono fun _ h _ => h
  filter_upwards [h2] with i h2
  exact P2089.own_all hc (D.chart.good i).2.1 (D.code i) fun a ha hf => h2 a (List.mem_toFinset.2 ha) (by rw [← (D.kind 0 i).birth a ha]; exact hf)

section
open P1923 P2091
/-- `P2091.Gap4_of`. -/
theorem names_of : NamesFit := by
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
end

section
open P2092
/-- Charts, keys and lists make a scene. -/
theorem scene_of {c : FiniteChartCode} (hc : c.Separable) {bound : ℕ} {P : ℕ → ℝ} (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) {ok : ℕ → RawChartKey c → Prop}
    (hQ : Quiet c P ok) {s : ChartScales} (hs : Generic c s) {J : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {J' : ℕ → ℕ} {K : ℕ → RawChartKey c}
    (D : Duel c bound P ok s J M X J' K) {ι : S12.Address → ℕ} {L : S12.Address → List ℕ} (hL : Fixes c (fun i => P (J i)) M X ι L) {B : ℕ → Blueprint} {W : ℕ → Views}
    (h1 : ∀ i, Legal c (B i) (W i)) (h2 : ∀ i, Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i))
    (h3 : ∀ i, ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) :
    P2092.Scene c (fun i => P (J i)) (fun i => P (J' i)) M X K s (sideOf c (P (J 0)) (M 0) (X 0)) (birthOf (X 0)) L ι B W := by
  have hb : ∀ i, ∀ a ∈ callers c, poolBirth (X i) a = birthOf (X 0) a := fun i a ha => (D.kind 0 i).birth a ha ▸ birth_eq (h1 0) (h3 0) a ha
  have hreal : ∀ i, c.Realized (X i) (P (J i)) (M i) := fun i => by
    have := P1986.real' (D.chart.good i).2.1
    rwa [D.code i] at this
  have hrun : P1986.Run c (fun i => P (J i)) M X s :=
    ⟨hc, hlim.comp D.chart.late, fun _ => hP _, fun i => (D.chart.good i).2.1, D.kind, fun i => (D.chart.good i).2.2.1.2, hs, D.chart.near⟩
  refine ⟨⟨hrun, ⟨hlim.comp D.late, fun _ => hP _, fun i => (D.good i).1.2, D.near⟩, fun i => keySound_of c hc _ (hP _) _ (D.good i).1.1,
    fun i => keySound_of c hc _ (hP _) _ (D.chart.good i).2.2.1.1, fun i => (D.good i).1, hreal, ?_, fun v hv q => ?_⟩, fun i => ?_, h1, h2,
    ⟨by simp [birthOf], by simp [birthOf]⟩, hb, fun i a ha => (h3 i a ha).trans (hb i a ha), hL.1⟩
  · exact (D.late.eventually hQ.small).mono fun i hi => hi _ (D.good i).2
  · exact (D.chart.late.eventually (hQ.free v hv q)).mono fun i hi => hi _ (D.chart.good i).2.2.2
  · refine ⟨hc, (D.chart.good i).2.1, D.code i, hL.2 i, fun j r e hj hr he => ?_, fun b n hbn => ?_⟩
    · obtain ⟨e₀, g1, -⟩ := P1960.jump_get (P1986.real' (D.chart.good 0).2.1) hj hr
      obtain ⟨e₁, k1, -, k2, -⟩ := P1960.jump_get (P1986.real' (D.chart.good i).2.1) hj hr
      have h4 : e = e₁ := Option.some.inj (he.symm.trans k2)
      subst h4
      have h5 := P1986.side_kind (D.kind 0 i) hj hr g1 k1
      have g1' : (pieceOf c (X 0) (P (J 0)) (M 0) j r).events = [e₀] := g1
      rw [← h5, sideOf, hj, Option.bind_some, g1']; rfl
    · obtain ⟨a, ha, hr, h4, -⟩ := P1598.mark_source (hreal 0) hbn
      simp only at h4
      have h5 := (flow_of (h1 0)).birth_self _ a rfl ha
      rw [h3 0 a ha, ← h4] at h5
      rw [h3 0 b h5.1] at h5
      refine ⟨h5.1, (hb 0 b h5.1).symm.trans h5.2, h4 ▸ births_read (h1 0) (h3 0) (h2 0) (hL.2 0) _ a rfl hr⟩

/-- **The words of the keys along the charts.** -/
theorem sheets_of : Sheets := by
  intro c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  have H := scene_of hc hP hlim hQ hs D hL (B := B) (W := W) (fun i => (hBW i).1) (fun i => (hBW i).2.1) fun i => (hBW i).2.2.2
  refine ⟨Kept c, birthOf (X 0), grp c (fun i => P (J i)) M X K, twins c (fun i => P (J i)) M X K (sideOf c (P (J 0)) (M 0) (X 0)) (birthOf (X 0)) L,
    ⟨fun b => H.tan.duo _, H.roots, H.ring, H.ring', H.idle, H.source, P2092.Scene.still, P2092.Scene.heir, H.entry, H.blank, H.strip, H.fill, H.rest⟩, H.birth, ?_⟩
  filter_upwards [H.tan.fit, H.tan.same] with i F h B'' A
  exact (H.site i).drawn F h A
end

end CriticalFK.P2016
