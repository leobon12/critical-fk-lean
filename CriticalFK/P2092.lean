import CriticalFK.P2092Drawn
import CriticalFK.P2092Leaves
import CriticalFK.P2092Rest
import CriticalFK.P1987Join
import CriticalFK.P1987Sound
import CriticalFK.P1987Plan
import CriticalFK.P1986Low

/-! P2092: **the words of the keys along the charts** (`P1987.Gap5`). -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

/-- The births, with the values of the two roots. -/
def birthOf (x : PalmSample) (a : S12.Address) : S12.Address := if a = [] then [] else if a = [0] then [0] else poolBirth x a

/-- The side of the jump number j. -/
def sideOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (j : ℕ) : F14.Side :=
  (((requests c)[j]?.bind fun r => (pieceOf c x P m j r).events.head?).map fun e => e.step.side).getD .left

section
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {B : Blueprint} {W : Views} {L : S12.Address → List ℕ}

theorem birth_eq (hl : Legal c B W) (hw : ∀ a ∈ callers c, W.birth a = poolBirth x a) : ∀ a ∈ callers c, poolBirth x a = birthOf x a := by
  intro a ha
  unfold birthOf
  split_ifs with h1 h2
  · subst h1; rw [← hw _ ha]; exact hl.roots.2.1
  · subst h2; rw [← hw _ ha]; exact hl.roots.2.2.2
  · rfl

/-- The births of the readers are readers. -/
theorem births_read (hl : Legal c B W) (hw : ∀ a ∈ callers c, W.birth a = poolBirth x a) (hd : Drawn c P m x P (keyOf c P m x) B)
    (hr : ∀ a ∈ callers c, Row c P m x a (stopStep c x P m a) (L a)) : ∀ (n : ℕ) (a : S12.Address), a.length = n → readsTarget c a → readsTarget c (poolBirth x a) := by
  have F := flow_of hl
  have parent : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → readsTarget c b.dropLast := fun b hb h1 h2 => by
    by_contra hn
    have ha := P1596.drop_mem hb h1 h2
    refine F.steps_ne hb h1 h2 ?_
    have hL : L b.dropLast = [] := by
      by_contra h
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨r, h1, h2, h3, -⟩ := (hr _ ha).kind j hj
      refine hn ⟨r, List.mem_of_getElem? h1, h2, ?_, ?_⟩
      · rintro rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h3
      · rintro t u rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h3
    have h3 := (hr _ ha).stop.2 (keyOf c P m x)
    rw [hL] at h3
    exact List.length_eq_zero_iff.1 ((hd.length _ ha).trans h3)
  intro n
  induction n with
  | zero =>
    intro a ha hr
    obtain rfl := List.length_eq_zero_iff.1 ha
    rw [← hw _ (reads_mem hr), hl.roots.2.1]; exact hr
  | succ n ih =>
    intro a ha hr
    have hm := reads_mem hr
    by_cases h : W.birth a = a
    · rwa [← hw _ hm, h]
    · obtain ⟨h1, h2, h3, h4⟩ := F.up hm h
      rw [← hw _ hm, h3, hw _ h4]
      exact ih _ (by simp [ha]) (parent a hm h1 h2)

end

/-- Charts, keys and lists make a scene. -/
theorem scene_of {c : FiniteChartCode} (hc : c.Separable) {bound : ℕ} {P : ℕ → ℝ} (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) {ok : ℕ → RawChartKey c → Prop}
    (hQ : Quiet c P ok) {s : ChartScales} (hs : Generic c s) {J : ℕ → ℕ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {J' : ℕ → ℕ} {K : ℕ → RawChartKey c}
    (D : Duel c bound P ok s J M X J' K) {ι : S12.Address → ℕ} {L : S12.Address → List ℕ} (hL : Fixes c (fun i => P (J i)) M X ι L) {B : ℕ → Blueprint} {W : ℕ → Views}
    (h1 : ∀ i, Legal c (B i) (W i)) (h2 : ∀ i, Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i))
    (h3 : ∀ i, ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) :
    Scene c (fun i => P (J i)) (fun i => P (J' i)) M X K s (sideOf c (P (J 0)) (M 0) (X 0)) (birthOf (X 0)) L ι B W := by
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
theorem Gap5_of : P1987.Gap5 := by
  intro c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  have H := scene_of hc hP hlim hQ hs D hL (B := B) (W := W) (fun i => (hBW i).1) (fun i => (hBW i).2.1) fun i => (hBW i).2.2.2
  refine ⟨Kept c, birthOf (X 0), grp c (fun i => P (J i)) M X K, twins c (fun i => P (J i)) M X K (sideOf c (P (J 0)) (M 0) (X 0)) (birthOf (X 0)) L,
    ⟨fun b => H.tan.duo _, H.roots, H.ring, H.ring', H.idle, H.source, Scene.still, Scene.heir, H.entry, H.blank, H.strip, H.fill, H.rest⟩, H.birth, ?_⟩
  filter_upwards [H.tan.fit, H.tan.same] with i F h B'' A
  exact (H.site i).drawn F h A

end CriticalFK.P2092
#print axioms CriticalFK.P2092.Gap5_of
