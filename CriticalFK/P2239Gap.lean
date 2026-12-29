import CriticalFK.P2239Disk
import CriticalFK.P1649Child

/-! P2239: a stretch of steps of one caller without triangles, up to finitely many named children. All its steps are bridges, so the two lists of the frame only lose their ends
(`shrink`); what it takes off the rim, without the named children, has at most one exit for each child and four others, hence few slots (`gap`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 S08 P1856 P2051 P2129 P2133 P656 P2238 P872 P873

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (mp x)}

/-- What a bridge does with the lists. -/
theorem bridge_take {z : PeelState (mp x)} {e : Ev x} (hv : IsPeelEvent x.2.1 z e) {σ : F14.Side} {k : ℕ} (hs : e.step = .bridge σ k) :
    e.after.frame.target = z.frame.target ∧ ∀ τ, e.after.frame.sideList τ = (z.frame.sideList τ).take (e.after.frame.sideList τ).length := by
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hs; subst hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  cases ins with
  | face => exact h5.elim
  | bridge s' j p =>
    obtain ⟨rfl, rfl, -⟩ := h5
    change bridgeSlots _ _ _ _ = _ at h4
    rw [P160.bridge_eq] at h4
    split_ifs at h4 with h0 h1
    obtain ⟨d, -, h4⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at h4
    have h4 := Option.some.inj h4
    dsimp only at h4 ⊢
    rw [← h4]
    cases σ <;> refine ⟨rfl, fun τ => ?_⟩ <;> cases τ <;> simp [SlotFrame.replace, SlotFrame.sideList]

/-- A frame lists every label once. -/
theorem left_right {b : SlotFrame} (hb : b.Valid) {y w v : ℕ} (h : b.left[y]? = some v) (h' : b.right[w]? = some v) : False :=
  (P1649.frame_nodup hb).2.2 v (List.mem_of_getElem? h) (List.mem_of_getElem? h')

/-- The stretch. -/
structure Idle (x : PalmSample) (n : S12.Address) (B : Finset S12.Address) (a T : ℕ) : Prop where
  le : a < T
  len : T ≤ (mosaicTrace x n).length
  kids : ∀ b ∈ B, ∃ s d, b = child n s ∧ mosaicCaller x b = some d
  off : ∀ l, a ≤ l → l < T → ∀ t, .inl t ∈ At x n l → ∃ b ∈ B, .inl t ∈ nameDarts x b

/-- What the stretch uses up outside of the children. -/
def Lost (x : PalmSample) (n : S12.Address) (B : Finset S12.Address) (a T : ℕ) (d : TutteSide (mp x)) : Prop :=
  (∃ l, a ≤ l ∧ l < T ∧ d ∈ At x n l) ∧ ∀ b ∈ B, d ∉ nameDarts x b

variable {B : Finset S12.Address} {a T : ℕ}

theorem name_base {b : S12.Address} {t} (h : .inl t ∈ nameDarts x b) : bs (mp x) t ∈ nameDarts x b := by
  unfold nameDarts at h ⊢
  cases hb : mosaicCaller x b with
  | none => rw [hb] at h; exact h.elim
  | some d => rw [hb] at h; exact base_mem (P1118.mosaicCaller_fit hb).exact h

theorem name_flip {b : S12.Address} {d} : tutteFlip (mp x) d ∈ nameDarts x b ↔ d ∈ nameDarts x b := by
  unfold nameDarts
  cases hb : mosaicCaller x b with
  | none => rfl
  | some d => exact flip_iff (P1118.mosaicCaller_fit hb).exact

theorem Lost.flip {d} (h : Lost x n B a T d) : Lost x n B a T (tutteFlip (mp x) d) := by
  obtain ⟨⟨l, h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨l, h1, h2, at_flip.2 h3⟩, fun b hb h => h4 b hb (name_flip.1 h)⟩

namespace Idle
variable (I : Idle x n B a T) (hc : mosaicCaller x n = some c)
include I hc

theorem step {l : ℕ} (h : l < T) : ∃ e z, (mosaicTrace x n)[l]? = some e ∧ mosaicState x n l = some z ∧ IsPeelEvent x.2.1 z e ∧ Exact z.disk ∧
    mosaicState x n (l+1) = some e.after := by
  have he : (mosaicTrace x n)[l]? = some _ := List.getElem?_eq_getElem (h.trans_le I.len)
  obtain ⟨z, h1, h2, h3, -, h4⟩ := step_data hc he
  exact ⟨_, z, he, h1, h2, h3, h4⟩

theorem state {l : ℕ} (h : l ≤ T) : ∃ z, mosaicState x n l = some z := by
  rcases l with _ | l
  · exact ⟨_, P874.requestState_zero hc⟩
  · obtain ⟨e, z, -, -, -, -, h⟩ := I.step hc (show l < T by omega); exact ⟨_, h⟩

theorem alive : P1649.Alive x n := ⟨⟨c, hc⟩, by have := I.le; have := I.len; omega⟩

/-- A child stands at one step. -/
theorem kid {b} (hb : b ∈ B) {l : ℕ} {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) {d} (h : d ∈ nameDarts x b) (h' : d ∈ At x n l) : nameDarts x b = range e.child.dart := by
  obtain ⟨s, d', rfl, hd⟩ := I.kids b hb
  obtain ⟨l', e', he', -, h1, h2⟩ := P865.child_darts hd
  obtain rfl : l' = l := by
    by_contra hl; exact disjoint_left.1 (at_disj hc hl) (h2 (h1 ▸ h)) h'
  cases he.symm.trans he'
  exact h1

/-- The steps are bridges. -/
theorem bridge {l : ℕ} (h1 : a ≤ l) (h2 : l < T) {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) : ∃ σ k, e.step = .bridge σ k := by
  cases hs : e.step with
  | bridge σ k => exact ⟨σ, k, rfl⟩
  | face s runs =>
    exfalso
    obtain ⟨z, hz, hv, hx, -, -⟩ := step_data hc he
    have h0 : 0 < runs.length := (P1343.event_face hv hs).1
    obtain ⟨t, ht⟩ := P865.ring_letter hv hx hs h0
    have h3 := exposed_at hc he hz (t := t) (by
      unfold exposedOperation; rw [hs]
      exact .inl (P865.slice_outer hs _ _ (ht ⟨P874.centre, rfl⟩)))
    obtain ⟨b, hb, h4⟩ := I.off l h1 h2 t h3.1
    exact h3.2 (I.kid hc hb he h4 h3.1 ▸ h4)

/-- **The frame only loses the ends of its lists.** -/
theorem shrink {z} (hz : mosaicState x n a = some z) {l : ℕ} (h1 : a ≤ l) : ∀ {w}, l ≤ T → mosaicState x n l = some w →
    w.frame.target = z.frame.target ∧ ∀ τ, w.frame.sideList τ = (z.frame.sideList τ).take (w.frame.sideList τ).length := by
  induction l, h1 using Nat.le_induction with
  | base => intro w _ hw; cases hz.symm.trans hw; exact ⟨rfl, fun τ => by simp⟩
  | succ l h1 ih =>
    intro w hl hw
    obtain ⟨e, y, he, hy, hv, -, hw'⟩ := I.step hc (show l < T by omega)
    cases hw.symm.trans hw'
    obtain ⟨σ, k, hs⟩ := I.bridge hc h1 (by omega) he
    obtain ⟨g1, g2⟩ := ih (by omega) hy
    obtain ⟨g3, g4⟩ := bridge_take hv hs
    refine ⟨g3.trans g1, fun τ => ?_⟩
    have h5 := g4 τ
    rw [g2 τ, List.take_take] at h5
    have h6 : (e.after.frame.sideList τ).length ≤ (y.frame.sideList τ).length := by
      have := congrArg List.length (g4 τ); rw [List.length_take] at this; omega
    rwa [min_eq_left h6] at h5

theorem old {z} (hz : mosaicState x n a = some z) {l : ℕ} (h1 : a ≤ l) (h2 : l ≤ T) {w} (hw : mosaicState x n l = some w) {τ} {y v : ℕ}
    (h : (w.frame.sideList τ)[y]? = some v) : (z.frame.sideList τ)[y]? = some v := by
  rw [((I.shrink hc hz h1 h2 hw).2 τ), List.getElem?_take] at h
  split_ifs at h; exact h

/-- What the stretch loses has no triangle in the first disk. -/
theorem dead {t} (h : Lost x n B a T (bs (mp x) t)) {z} (hz : mosaicState x n a = some z) : bs (mp x) t ∈ range z.disk.dart ∧ .inl t ∉ range z.disk.dart := by
  obtain ⟨⟨l, h1, h2, h3⟩, h4⟩ := h
  obtain ⟨w, hw, h5⟩ := at_sub l h3
  refine ⟨(state_anti hc h1 hz hw).2 h5, fun h6 => ?_⟩
  have h7 : .inl t ∉ St x n (l+1) := by
    rintro ⟨y, hy, h⟩
    exact disjoint_left.1 (at_st hc (Nat.lt_succ_self l)) h3 ⟨y, hy, base_mem (st_exact hy) h⟩
  obtain ⟨l', g1, g2, g3⟩ := (between_iff hc (show a ≤ l + 1 by omega) (h2.trans_le I.len)).2 ⟨⟨z, hz, h6⟩, h7⟩
  obtain ⟨b, hb, g4⟩ := I.off l' g1 (by omega) t g3
  exact h4 b hb (name_base g4)

/-- The labels of a named child in the lists of the first frame. -/
theorem kid_list {z} (hz : mosaicState x n a = some z) {b} (hb : b ∈ B) {l : ℕ} (h1 : a ≤ l) (h2 : l < T) {d} (hd : d ∈ nameDarts x b) (hd' : d ∈ At x n l) :
    ∃ (σ : F14.Side) (lo hi : ℕ), hi ≤ (z.frame.sideList σ).length ∧ ∀ t, bs (mp x) t ∈ range z.disk.dart → .inl t ∉ range z.disk.dart →
      (bs (mp x) t ∈ nameDarts x b ↔ ∃ y, lo ≤ y ∧ y < hi ∧ (z.frame.sideList σ)[y]? = some (sideNumber (bs (mp x) t))) := by
  obtain ⟨e, w, he, hw, hv, -, -⟩ := I.step hc h2
  obtain ⟨σ, k, hs⟩ := I.bridge hc h1 h2 he
  obtain ⟨g1, -⟩ := P1649.bridge_frame hv hs
  have g2 := P799.bridgeBoundaries_of _ x.2.1 w e hv σ k hs
  have hk := I.kid hc hb he hd hd'
  have f := P1118.child_fit he
  have hsub : range e.child.dart ⊆ range z.disk.dart := fun d h => by
    obtain ⟨w', hw', h'⟩ := at_sub l (child_at hc he h)
    exact (state_anti hc h1 hz hw').2 h'
  have hlen : (w.frame.sideList σ).length ≤ (z.frame.sideList σ).length := by
    have := congrArg List.length ((I.shrink hc hz h1 h2.le hw).2 σ); rw [List.length_take] at this; omega
  refine ⟨σ, (w.frame.sideList σ).length - k, (w.frame.sideList σ).length, hlen, fun t ht ht' => ?_⟩
  have h3 : bs (mp x) t ∈ nameDarts x b ↔ sideNumber (bs (mp x) t) ∈ e.child.boundary := by
    rw [bd_iff f.exact f.injective, hk]
    exact ⟨fun h => ⟨h, fun h' => ht' (hsub h')⟩, fun h => h.1⟩
  rw [h3, g2, List.mem_iff_getElem?]
  constructor
  · rintro ⟨p, hp⟩
    rw [P1649.bridgeList_get _ (by omega)] at hp
    split_ifs at hp with h4 h5
    all_goals exact ⟨_, by omega, by omega, I.old hc hz h1 h2.le hw hp⟩
  · rintro ⟨y, h4, h5, h6⟩
    have h7 : (w.frame.sideList σ)[y]? = some (sideNumber (bs (mp x) t)) := by
      rw [((I.shrink hc hz h1 h2.le hw).2 σ), List.getElem?_take, ite_eq_left h5]; exact h6
    by_cases hσ : σ = .left
    · refine ⟨(w.frame.sideList σ).length - 1 - y, ?_⟩
      rw [P1649.bridgeList_get _ (by omega), ite_eq_left (by omega), ite_eq_left hσ, ← h7]; congr 1; omega
    · refine ⟨y - ((w.frame.sideList σ).length - k), ?_⟩
      rw [P1649.bridgeList_get _ (by omega), ite_eq_left (by omega), ite_eq_right hσ, ← h7]; congr 1; omega
end Idle
end CriticalFK.P2239
