import CriticalFK.P2264Reach
import CriticalFK.P2245Leave
import CriticalFK.P2181Slots
import CriticalFK.P2181Eat

/-! P2264, part 9: the two lists which a passage or a remaining cell (not a whole rim) reads are near the active slot the full lists of the two sides at its first cut (`sweep_feed`, `rest_feed`):
over a passage each side falls below its first length by a multiple of the scale (`P2245.leaves`). With `Goal` this gives the rule for both lists (`tips`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P961 P965 P1374 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254
open P1644 (Set3 num)
open P873 (IsCentral)
open P2181 (Hit Full Vis Tip)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

def sd (l : ℕ) : F14.Side := if l = 0 then .left else .right

/-- Common slots of S with the full list of a side. -/
theorem slot_full {t : MosaicTime} {j : ℕ} {z} (hz : mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z) (s : F14.Side) (c : ℕ) (d : ℤ) :
    SlotAt p ω h m S n t s j c d ↔ ∃ (v a : ℕ), (a : ℤ) = d ∧ (v, a) ∈ S j ∧ (v, c) ∈ sideLabels z.frame s := by
  unfold SlotAt
  rw [AtS.iff hz]
  constructor
  · rintro (⟨h0, a, h1, h2⟩ | ⟨h0, q, v, a, h1, h2, h3, h4⟩)
    · exact ⟨_, a, h1, h2, mem_sideLabels.2 (.inl ⟨by exact_mod_cast h0, rfl⟩)⟩
    · exact ⟨v, a, h2, h4, mem_sideLabels.2 (.inr ⟨q, by omega, h3⟩)⟩
  · rintro ⟨v, a, h1, h2, h3⟩
    rcases mem_sideLabels.1 h3 with ⟨rfl, rfl⟩ | ⟨q, h4, h5⟩
    · exact .inl ⟨rfl, a, h1, h2⟩
    · have := (List.getElem?_eq_some_iff.1 h5).1
      exact .inr ⟨by omega, q, v, a, by omega, h1, h5, h2⟩

theorem sl_iff {G : ℕ → List (ℕ × ℕ)} (j c : ℕ) (d : ℤ) : Sl S G j c d ↔ ∃ (v a : ℕ), (a : ℤ) = d ∧ (v, a) ∈ S j ∧ (v, c) ∈ G j := by
  constructor
  · rintro ⟨a, b, h1, h2, v, h3, h4⟩
    obtain rfl : b = c := by omega
    exact ⟨v, a, h1, h3, h4⟩
  · rintro ⟨v, a, h1, h2, h3⟩; exact ⟨a, c, h1, rfl, v, h2, h3⟩

/-- **Over a passage each side falls** below its first length. -/
theorem leaves_lw (T : Set3 p ω m) (Z : Sure p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ρ * p.scale j < ((lw p ω h m n s t t j - lw p ω h m n s t u j : ℤ) : ℝ) := by
  have g := T.ready.base
  have G := P1647.sweep_states Z.gen.env hi
  have hc : Here p ω n := G.mono fun j ⟨c, _, _, h1, _⟩ => ⟨c, h1⟩
  have hV : P1311.Legal p ω m h := Z.gen.env.adm.mono fun j hj => hj.2.1
  have hm := List.mem_of_getElem? hi
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  obtain ⟨f, x, C, e⟩ := P1644.cut_all T hv hf hc hV (.sweep_first hm)
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all T hv hf hc hV (.sweep_last hm)
  have hlt : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [G, e, e'] with j ⟨_, _, _, _, _, _, _, h1⟩ h2 h3
    rw [stp, stp, h2.1, h3.1] at h1; exact h1
  obtain ⟨ρ, h0, h1⟩ := P2245.leaves T Z.gen.env.adm hv hf hi ⟨C, C', hlt.mono fun j hj => hj.le⟩ (e.mono fun j hj => hj.1) hlt (num s)
  refine ⟨ρ, h0, ?_⟩
  filter_upwards [hc, hf, e, e', h1] with j ⟨c, r0⟩ r r1 r2 r3
  simp only [lw, lowAt, low_self, r1.1, r2.1]
  rw [P1644.low_mn r0 r r2.2 s, P1644.sideLen_eq r0 r r1.2 s]
  push_cast; exact r3

theorem sweep_feed (T : Set3 p ω m) (Z : Sure p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {l : ℕ} (hl : l < 2) :
    Alike p.scale (SlotAt p ω h m S n t (sd l)) (Sl S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, l)) := by
  obtain ⟨ρ, h0, h1⟩ := leaves_lw T Z hi (sd l)
  refine ⟨ρ, h0, ?_⟩
  filter_upwards [P1647.sweep_states Z.gen.env hi, h1] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 k d hk hk'
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have e' : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, l) = ((z.freshSides w.disk.boundary)[l]?).getD [] := fun x P z w hz hw => by
    rw [P1647.interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[l]?).getD [] = _
    rw [hz, hw]
  have e : chartInterface (p.finite j ω) (p.scale j) h m (i, false, l) = (sideLabels z.frame (sd l)).filter fun a => a.1 ∉ w.disk.boundary := by
    rw [e' _ (p.scale j) z w h3 h4]
    interval_cases l <;> rfl
  rw [slot_full h3, sl_iff, e]
  refine exists₂_congr fun v a => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨fun hv => ⟨hv, ?_⟩, fun hv => hv.1⟩
  rcases mem_sideLabels.1 hv with ⟨-, rfl⟩ | ⟨q, h7, h8⟩
  · exact P1647.active_gone h1 h5 h3 h4
  · have h9 : ((k : ℕ) : ℤ) < lw p ω h m n (sd l) t t j - lw p ω h m n (sd l) t u j := by exact_mod_cast hk'.trans_lt h6
    rw [lw_len, sideLen_eq h3, lw_low] at h9
    rw [P1647.kept h1 h2 h5 h3 h4 h8]
    rintro (h10 | ⟨h10, h11⟩)
    · omega
    · rcases Nat.eq_zero_or_pos q with h12 | h12
      · have : 0 < lw p ω h m n (sd l) t u j ∨ q ≠ 0 := by
          right; intro _
          have h13 := lt_low (x := p.finite j ω) (n := n) (s := sd l) h5.le (y := 0)
          omega
        omega
      · have := lt_low (x := p.finite j ω) (n := n) (s := sd l) h5.le (y := q - 1) fun i' i1 i2 => by
          rcases i2.eq_or_lt with rfl | i2
          · rw [sideLen_eq h4]; omega
          · have := old_below h1 h5 h3 h4 h10 i1 i2
            rw [sideLen_eq h4] at this; omega
        omega

theorem rest_feed (Z : Sure p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (hlv : Live p ω h m n t)
    (hw : ∀ᶠ j in atTop, ¬ (stp p ω h m n t j = 0 ∧ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true)) {l : ℕ} (hl : l < 2) :
    Alike p.scale (SlotAt p ω h m S n t (sd l)) (Sl S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, l)) := by
  have hc : IsCut h n t := .stop (List.mem_of_getElem? hi)
  obtain ⟨b, hb, hb'⟩ := Z.gen.pos n .left t t (hlv.mono fun j ⟨c, _, h1, _⟩ => ⟨c, h1⟩) (.one hc)
  refine ⟨b / 4, by positivity, ?_⟩
  filter_upwards [hlv, hw, above Z.gen.scale hb hb' 0] with j ⟨c, z, h1, h2, h3⟩ h4 h5 k d hk hk'
  have h6 := h5 k hk'
  rw [lw_len, sideLen_eq h3] at h6
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have e' : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, l) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[l]?).getD [] := fun x P z hz => by
    rw [P1647.interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[l]?).getD [] = _
    rw [hz]
  have e := e' _ (p.scale j) z h3
  rw [ite_eq_right h4] at e
  rw [slot_full h3, sl_iff, e]
  refine exists₂_congr fun v a => and_congr_right fun _ => and_congr_right fun _ => ?_
  interval_cases l
  · have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx = sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
      rw [List.zipIdx_append]
      simp [sideLabels, SlotFrame.sideList]
    change (v, k) ∈ sideLabels z.frame .left ↔ (v, k) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx
    rw [this, List.mem_append, List.mem_singleton]
    refine ⟨.inl, fun h => h.resolve_right fun h => ?_⟩
    cases h
    simp only [SlotFrame.sideList] at h6
    push_cast at h6; omega
  · exact Iff.rfl

/-- **The rule for both lists.** -/
theorem tips (hP : Tendsto p.scale atTop atTop) {t : MosaicTime} (hlv : Live p ω h m n t) (H : Goal p ω h m S n t) (hF : Full p.scale S) (hs : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    {G : ℕ → ℕ → List (ℕ × ℕ)} (hG : ∀ l < 2, Alike p.scale (SlotAt p ω h m S n t (sd l)) (Sl S (G l))) {l : ℕ} (hl : l < 2) :
    (t = .start → Tip p.scale S (G l) fun φ => l = 1 ∧ Vis p.scale S (G 0) φ 0) ∧ (t ≠ .start → Tip p.scale S (G l) fun φ => Vis p.scale S (G (1 - l)) φ 0) := by
  -- the slot 0 is the same in both lists
  have zero : ∀ l < 2, ∀ l' < 2, ∀ᶠ j in atTop, ∀ d, Hit (S j) (G l j) d 0 ↔ Hit (S j) (G l' j) d 0 := by
    have key : ∀ l < 2, ∀ᶠ j in atTop, ∀ d : ℕ, Hit (S j) (G l j) d 0 ↔ AtS p ω h m n t j fun z => Has (S j) z.frame.active d := fun l hl => by
      obtain ⟨δ, h0, h1⟩ := hG l hl
      filter_upwards [h1, hP.eventually_ge_atTop 0] with j a b d
      have := a 0 d le_rfl (by push_cast; positivity)
      constructor
      · intro H
        obtain ⟨z, h2, h3⟩ := this.2 ⟨d, 0, rfl, rfl, H⟩
        exact ⟨z, h2, by simpa using h3⟩
      · rintro ⟨z, h2, h3⟩
        obtain ⟨d', c', h4, h5, h6⟩ := this.1 ⟨z, h2, .inl ⟨rfl, h3⟩⟩
        obtain rfl : d' = d := by omega
        obtain rfl : c' = 0 := by omega
        exact h6
    intro l hl l' hl'
    filter_upwards [key l hl, key l' hl'] with j a b d
    rw [a, b]
  -- no label at all
  have H : (t = .start ∧ Tap p.scale (SlotAt p ω h m S n .start .left)) ∨ (t ≠ .start ∧ Point p ω h m S n t) := by
    rcases H with H | H
    · have none : ∀ s, ∀ᶠ j in atTop, ∀ c d : ℤ, ¬ SlotAt p ω h m S n t s j c d := fun s => by
        filter_upwards [H, hlv] with j a ⟨c', y, h1, h2, h3⟩ c d ⟨z, h4, h5⟩
        have vz := valid_state h1 h2 h4
        rcases h5 with ⟨-, h5⟩ | ⟨-, q, v, e, -, -, h5, h6⟩
        · exact a z h4 _ h5.lb ((mem_boundary vz).2 (.inl rfl))
        · exact a z h4 v (List.mem_map.2 ⟨_, h6, rfl⟩) ((mem_boundary vz).2 (.inr (.inr ⟨s, _, h5⟩)))
      by_cases h0 : t = .start
      · subst h0
        exact .inl ⟨rfl, 1, one_pos, .inl ((none .left).mono fun j hj c d _ _ => hj c d)⟩
      · exact .inr ⟨h0, .left, ⟨1, one_pos, .inl ((none .left).mono fun j hj c d _ _ => hj c d)⟩, fun s' _ => ⟨1, one_pos, (none s').mono fun j hj c d _ _ => hj c d⟩⟩
    · exact H
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · subst h0
    have T := (H.resolve_right fun h => h.1 rfl).2.congr hP (hG 0 (by omega))
    interval_cases l
    · exact tip_self hP hF hs T fun φ h => absurd h.1 (by omega)
    · have := tip_other hP hF hs T (zero 0 (by omega) 1 (by omega))
      simpa only [true_and] using this
  · obtain ⟨s, h1, h2⟩ := (H.resolve_left fun h => h0 h.1).2
    obtain ⟨a, ha, rfl⟩ : ∃ a < 2, s = sd a := by cases s; exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    have T := h1.congr hP (hG a ha)
    by_cases hal : l = a
    · subst hal
      have D := (h2 (sd (1 - l)) (by interval_cases l <;> simp [sd])).congr hP (hG (1 - l) (by omega))
      exact tip_self hP hF hs T fun φ h => D.vis hP hF h
    · obtain rfl : a = 1 - l := by omega
      exact tip_other hP hF hs T (zero _ ha _ hl)

end CriticalFK.P2264
