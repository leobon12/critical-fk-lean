import CriticalFK.P1648Tops
import CriticalFK.P1648Reach
import CriticalFK.P1697Route
import CriticalFK.P1647Jump

/-! P2261, part 1: the active slot just before a requested jump is new. It is on no side at an earlier cut (`new_ae`, the proof is the part "just before a jump" of `P1648.tops_fixed`), a requested jump
is not the first step, and not the step after another requested jump. So this slot was on the boundary at no earlier cut of its caller (`fresh_top`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2261
open I01 S08 P799 P965 P1153 P1374 P1160 P872 P1647 P1648
open P1514 (Named named_of_occurs occurs_of)
open P1645 (Here here_or after_eq designated_request)
open P1644 (Set3 set3_ae Cut Win mn mn_limit above sw len no_back lim_flat lim_before)

/-- The active slot just before a requested jump is on no side at another cut. -/
def New {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  ∀ n t i s, IsCut h n t → IsCut h n (.beforeJump i) → ∀ᶠ j in atTop, ¬ OldTop (p.finite j ω) (p.scale j) h m n t (.beforeJump i) s

theorem new_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → New p z.1 h z.2 := by
  filter_upwards [set3_ae hT hF hp hm] with z S hadm n t i s ht hu
  have g := S.ready.base
  have hV : P1311.Legal p z.1 z.2 h := hadm.mono fun j hj => hj.2.1
  by_contra hfr
  replace hfr : ∃ᶠ j in atTop, OldTop (p.finite j z.1) (p.scale j) h z.2 n t (.beforeJump i) s := by simpa only [Filter.not_eventually, not_not] using hfr
  rcases here_or S.ready n with hc | hc
  swap
  · exfalso
    obtain ⟨j, ⟨y, _, h1, _⟩, h2⟩ := (hfr.and_eventually hc).exists
    obtain ⟨c, h3⟩ := P1311.state_caller (by rw [h1]; rfl)
    rw [h2] at h3; cases h3
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  have hfine := S.fine a v hv
  obtain ⟨f, x, C, e⟩ := P1644.cut_all S hv hf hc hV ht
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all S hv hf hc hV hu
  -- the side at the second cut is shorter than everywhere before
  have rec1 : ∃ᶠ j in atTop, f j < f' j ∧ ∀ i, f j ≤ i → i < f' j → sideLen (p.finite j z.1) n (f' j) s < sideLen (p.finite j z.1) n i s := by
    refine (hfr.and_eventually (hc.and (e.and e'))).mono ?_
    rintro j ⟨⟨z1, w1, h1, h2, h3⟩, ⟨c, hc⟩, ⟨e1, e2⟩, e3, e4⟩
    rw [e1] at h1; rw [e3] at h2
    have h4 : f j < f' j := by
      by_contra h5
      have h0 : f' j ≤ f j := not_lt.1 h5
      obtain ⟨l, hl⟩ := P1311.state_caller (x := p.finite j z.1) (n := n) (by rw [h1]; rfl)
      have k0 : w1.frame.active ∈ w1.disk.boundary ∧ w1.frame.active ∈ z1.disk.boundary ∧ (f' j = f j → False) := by
        rcases Nat.eq_zero_or_pos (mosaicTrace (p.finite j z.1) n).length with k | k
        · have q1 : f j = 0 := by omega
          have q2 : f' j = 0 := by omega
          rw [q1] at h1; rw [q2] at h2
          cases h1.symm.trans h2
          exact absurd (List.getElem?_eq_some_iff.1 h3).1 (lt_irrefl _)
        · have vw := valid_state hc k h2
          have vz := valid_state hc k h1
          refine ⟨(mem_boundary vw).2 (.inl rfl), (mem_boundary vz).2 (.inr (.inr ⟨s, _, h3⟩)), fun q => ?_⟩
          rw [q] at h2; cases h1.symm.trans h2
          exact absurd (List.getElem?_eq_some_iff.1 h3).1 (lt_irrefl _)
      rcases h0.eq_or_lt with k | k
      · exact k0.2.2 k
      · exact active_gone hc k h2 h1 k0.2.1
    exact ⟨h4, fun i h5 h6 => old_below hc h4 h1 h2 h3 h5 h6⟩
  have hlt := P1513.order_persist g hv C.fin C'.fin (rec1.mono fun j hj => hj.1)
  have W : Win p z.1 a v f f' x y := ⟨C, C', hlt.mono fun j hj => hj.le⟩
  have rec2 : ∃ᶠ j in atTop, (mn p z.1 a f f' (P1644.num s) j : ℝ) / p.scale j = (len p z.1 a j (f' j) (P1644.num s) : ℝ) / p.scale j := by
    refine (rec1.and_eventually (hc.and (hf.and (e.and e')))).mono ?_
    rintro j ⟨⟨h1, h2⟩, ⟨c, hc⟩, hf, ⟨-, e2⟩, -, e4⟩
    rw [← P1644.low_mn hc hf e4 s, ← P1644.sideLen_eq hc hf e4 s]
    congr 2
    refine le_antisymm (low_le h1.le le_rfl s) ?_
    obtain ⟨i, h3, h4, h5⟩ := Nat.sInf_mem (s := {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = sideLen (p.finite j z.1) n i s}) ⟨_, f j, le_rfl, h1.le, rfl⟩
    change _ ≤ sInf {k | ∃ i, f j ≤ i ∧ i ≤ f' j ∧ k = sideLen (p.finite j z.1) n i s}
    rw [h5]
    rcases h4.lt_or_eq with h4 | rfl
    · exact (h2 i h3 h4).le
    · exact le_rfl
  obtain ⟨μ, -, hμ⟩ := mn_limit g hv hfine W (P1644.num s)
  have before : x < y → ∀ l, Tendsto (fun j => (len p z.1 a j (f' j) (P1644.num s) : ℝ) / p.scale j) atTop (𝓝 l) → P143.BackAt (sw v (P1644.num s)) y l :=
    fun hxy l hl => by
      have : μ = l := tendsto_nhds_unique_of_frequently_eq hμ hl rec2
      exact ⟨x, hxy, fun r hr => this ▸ above g hv hfine W _ hμ hr.1 hr.2⟩
  have hxy : x ≤ y := not_lt.1 fun h1 => by
    obtain ⟨j, h2, h3⟩ := (hlt.and (P1514.lt_end g hv C'.fin C.fin h1)).exists; omega
  by_cases h0 : G (path v) y = 0
  · -- a neutral cut
    exfalso
    have h1 : x ≠ y := by
      rintro rfl
      obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
    have h2 := lt_of_le_of_ne hxy h1
    exact C'.no_loc h0 (zero_le.trans_lt h2) (P1644.num s) ⟨_, .inl rfl, .inl (before h2 _ (lim_flat g hv hfine C'.lt h0 le_rfl (C'.fin.tendsto g hv) _))⟩
  obtain ⟨I, q, hq, hI, hfI⟩ := (C'.fin.resolve_left fun h1 => h0 h1.1).2
  have hx := fun h1 : x = y => (h1 ▸ C : Cut p z.1 a v f y).at_jump g hv h0 hI
  interval_cases q
  · -- just before a jump
    exfalso
    have h1 : x ≠ y := fun h1 => by
      rcases hx h1 with h2 | h2 <;> obtain ⟨j, a, b, c⟩ := (hlt.and (h2.and hfI)).exists <;> omega
    obtain ⟨s', hne, hs'⟩ := P1644.other (P1644.num s)
    exact no_back hfine hne hs' C'.lt h0 (before (lt_of_le_of_ne hxy h1) _
      (lim_before g hv C'.lt h0 hI le_rfl (C'.fin.tendsto g hv) (hfI.mono fun j hj => by omega) _))
  -- a cut before a jump is not one step after a jump
  obtain ⟨i', h1⟩ := after_only S hV hv hf (cut_valid hV hu) h0 hI (by filter_upwards [e', hfI] with j a b; rw [a.1, b])
  cases h1

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

section jump
variable (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
include hi ha hj

omit [MeasurableSpace Ω] in
theorem named_jump : Named (mosaicRequests h) n := ha ▸ named_of_occurs (occurs_of hi (by rintro ⟨_, _, rfl⟩; cases hj))

include E

/-- A requested jump is not the first step. -/
theorem jump_pos : ∀ᶠ j in atTop, 0 < stp p ω h m n (.beforeJump i) j := by
  have T := typ_of E.set
  obtain ⟨a, v, hv, hf⟩ := P1514.node_of T (named_jump hi ha hj)
  obtain ⟨f, s, F⟩ := P1514.lab_ends T hv hf (u := .first i) ⟨r, hi, ha, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  have hs : 0 < s := pos_iff_ne_zero.2 fun h1 => h0 (h1 ▸ P1697.G_zero v)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  filter_upwards [hI.near T.base hv (half_pos hs'), F.eq, jump_facts E hi ha hj] with j h1 h2 ⟨_, _, _, _, _, _, _, _, _, h3⟩
  have h4 : f j = stp p ω h m n (.beforeJump i) j := by rw [← h2, P1514.val, P865.firstAt_eq hi]; exact h3
  rw [← h4]
  by_contra h5
  rw [Nat.eq_zero_of_not_pos h5, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hs'] at h1
  linarith

/-- **The active slot just before a requested jump** was not on the boundary at an earlier cut. -/
theorem fresh_top (N : New p ω h m) {t : MosaicTime} (ht : IsCut h n t) : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n (.beforeJump i) j →
    ∀ z y, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y →
      y.frame.active ∉ z.disk.boundary := by
  have hu : IsCut h n (.beforeJump i) := .before hi ha hj
  filter_upwards [N n t i .left ht hu, N n t i .right ht hu, trace_pos E (named_jump hi ha hj)] with j h1 h2 ⟨c, h3, h4⟩ h5 z y hz hy hm
  obtain ⟨s, hs⟩ := top_old h3 h4 h5 hz hy hm
  cases s with
  | left => exact h1 ⟨z, y, hz, hy, hs⟩
  | right => exact h2 ⟨z, y, hz, hy, hs⟩

/-- A requested jump is not the step after another requested jump. -/
theorem not_next {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (ha' : r'.address = n) (hj' : r'.isJump = true) :
    ¬ ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = stp p ω h m n (.beforeJump i') j + 1 := by
  intro H
  have T := typ_of E.set
  obtain ⟨a, v, hv, hf⟩ := P1514.node_of T (named_jump hi ha hj)
  obtain ⟨f, s, F⟩ := P1514.lab_ends T hv hf (u := .first i) ⟨r, hi, ha, .inr (.inl hj)⟩
  obtain ⟨-, k1⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  obtain ⟨f', s', F'⟩ := P1514.lab_ends T hv hf (u := .first i') ⟨r', hi', ha', .inr (.inl hj')⟩
  obtain ⟨h0, k2⟩ := F'.jump (.inl ⟨i', r', rfl, hi', hj'⟩)
  have e : ∀ᶠ j in atTop, f j = f' j + 1 := by
    filter_upwards [H, F.eq, F'.eq, jump_facts E hi ha hj, jump_facts E hi' ha' hj'] with j h1 h2 h3 ⟨_, _, _, _, _, _, _, _, _, h4⟩ ⟨_, _, _, _, _, _, _, _, _, h5⟩
    rw [← h2, ← h3, P1514.val, P1514.val, P865.firstAt_eq hi, P865.firstAt_eq hi']
    change (pc p ω h m i r j).first = (pc p ω h m i' r' j).first + 1
    rw [h4, h5, h1]
  obtain rfl := same_time T.base hv F.isEnd (.inr ⟨h0, f', 1, le_rfl, k2, .of_forall fun _ => rfl⟩) e
  obtain ⟨j, h1, h2⟩ := (e.and (k1.same T.base hv k2)).exists
  omega
end jump

end CriticalFK.P2261
