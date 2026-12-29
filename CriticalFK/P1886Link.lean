import CriticalFK.P1886Good
import CriticalFK.P1886Path
import CriticalFK.P1804Kept

/-! P1886: for a stable code the callers on the way to a consumer form a line of designated bridges (`line_of`), and the time at which a consumer begins is a cut (`cut_of_consumer`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1886
open I01 S08 P799 P965 P1374 P1645 P1647 P1338 P1649 P873
open P865 (Occurs Chains firstAt firstAt_eq adm_of jump_step isBridge)
open P1514 (birthStep)
open P866 (Steady reqs)
open P1801 (Comm Ports adr)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {a a0 : S12.Address} {c : FiniteChartCode}

theorem step_before {x : PalmSample} {P : ℝ} (hx : c.Realized x P m) {i r} (hi : (reqs c)[i]? = some r) (hj : r.isJump = true) :
    requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) = firstAt x P m (reqs c) i ∧
    requestStep x P (mosaicRequests c.key.requests) m r.address (.afterJump i) = firstAt x P m (reqs c) i + 1 := by
  have h := (jump_step hi hj ((adm_of hx.1).valid i r hi)).1
  have h : designatedStep x P (mosaicRequests c.key.requests) m r.address i = some (firstAt x P m (reqs c) i) := h
  simp only [requestStep, h, Option.getD_some, Option.map_some, and_self]

/-- **One designated bridge.** -/
theorem link_of (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hC : Chains c) (hS : Steady c) {s : ℕ}
    (ho : Occurs (reqs c) (child a s)) (hh : Here p ω (child a s)) {x0 : PalmSample} {P0 : ℝ} {m0 : MosaicMarks} (hx0 : c.Realized x0 P0 m0) {v : ℕ}
    (hv : v ∈ P866.rim x0 a) (hv' : v ∈ P866.rim x0 (child a s)) : Link p ω c.key.requests m a (child a s) := by
  obtain ⟨i, r, hi, hj, hra, hb⟩ := P1804.birth_same hC hS ho hx0 (List.ne_nil_of_mem hv')
  subst hra
  -- the jump is a bridge at `x0`
  obtain ⟨d, hd, hdv⟩ := P1804.caller_of_rim hv'
  obtain ⟨d1, k1, k2⟩ := P1647.slot_of hdv
  obtain ⟨e0, σ, k0, he0, hs0, -⟩ := P1805.place_step ⟨d, hd⟩ hv (P1804.lies_of (P1804.dart_of_rim hv' k2) k2)
  rw [← hb x0 P0 m0 hx0 (List.ne_nil_of_mem hv')] at he0
  have hbr : isBridge r = true := by
    rcases P865.jump_kind (adm_of hx0.1) hi hj rfl he0 with ⟨-, h, -⟩ | ⟨⟨_, _, h⟩, -⟩
    · exact h
    · rw [hs0] at h; cases h
  have main : ∀ᶠ j in atTop, ∃ z e, ∃ k : ℕ, BornAt (p.finite j ω) (p.scale j) c.key.requests m r.address (child r.address s) i z e ∧ e.step = .bridge σ k ∧
      rimLen (p.finite j ω) (child r.address s) = k ∧ k + 2 ≤ sideLen (p.finite j ω) r.address (firstAt (p.finite j ω) (p.scale j) m (reqs c) i) σ ∧
      sideLen (p.finite j ω) r.address (firstAt (p.finite j ω) (p.scale j) m (reqs c) i + 1) σ =
        sideLen (p.finite j ω) r.address (firstAt (p.finite j ω) (p.scale j) m (reqs c) i) σ - k - 2 := by
    filter_upwards [hR, hh, G.rim_top hh 1] with j hx ⟨d, hd⟩ hpos
    have hne : P866.rim (p.finite j ω) (child r.address s) ≠ [] := fun h => by
      rw [← P1805.rim_length, h] at hpos; simp at hpos
    have hst := hb _ _ _ hx hne
    obtain ⟨c1, e, q3, q4, hde⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := P872.step_data q3 q4
    have H := P1804.alive_of q4
    obtain ⟨e', he', -, -, h3⟩ := child_rel H ⟨d, hd⟩
    cases q4.symm.trans he'
    have hstep : ∃ k, e.step = .bridge σ k := by
      have h1 := P1804.side_same hS hx hx0 hi hj (by rw [hst]; exact q4) he0
      rcases P865.jump_kind (adm_of hx.1) hi hj rfl (by rw [hst]; exact q4) with ⟨⟨σ', k, h⟩, -⟩ | ⟨-, h, -⟩
      · rw [h, hs0] at h1
        obtain rfl : σ' = σ := h1
        exact ⟨k, h⟩
      · rw [hbr] at h; cases h
    obtain ⟨k, hk⟩ := hstep
    obtain ⟨g1, g2, g3, -⟩ := h3 σ k hk
    refine ⟨z, e, k, ⟨⟨?_, ?_⟩, c1, q3, (by rw [hd, hde])⟩, hk, ?_, (by rw [hst]; exact g1), (by rw [hst]; exact g2)⟩
    · rw [(step_before hx hi hj).1, hst]; exact hz
    · rw [(step_before hx hi hj).1, hst]; exact q4
    · rw [← P1805.rim_length, P1804.rim_eq hd, g3 d hd]
  refine ⟨⟨i, r, hi, rfl, hj, main.mono fun j ⟨z, e, k, h1, h2, _⟩ => ⟨z, e, σ, k, h1, h2⟩⟩, i, r, σ, hi, rfl, hj, ?_⟩
  filter_upwards [main, hR] with j ⟨z, e, k, _, _, h1, h2, h3⟩ hx
  unfold lowAt
  rw [low_self, low_self, (step_before hx hi hj).1, (step_before hx hi hj).2, h1]
  dsimp only
  rw [h3]
  omega

/-- **The line.** -/
theorem line_of (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hC : Chains c) (hS : Steady c)
    {x0 : PalmSample} {P0 : ℝ} {m0 : MosaicMarks} (hx0 : c.Realized x0 P0 m0) {v : ℕ} : ∀ {L}, Way a0 L → (∀ a ∈ L, v ∈ P866.rim x0 a ∧ Here p ω a ∧ (a ≠ [] → Occurs (reqs c) a)) →
      Line (Link p ω c.key.requests m) L := by
  intro L h
  induction h with
  | one => exact fun _ => .one a0
  | @cons b l' s h ih =>
    intro hL
    have h1 := hL _ List.mem_cons_self
    have h2 := hL b (by simp)
    exact .cons (ih fun a ha => hL a (List.mem_cons_of_mem _ ha))
      (link_of G hR hC hS (h1.2.2 (List.ne_nil_of_length_pos (by rw [child_length]; omega))) h1.2.1 hx0 h2.1 h1.1)

/-- The consumer begins at a cut. -/
theorem cut_of_consumer {i r} (hi : (reqs c)[i]? = some r) (hm : P866.moves r = true) :
    ∃ τ, IsCut c.key.requests r.address τ ∧ ∀ x P, c.Realized x P m → requestStep x P (mosaicRequests c.key.requests) m r.address τ = firstAt x P m (reqs c) i := by
  have hmem := List.mem_of_getElem? hi
  by_cases hj : r.isJump = true
  · exact ⟨.beforeJump i, .before hi rfl hj, fun x P hx => (step_before hx hi hj).1⟩
  · cases r with
    | central t u => cases hm
    | fresh a => cases hm
    | sweep n t u => exact ⟨t, .sweep_first hmem, fun x P _ => by rw [firstAt_eq hi]; rfl⟩
    | terminal n t => exact ⟨t, .stop hmem, fun x P _ => by rw [firstAt_eq hi]; rfl⟩
    | _ => exact (hj rfl).elim

end CriticalFK.P1886
