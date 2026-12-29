import CriticalFK.P1931Data
import CriticalFK.P1927Loc

/-! P1931: the edge of every flag of the step of the aperture (its ring and the disk in use). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

/-- A flag of the step of the aperture lies in the disk in use or in the ring. -/
theorem seam_cases (hk : W.Ok e r P) {u : Flag n} (h : u ∈ W.seamFlags) : .inl u ∈ range W.used.dart ∨
    e.kind = .positive ∧ ∀ {l g side runs lk bse rt}, RingOne W e P l g side runs lk bse rt → ∃ i b, i < (wd l).length ∧ lk i b = .inl u := by
  have w := mainW hk
  rcases (P1927.seam_iff hk).1 h with ⟨hA, h1⟩ | ⟨hA, h1⟩
  · rcases hk.kind with hp | hp
    · rcases own_cases (w.geo _ hA.le) (w.step _ hA) h1 with h2 | ⟨side, runs, i, b, h2, h3⟩
      · exact .inl h2
      · refine .inr ⟨hp, fun {l g side' runs' lk bse rt} H => ⟨i, b, H.seam.1 ⟨hp, side, runs, ?_, h3⟩⟩⟩
        obtain ⟨x, hx, hx'⟩ := stp_some hA
        rw [hx, Option.map_some]; rw [h2] at hx'; rw [hx']
    · left
      rcases own_cases (w.geo _ hA.le) (w.step _ hA) h1 with h2 | ⟨side, runs, i, b, h2, h3⟩
      · exact h2
      · exact (loss_bridge hk hp hA side runs h2).elim
  · left
    unfold Stage.used
    rwa [hA, ← P1927.last_child hk, P1927.last_state hk]

section Main
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')
include D

local notation "FarC" => Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P)
local notation "EE" => Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P)

/-- The edge under an outer base of the ring. -/
theorem outer_edge {l g side runs lk bse rt} (H : RingOne W' e P l g side runs lk bse rt) (hp : e.kind = .positive) {m : ℕ} (hm : m < l.length) {b u'}
    (hu : lk (basePos l m) b = .inl u') : EE (bs M' u') := by
  have hk' := D.tw.ok'
  have hb := D.big
  have w := mainW hk'
  have cu := hk'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have hA := H.D.lt
  obtain ⟨p, -⟩ := hk'.past hp
  have at0 := (at_base l m hm).1
  have hi := (List.getElem?_eq_some_iff.1 at0).1
  have e1 : bs M' u' = bse (basePos l m) := (H.R.tri hi hu).2
  have hw : W'.Seam e (basePos l m) b u' := H.seam.2 ⟨hi, hu⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have pos : 0 < (W'.main.state W'.step).filling.1 := (step_facts (w.geo _ hA.le) (w.step _ hA)).1.pos
    obtain ⟨s, hs⟩ := sd_exists _ pos
    obtain ⟨b', t, h1, h2⟩ := H.D.root.1 s hs
    have h3 : bs M' t = bs M' u' := by
      rw [e1, ← (H.R.tri hi (H.seam.1 h1).2).2]
    rw [← h3, h2]
    obtain ⟨p', hp'⟩ : ∃ p', s = .inr p' := by
      have : tutteFlip M' (bs M' t) = s := by rw [h2, P70.tutteFlip_involutive]
      exact ⟨_, this.symm⟩
    refine .inr (.inr ⟨.inl ⟨t, h2, outs_place hk' hb H.D h1 hm (.inl (by have := H.D.room; omega))⟩, ?_⟩)
    rw [P70.tutteFlip_involutive, hp']
    exact .inl (out_before hk' hb (by omega) le_rfl pos (hp' ▸ hs))
  · obtain ⟨j, hj, h1, -⟩ := H.R.outer m h0 hm
    have h2 : bs M' u' ∈ range (W'.main.state (W'.step+1)).dart := e1 ▸ sd_mem h1
    have fl : ∀ x ≤ W'.trace.steps.length, ∀ {s}, s ∈ range (W'.main.state x).dart → tutteFlip M' s ∈ range (W'.main.state x).dart := fun x hx _ h => mem_flip (w.geo x hx) h
    obtain ⟨S, Hd, -⟩ := main_duo hb D.tw D.disj
    obtain ⟨p', hp'⟩ : ∃ p', tutteFlip M' (bs M' u') = .inr p' := ⟨_, rfl⟩
    rcases Walk.ownerB (S := W'.main.state) (show W'.step+1 ≤ W'.trace.steps.length from hA) (le_refl W'.trace.steps.length) h2 with ⟨y, hy0, hy, h3, h4⟩ | h3
    · have h3' := fl y hy.le h3
      have h4' : tutteFlip M' (bs M' u') ∉ range (W'.main.state (y+1)).dart := fun h => h4 (by have := fl (y+1) hy h; rwa [P70.tutteFlip_involutive] at this)
      by_cases hg : W'.base - outerCut e r false ≤ y ∧ y < W'.base + outerCut e r true
      · exact Hd.edge hg.1 (by omega) h3 h4
      rw [hp'] at h3' h4'
      exact .inr (.inr ⟨P1927.side_far hb Hd hy (by omega) (by omega) h3 h4, hp' ▸ P1927.side_far hb Hd hy (by omega) (by omega) h3' h4'⟩)
    · have h3' := fl _ le_rfl h3
      rw [hp'] at h3'
      exact .inr (.inr ⟨last_far hb Hd hA h3, hp' ▸ last_far hb Hd hA h3'⟩)

/-- **The edge of every flag of the step of the aperture.** -/
theorem seam_edge {u' : Flag n'} (hu : u' ∈ W'.seamFlags) : EE (bs M' u') := by
  have hk' := D.tw.ok'
  rcases seam_cases hk' hu with h | ⟨hp, h⟩
  · exact used_edge D (has_seam (P1927.used_geo hk') h).2
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one hk' D.big hp
    obtain ⟨i, b, hi, h1⟩ := h H
    obtain ⟨m, hm, rfl | ⟨t, ht, rfl⟩⟩ := pos_cases l hi
    · exact outer_edge D H hp hm h1
    · refine used_edge D ?_
      change bs M' u' ∈ _
      rw [(H.R.tri hi h1).2]
      exact sd_mem (H.R.inner m hm t ht)
end Main

end CriticalFK.P1931
