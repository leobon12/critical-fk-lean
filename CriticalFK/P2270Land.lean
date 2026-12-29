import CriticalFK.P2262Law
import CriticalFK.P2257Jump
import CriticalFK.P2254Clear

/-! P2270, part 1: the length of a side after a requested bridge on this side is far from the least length of the side in any earlier window (`land_far`).
If both had one limit, the limit path would take the value after a jump also before the jump (`P2262.Clean.again`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1153 P1374 P1647
open P1644 (Set3 num mn mn_arg sw J cut_all len)
open P2254 (lw Wn win_of)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

theorem land_far (S : Set3 p ω m) (hC : P2262.Clean (p.limit ω)) (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n)
    (hj : r.isJump = true) {s : F14.Side} (hs : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j + 1) s ≠ sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s)
    {t u : MosaicTime} (W : Wn p ω h m n t u) (hu : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) {c : ℝ}
    (l1 : Tendsto (fun j => (lw p ω h m n s t u j : ℝ) / p.scale j) atTop (𝓝 c))
    (l2 : Tendsto (fun j => (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j + 1) s : ℝ) / p.scale j) atTop (𝓝 c)) : False := by
  have g := S.ready.base
  obtain ⟨a, v, I, τ, hv, hf, h0, hI, hE, e0⟩ := P2257.jump_time E hi ha hj
  have F := S.fine a v hv
  have hc : Here p ω n := (jump_facts E hi ha hj).mono fun j ⟨c, _, _, h1, _⟩ => ⟨c, h1⟩
  have hlen : ∀ᶠ j in atTop, I j < (mosaicTrace (p.finite j ω) n).length := by
    filter_upwards [jump_facts E hi ha hj, e0] with j ⟨_, z, e, _, _, _, h4, _⟩ h5
    rw [← h5]; exact (List.getElem?_eq_some_iff.1 h4.2).1
  have hV := E.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C₁, r1⟩ := cut_all S hv hf hc hV W.fst
  obtain ⟨f', y, C₂, r2⟩ := cut_all S hv hf hc hV W.lst
  have w : P1644.Win p ω a v f f' x y := ⟨C₁, C₂, by filter_upwards [W.le, r1, r2] with j h1 h2 h3; rw [stp, stp, h2.1, h3.1] at h1; exact h1⟩
  have e1 : ∀ᶠ j in atTop, lw p ω h m n s t u j = mn p ω a f f' (num s) j := by
    filter_upwards [hc, hf, r1, r2] with j ⟨c, q0⟩ q1 q2 q3
    simp only [lw, lowAt, q2.1, q3.1]
    rw [P1644.low_mn q0 q1 q3.2 s]
  have after : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j + 1) s = len p ω a j (I j + 1) (num s) ∧
      sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s = len p ω a j (I j) (num s) := by
    filter_upwards [hc, hf, hlen, e0] with j ⟨c, h1⟩ h2 h3 h4
    rw [h4]
    exact ⟨P1644.sideLen_eq h1 h2 h3 s, P1644.sideLen_eq h1 h2 h3.le s⟩
  -- the jump time comes before the end of the path
  have hτ : (τ : ℝ≥0∞) < life v := by
    obtain ⟨f₂, y₂, C, e⟩ := cut_all S hv hf hc hV (.before hi ha hj)
    obtain rfl := same_time g hv C.fin hE (by filter_upwards [e, e0] with j r1 r2; rw [← r1.1]; exact r2)
    exact C.lt
  obtain ⟨s', hne, hss⟩ := P1644.other (num s)
  have pos : ∀ k, 0 < sw v k τ := by
    intro k
    by_contra hk
    obtain ⟨k', hk', -⟩ := P1644.other k
    exact F τ τ 0 hτ ⟨k, k', hk', .inr (.inl (.inl (not_lt.1 hk)))⟩
  have hJ : J (sw v (num s)) τ := by
    intro e
    obtain ⟨j, h1, h2, h3⟩ := ((P1644.still_of g hv hne hss hτ h0 hI e).and (after.and hs)).exists
    rw [h2.1, h2.2] at h3
    exact h3 h1.symm
  have c1 : c = sw v (num s) τ := by
    refine tendsto_nhds_unique l2 ((P1644.lim_after g hv hτ h0 hI le_rfl ((P1644.at_next h0 hI).tendsto g hv) (.of_forall fun j => Nat.lt_succ_self _) (num s)).congr' ?_)
    filter_upwards [after] with j hj; rw [hj.1]
  -- a step where the least length is taken
  obtain ⟨k, hk⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' (num s)
  have hU := Ultrafilter.of_le (atTop : Filter ℕ)
  have hk' := w.le.mono hk
  obtain ⟨θ, b, b1, b2, b3, b4, b5, -⟩ := P1644.seen g hv F w (num s) hU (hU (hk'.mono fun j h => h.1)) (hU (hk'.mono fun j h => h.2.1))
  obtain rfl : b = c := tendsto_nhds_unique (b5.congr' (hU (by filter_upwards [hk', e1] with j h1 h2; rw [h2, h1.2.2]; simp))) (l1.mono_left hU)
  have hle : ∀ᶠ j in atTop, k j ≤ I j := by
    filter_upwards [hk', r2, hu, e0] with j h1 h2 h3 h4
    rw [stp, h2.1, h4] at h3
    exact h1.2.1.trans h3
  have hθ : θ ≤ τ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto b4.time ((at_tendsto g hv hI).mono_left hU) (hU (by
    filter_upwards [hle, (T_atTop g.scale).eventually_gt_atTop 0] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1) r2.le)))
  rcases hθ.lt_or_eq with h1 | rfl
  · have := hC.again (P661.sideOf a).1 (P661.sideOf a).2
    rw [P661.sideAddress_sideOf, (P1680.pathAt_eq hv).1] at this
    have q := b4.val g hv b3
    rw [c1] at q
    exact this ⟨(θ, τ), add_pos (pos 0) (pos 1), num s, h1, hJ, q⟩
  · rcases b4.jump h0 I hI with q | q
    · exact hJ (q.2.symm.trans c1)
    · obtain ⟨j, h1, h2⟩ := (q.1.and (hU hle)).exists
      omega

end CriticalFK.P2270
