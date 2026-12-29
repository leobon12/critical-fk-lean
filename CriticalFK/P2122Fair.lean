import CriticalFK.P2122Fate
import CriticalFK.P964Pool
import CriticalFK.P865Labels
import CriticalFK.P866Heights
import CriticalFK.P2123Good
import CriticalFK.P1644

/-! P2122: at almost every sample the slots near a marked slot have, from some size on, the same fate in each moving piece. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

/-- The slots near label number k of the caller of piece t have one fate. -/
def Fair (c : FiniteChartCode) (t k : ℕ) (δ : ℝ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ r q y y' d v, requestAt c t = some r → (finiteMosaicPieces x P c.key.requests m)[t]? = some q → q.before = some y → q.after = some y' →
    mosaicCaller x r.address = some d → d.targetAt x.2.1 k = some v → v ∈ pointed y →
      Safe δ (pointed y) (pointed y') v ∨ Twin δ d.originalRim (pointed y) (pointed y') v

theorem Fair.mono {c t k δ δ' x P m} (h : Fair c t k δ x P m) (hd : δ' ≤ δ) : Fair c t k δ' x P m :=
  fun r q y y' d v h1 h2 h3 h4 h5 h6 h7 => (h r q y y' d v h1 h2 h3 h4 h5 h6 h7).imp (·.mono hd) (·.mono hd)

theorem mem_pointed {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} {u : ℕ} : u ∈ pointed z ↔ u ∈ z.disk.boundary := List.mem_rotate

section states
variable {x : PalmSample} {n : S12.Address} {d : FanCaller (ST1.representative x.2.1.1.1)}

/-- An entry of the old rim with a dart in the disk of a state is a slot at every state before. -/
theorem rim_slot (hc : mosaicCaller x n = some d) {i j : ℕ} (hij : i ≤ j) {y w} (hy : mosaicState x n i = some y) (hw : mosaicState x n j = some w)
    {u : ℕ} (hu : u ∈ d.originalRim) {a} (ha : a ∈ range w.disk.dart) (hau : sideNumber a = u) : u ∈ y.disk.boundary ∧ u ∈ d.disk.boundary := by
  have hz := state_zero hc
  set z : PeelState (ST1.representative x.2.1.1.1) := ⟨d.disk, frameAt d.disk.boundary d.sourceIndex
    (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))⟩
  obtain ⟨a₀, h0⟩ := (P872.state_anti hc (Nat.zero_le j) hz hw).2 ha
  have hC := P964.clear_mosaic n hc
  have h1 : u ∈ z.disk.boundary := by
    have := P1232.mem_of_slot (hC.rim a₀ (by rw [h0, hau]; exact hu))
    rwa [h0, hau] at this
  obtain ⟨a₁, h2⟩ := (P872.state_anti hc hij hy hw).2 ha
  refine ⟨?_, h1⟩
  have := P1232.mem_of_slot (P866.old_later hc (Nat.zero_le i) hz hy a₁ (by rw [h2, hau]; exact h1))
  rwa [h2, hau] at this

theorem dart_of {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {u : ℕ} (h : u ∈ D.boundary) : ∃ a ∈ range D.dart, sideNumber a = u := by
  obtain ⟨i, -, a, -, h2⟩ := (P656.boundary_mem _).1 h
  exact ⟨_, ⟨a, rfl⟩, h2⟩

/-- A slot of the old rim on a detached disk was there up to that step and is not there later. -/
theorem child_fate (hc : mosaicCaller x n = some d) {q : ℕ} {e} (he : (mosaicTrace x n)[q]? = some e) {u : ℕ} (hu : u ∈ d.originalRim)
    (hue : u ∈ e.child.boundary) {i : ℕ} {y} (hy : mosaicState x n i = some y) : u ∈ y.disk.boundary ↔ i ≤ q := by
  obtain ⟨z, hz, -, -, hs, hw⟩ := P872.step_data hc he
  obtain ⟨a, ha, hau⟩ := dart_of hue
  constructor
  · intro h
    by_contra hn
    obtain ⟨b, hb, hbu⟩ := dart_of h
    have h1 := (P872.state_anti hc (by omega : q + 1 ≤ i) hw hy).2 hb
    exact disjoint_left.1 hs.disj ha (sideNumber_injective (hau.trans hbu.symm) ▸ h1)
  · exact fun h => (rim_slot hc h hy hz hu (hs.child ha) hau).1

/-- **The target is safe** if both sides stay long. -/
theorem safe_target (hc : mosaicCaller x n = some d) {l r : ℕ} (hlr : l < r) (hr : r ≤ (mosaicTrace x n).length) {z z'}
    (hz : mosaicState x n l = some z) (hz' : mosaicState x n r = some z') {v : ℕ} (hv : d.target x.2.1 = some v) {δ : ℝ}
    (hL : ∀ σ, δ ≤ low x n l r σ) : Safe δ (pointed z) (pointed z') v := by
  have W := window hc hlr hr hz hz'
  have vz := P1649.valid_state hc (by omega) hz
  have hnd : (pointed z).Nodup := List.nodup_rotate.2 (P656.boundary_nodup z.disk vz.1)
  have hT : (pointed z).idxOf v = sideLen x n l .left + 1 := by
    have := W.target
    rw [hv] at this
    obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 this
    rw [← q2, hnd.idxOf_getElem]
  have hlen : (pointed z).length = sideLen x n l .left + sideLen x n l .right + 2 := by
    rw [pointed_rim vz, rim_len, side_of hz, side_of hz]; rfl
  have l1 := (low_le (x := x) (n := n) l r hlr.le .left).1
  have l2 := (low_le (x := x) (n := n) l r hlr.le .right).1
  have d1 := hL .left; have d2 := hL .right
  have l1' : (low x n l r .left : ℝ) ≤ sideLen x n l .left := by exact_mod_cast l1
  have l2' : (low x n l r .right : ℝ) ≤ sideLen x n l .right := by exact_mod_cast l2
  unfold Safe
  rw [hT, hlen]
  push_cast
  refine ⟨by linarith, by linarith, fun i e he hi => ?_⟩
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  have c1 : sideLen x n l .left + 1 ≤ i + low x n l r .left := by
    exact_mod_cast (show (sideLen x n l .left : ℝ) + 1 ≤ i + low x n l r .left by linarith)
  have c2 : i ≤ sideLen x n l .left + 1 + low x n l r .right := by
    exact_mod_cast (show (i : ℝ) ≤ sideLen x n l .left + 1 + low x n l r .right by linarith)
  have := W.old i (by unfold loss; omega) (by rw [hlen]; unfold loss; omega)
  exact List.mem_of_getElem? (this.trans he)

/-- **A label of a detached disk is a twin** of the slots near it. -/
theorem twin_child (hc : mosaicCaller x n = some d) {l r : ℕ} {z z'}
    (hz : mosaicState x n l = some z) (hz' : mosaicState x n r = some z') {q : ℕ} {e} (he : (mosaicTrace x n)[q]? = some e) {v : ℕ} {δ : ℝ} (h0 : 0 ≤ δ)
    (hv : v ∈ d.originalRim) (hvz : v ∈ pointed z) (h1 : δ ≤ d.originalRim.idxOf v) (h2 : (d.originalRim.idxOf v : ℝ) + δ ≤ d.originalRim.length)
    (hn : ∀ u ∈ d.originalRim, |(d.originalRim.idxOf u : ℝ) - d.originalRim.idxOf v| ≤ δ → u ∈ e.child.boundary) :
    Twin δ d.originalRim (pointed z) (pointed z') v := by
  have hve := hn v hv (by simpa using h0)
  have hl := (child_fate hc he hv hve hz).1 (mem_pointed.1 hvz)
  refine ⟨h1, h2, fun u hu hd => ?_⟩
  have hue := hn u hu hd
  exact ⟨mem_pointed.2 ((child_fate hc he hu hue hz).2 hl), by
    rw [mem_pointed, mem_pointed, child_fate hc he hu hue hz', child_fate hc he hv hve hz']⟩

end states

/-- The steps of a moving piece are cuts of its caller. -/
theorem piece_cuts {c : FiniteChartCode} {t : ℕ} {r} (hr : requestAt c t = some r) (hm : r.isSweep = true ∨ r.isJump = true) :
    ∃ τ τ', IsCut c.key.requests r.address τ ∧ IsCut c.key.requests r.address τ' ∧ ∀ x P m, c.Realized x P m → ∀ p : MosaicPiece x,
      (finiteMosaicPieces x P c.key.requests m)[t]? = some p → p.first = requestStep x P (mosaicRequests c.key.requests) m r.address τ ∧
        p.last = requestStep x P (mosaicRequests c.key.requests) m r.address τ' := by
  have hr' : (mosaicRequests c.key.requests)[t]? = some r := hr
  have rd : ∀ {x P m} {p : MosaicPiece x}, (finiteMosaicPieces x P c.key.requests m)[t]? = some p →
      p = readMosaicPiece x P (mosaicRequests c.key.requests) m t r := fun {x P m p} hp => by
    have h := P1118.piece_get hp
    have hg := P1192.pieces_get c x P m t
    rw [hr, hp] at hg
    rw [Option.some.inj (show some p.request = some r from hg)] at h
    exact h
  rcases hm with hm | hm
  · cases r with
    | sweep a u v =>
      have := List.mem_of_getElem? hr'
      exact ⟨u, v, .sweep_first this, .sweep_last this, fun x P m hx p hp => by rw [rd hp]; exact ⟨rfl, rfl⟩⟩
    | _ => cases hm
  · refine ⟨.beforeJump t, .afterJump t, .before hr' rfl hm, .after hr' rfl hm, fun x P m hx p hp => ?_⟩
    have hv := (P865.adm_of hx.1).valid t r hr'
    have h1 := (P865.jump_step hr' hm hv).1
    obtain ⟨z, e, h2, h3, -⟩ := P865.jump_before hr' hm hv
    obtain ⟨d, hd⟩ := P1118.caller_of_trace h3
    obtain ⟨_, _, -, -, h4, -⟩ := P872.jump_read hd hm rfl hv
    rw [P865.firstAt_eq hr'] at h1
    rw [rd hp]
    exact ⟨by simp [requestStep, h1], by rw [h4]; simp [requestStep, h1]⟩

end CriticalFK.P2122
