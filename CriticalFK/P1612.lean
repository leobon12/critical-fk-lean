import CriticalFK.P1612Outside
import CriticalFK.P1158Plan

/-! P1612: a sample with a new filling of the disk at l exists and has the right weight (`P1158.Gap1`). -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P1612
open I01 S03 S08 S48 P490 P1158

theorem chosen {x : PalmSample} (hb : x.2.2.2 = false) (c : P191.CutCode) (hc : P659.readCode x = c) :
    ∃ e : Sd x ≃ RingDart c.2.2.1 c.2.2.2,
      CutDarts ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 c e ∧
      embeddedCut (markedLoop x) = some (P659.ringDisk e x.2.2 false,P659.ringDisk e x.2.2 true) := by
  subst hc; exact P659.chosen_cut hring x hb

theorem swap_left {K a a' b f g : ℝ≥0∞} (h : a' * f = a * g) : K * (a' * b) * f = K * (a * b) * g := by
  calc K * (a' * b) * f = K * b * (a' * f) := by ring
    _ = K * b * (a * g) := by rw [h]
    _ = K * (a * b) * g := by ring

theorem refill (P : ℝ) (l : S12.Address) (y : PalmSample) (D : ED y) (hP : 1 < P) (hy : palmWeight P y ≠ 0)
    (hD : HoleDisk l y D) (hp : 0 < D.filling.1) (F : Disk D.filling.1) :
    ∃ (x' : PalmSample) (D' : ED x') (ρ : Sd y → Sd x' → Prop), palmWeight P x' ≠ 0 ∧
      Outside y x' D D' ρ ∧ D'.filling = ⟨D.filling.1,F⟩ ∧
      S48.mixedCode P {P659.readCode x'} * P480.fWeight D.filling =
        S48.mixedCode P {P659.readCode y} * P480.fWeight ⟨D.filling.1,F⟩ := by
  obtain ⟨hb, hblue, hwin⟩ := P659.weight_support hy
  obtain ⟨d, hd, hcore⟩ := hD
  have hloc := P1311.caller_located hb hd
  have hinj := P505.finiteCaller_injective y l hd
  obtain ⟨⟨⟨k, m⟩, w, A, B⟩, hc⟩ : ∃ c, P659.readCode y = c := ⟨_, rfl⟩
  have hper := code_per hb
  rw [hc] at hper
  obtain ⟨hk, hm⟩ := Prod.mk.inj hper
  rw [← hk] at hblue
  rw [← hk, ← hm] at hwin
  obtain ⟨e, H, hcut⟩ := chosen hb _ hc
  obtain ⟨s, hu⟩ := caller_up hd (f := fun s => P659.ringDisk e y.2.2 s) hcut
  generalize d.disk = E at hcore hloc hinj hu
  obtain ⟨Fl, dt, t, b⟩ := E
  obtain ⟨Fl', dt', t', b'⟩ := D
  cases hcore
  have hloc' : P659.Located (⟨Fl,dt,t',b⟩ : ED y) := ⟨⟨hloc.flip, hloc.cross, hloc.vertex, hloc.color, hloc.rim⟩, hloc.next⟩
  obtain ⟨G', j, j', ρ', h, hj⟩ := hu Fl ⟨Fl.1,F⟩ _ _ _ _ (DT.refl rfl)
  have good : ∀ {x' : PalmSample} {c : P191.CutCode}, x'.2.2.2 = false → P659.readCode x' = c → c.1 = (k,m) →
      palmWeight P x' ≠ 0 := by
    intro x' c h1 h2 h3
    have h4 := code_per h1
    rw [h2, h3] at h4
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    exact weight_ne (by linarith) h1 (h5 ▸ hblue) (by rw [← h5, ← h6]; exact hwin)
  cases s with
  | false =>
    obtain ⟨k', A'⟩ := G'
    obtain rfl : k' = k := h.per
    obtain ⟨x', hb', hc'⟩ := code_exists ⟨(k',m),w,A',B⟩ (Nat.add_pos_left hblue m)
    obtain ⟨e', H', -⟩ := chosen hb' _ hc'
    refine ⟨x', _, _, good hb' hc' rfl, outside_of H H' false hloc' hinj hp h rfl hj (tw_ring_left h B w)
      (fun _ => .inr rfl), rfl, ?_⟩
    have hw : P480.fWeight ⟨k',A'⟩ * P480.fWeight Fl = P480.fWeight ⟨k',A⟩ * P480.fWeight ⟨Fl.1,F⟩ := h.weight
    rw [hc', hc, code_atom, code_atom]
    exact swap_left hw
  | true =>
    obtain ⟨m', B'⟩ := G'
    obtain rfl : m' = m := h.per
    obtain ⟨x', hb', hc'⟩ := code_exists ⟨(k,m'),w,A,B'⟩ (Nat.add_pos_left hblue m')
    obtain ⟨e', H', -⟩ := chosen hb' _ hc'
    refine ⟨x', _, _, good hb' hc' rfl, outside_of H H' true hloc' hinj hp h rfl hj (tw_ring_right h A w)
      (fun _ => .inr rfl), rfl, ?_⟩
    have hw : P480.fWeight ⟨m',B'⟩ * P480.fWeight Fl = P480.fWeight ⟨m',B⟩ * P480.fWeight ⟨Fl.1,F⟩ := h.weight
    rw [hc', hc, code_atom, code_atom, mul_comm (P480.fWeight ⟨k,A⟩), mul_comm (P480.fWeight ⟨k,A⟩)]
    exact swap_left hw

theorem Gap1_of : CriticalFK.P1158.Gap1 := by
  intro P l x u D hP hx hD hp F
  obtain ⟨x', D', ρ, h1, h, h3, h4⟩ := refill P l (withTape x u) D hP hx hD hp F
  exact ⟨x', D', ρ, h1, ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located, h.located', h.left, h.right,
    h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩, h3, h4⟩

#print axioms Gap1_of
end CriticalFK.P1612
