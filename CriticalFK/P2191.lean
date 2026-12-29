import CriticalFK.P2191Read
import CriticalFK.P2114Plan

/-! P2191: **marked places are cuts among the places** (`Gap8_of : P2114.Gap8`), by induction over the readings of y (`Setting.spotted`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114 P1998
open P1153 (path)

theorem low_nonneg {v : SurfaceInput} (S : Sides v) {b p} (hp : nodeAt v b = some p) {s} {a t : Cut} (h : Le a t) (ht : (t.1 : ℝ≥0∞) < lifeOf p) : 0 ≤ lowLim (path p) s a t := by
  refine le_csInf (low_ne _ s h) ?_
  rintro x (⟨r,-,h2,-,rfl⟩ | ⟨h1,h2,rfl⟩)
  · exact (S.pos b p s r hp (lt_of_le_of_lt (by exact_mod_cast h2) ht)).le
  · have := val_nonneg S (s := s) (t := a) hp (lt_of_le_of_lt (by exact_mod_cast h2) ht)
    rwa [valAt, h1] at this

theorem sh_le_iff {T : ℝ≥0 ≃o ℝ≥0} {a b : Cut} (h : Le (sh T a) (sh T b)) : Le a b := by
  have := sh_le (T := T.symm) h
  rwa [sh_symm, sh_symm] at this

/-- V is below the minimum between the cuts. -/
def Under (p : S12.PrimaryNode) (s : F14.Side) (c c' : Cut) (V : ℝ) : Prop := Le c c' ∧ V ≤ lowLim (path p) s c c' ∨ Le c' c ∧ V ≤ lowLim (path p) s c' c

theorem under_len {v : SurfaceInput} (F : TreeFine v) (S : Sides v) {b p} (hp : nodeAt v b = some p) {s} {c c' : Cut} {V} (h : Under p s c c' V) (hg : Good c') : V ≤ lenAt p (some (s,c')) := by
  refine le_trans ?_ (val_le_len S F hp s c')
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact h2.trans (low_le_val _ _ h1 hg)
  · exact h2.trans ((low_left _ _ (le_refl' _) h1).trans (low_le_val _ _ (le_refl' _) hg))

section
variable {X : Duo} (Z : Twin X)
include Z

theorem stay_half {s} {c c₂ : Cut} {V W} (hg : Good c) (hc : (c.1 : ℝ≥0∞) < lifeOf X.p) (hc' : ((sh X.T c).1 : ℝ≥0∞) < lifeOf X.p') (hd : (c₂.1 : ℝ≥0∞) < lifeOf X.p) (hd' : ((sh X.T c₂).1 : ℝ≥0∞) < lifeOf X.p')
    (h : Sep X (some (s,c)) V W) (hV : Under X.p s c c₂ V) {K K'} (hh : Same X (some (s,c₂)) K K') (hl : K < V) : K' ≤ W := by
  obtain ⟨d,x,d',x',hR,h1,h2⟩ := hh
  have k : Here X.v X.b (some (s,c)) K d x := by
    rcases hV with ⟨e1,e2⟩ | ⟨e1,e2⟩
    · exact P2191.back Z.node h1 hd e1 hg (hl.trans_le e2)
    · exact .stay Z.node h1 e1 hc (hl.trans_le e2)
  exact (h _ _ ⟨_,_,_,_,hR,k,move Z hR h2 k hd' hc'⟩).1 hl

/-- **A cut which survives** cuts the places at the other time. -/
theorem stay_sep {s} {c c₂ : Cut} {V W} (hg : Good c) (hc : (c.1 : ℝ≥0∞) < lifeOf X.p) (hc' : ((sh X.T c).1 : ℝ≥0∞) < lifeOf X.p') (hd : (c₂.1 : ℝ≥0∞) < lifeOf X.p) (hd' : ((sh X.T c₂).1 : ℝ≥0∞) < lifeOf X.p')
    (h : Sep X (some (s,c)) V W) (hV : Under X.p s c c₂ V) (hW : Under X.p' s (sh X.T c) (sh X.T c₂) W) : Sep X (some (s,c₂)) V W := by
  refine sep_half (fun K K' hh hl => stay_half Z hg hc hc' hd hd' h hV hh hl) fun K K' hh hl => ?_
  have e : ∀ t, sh X.swap.T (sh X.T t) = t := fun t => sh_symm _ _
  exact stay_half (X := X.swap) Z.swap (sh_good hg) hc' (by rw [e]; exact hc) hd' (by rw [e]; exact hd) (sep_swap h) hW hh hl

/-- What survives in y survives in x. -/
theorem under_back (hS : Source X) {s} {c c₂ : Cut} {V W} (hg : Good c) (hg₂ : Good c₂) (hc : (c.1 : ℝ≥0∞) < lifeOf X.p) (hc' : ((sh X.T c).1 : ℝ≥0∞) < lifeOf X.p') (hd : (c₂.1 : ℝ≥0∞) < lifeOf X.p)
    (hd' : ((sh X.T c₂).1 : ℝ≥0∞) < lifeOf X.p') (h : Sep X (some (s,c)) V W) (hV : V ≤ lenAt X.p (some (s,c))) (hW : Under X.p' s (sh X.T c) (sh X.T c₂) W) : Under X.p s c c₂ V := by
  have D := dense_at Z s hc hg
  rcases hW with ⟨e1,e2⟩ | ⟨e1,e2⟩
  · have e1 := sh_le_iff e1
    exact .inl ⟨e1,le_of Z D h (low_sep Z hS (le_refl' c) e1 hg hd hd') (low_nonneg Z.sides Z.node e1 hd) hV e2⟩
  · have e1 := sh_le_iff e1
    exact .inr ⟨e1,le_of Z D h (low_sep Z hS e1 (le_refl' c) hg₂ hc hc') (low_nonneg Z.sides Z.node e1 hc) hV e2⟩
end

/-! ### The rims of the roots -/

theorem blue_rim {v : SurfaceInput} {p} (hp : nodeAt v [] = some p) : ∀ K d c, Here v [] none K d c → d = [] ∧ K = onRing .right (perimOf p) c := by
  intro K d c h
  generalize hl : (none : At) = l at h
  generalize hc : ([] : S12.Address) = b at h
  cases h with
  | blue h => cases Option.some.inj (hp.symm.trans h); exact ⟨rfl,rfl⟩
  | red => cases hc
  | whole | born => exact absurd hc.symm (P1553.kid_ne _ _)
  | start | ring | stay => cases hl

theorem red_rim {v : SurfaceInput} {p} (hp : nodeAt v [0] = some p) : ∀ K d c, Here v [0] none K d c → d = [] ∧ K = onRing .left (perimOf p) c := by
  intro K d c h
  generalize hl : (none : At) = l at h
  generalize hc : ([0] : S12.Address) = b at h
  cases h with
  | red h => cases Option.some.inj (hp.symm.trans h); exact ⟨rfl,rfl⟩
  | blue => cases hc
  | whole | born => exact absurd hc.symm (kid_red _ _)
  | start | ring | stay => cases hl

theorem onRing_range {s L c} (hL : 0 ≤ L) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ onRing s L c ∧ onRing s L c ≤ L := by
  cases s <;> simp only [onRing] <;> constructor <;> nlinarith

/-- The place where a spot is read. -/
def IsAt (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (b : S12.Address) : Loc → At → Prop
  | .rim, a => a = none
  | .side s t, a => ∃ c, TickIs v q u C b t c ∧ a = some (s,c)

theorem at_unique {v : SurfaceInput} {q u C} (F : TreeFine v) {b l a a'} (h : IsAt v q u C b l a) (h' : IsAt v q u C b l a') : a = a' := by
  cases l with
  | rim => exact Eq.trans h (Eq.symm h')
  | side s t =>
    obtain ⟨c,h1,rfl⟩ := h
    obtain ⟨c',h1',rfl⟩ := h'
    rw [tick_unique F h1 h1']

section
variable {v v' : SurfaceInput} {γ γ' : S12.Address → ℝ → ST1.Sphere} {z a : ℂ} {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {g : S12.Address → ℝ → ℝ}
  {q : MosaicRequests} {u : MosaicMarks} {C : ℕ → Bool → ℝ} {q' : MosaicRequests} {u' : MosaicMarks} {C' : ℕ → Bool → ℝ}
variable (E : Setting v v' γ γ' z a m φ θ g q u C q' u' C')
include E

/-- **Every marked place of y is a marked place of x, and the two cut the places in the same way.** -/
theorem Setting.spotted {f b' l W} (h : LReads v' q' u' C' f b' l W) : ∀ b, Encodable.encode b < m → b' = φ b → ∃ V, LReads v q u C f b l V ∧ ∃ e, IsAt v q u C b l e ∧ Sep (duo v v' m φ θ g b) e V W ∧
    (0 ≤ V ∧ V ≤ lenAt (nd v b) e) ∧ 0 ≤ W ∧ W ≤ lenAt (nd v' (φ b)) (shift (θ b) e) := by
  have N := nd_eq E.fine
  have N' := nd_eq E.fine'
  -- the target
  have tgt : ∀ b, Encodable.encode b < m → Sep (duo v v' m φ θ g b) none (aimOf (nd v b)) (aimOf (nd v' (φ b))) ∧ (0 ≤ aimOf (nd v b) ∧ aimOf (nd v b) ≤ perimOf (nd v b)) ∧
      0 ≤ aimOf (nd v' (φ b)) ∧ aimOf (nd v' (φ b)) ≤ perimOf (nd v' (φ b)) := fun b hb => by
    obtain ⟨h1,h2,h3,h4⟩ := aim_pos (E.twin hb)
    exact ⟨same_sep (E.twin hb) (E.twin hb).aim,⟨h1.le,h3.le⟩,h2.le,h4.le⟩
  have P0 : ∀ b, 0 < perimOf (nd v b) := fun b => (aim_range E.fine (N b)).2.2
  have P0' : ∀ b, 0 < perimOf (nd v' b) := fun b => (aim_range E.fine' (N' b)).2.2
  -- the caller inside a designated ring or behind a designated bridge
  have inner : ∀ {b b₁ n' i r' s τ' f L'}, Encodable.encode b < m → kid b₁ n' = φ b → Picked v' q' u' i r' b₁ n' s τ' → Kid v' b₁ n' s τ' f L' →
      ∃ a n r τ L, b = kid a n ∧ b₁ = φ a ∧ Encodable.encode a < m ∧ Picked v q u i r a n s τ ∧ r.isChunk = r'.isChunk ∧ τ' = θ a τ ∧ Kid v a n s τ f L := by
    intro b b₁ n' i r' s τ' f L' hb e h1 h2
    obtain ⟨a,n,rfl,rfl,ha⟩ := E.kid_back hb e.symm
    obtain ⟨r,n₁,τ,L,k1,k2,k3,k4,k5,k6⟩ := E.picked ha h1 h2
    obtain rfl := (kid_both (E.cuts.inj _ _ k5 hb (k4.trans e))).2
    exact ⟨a,n₁,r,τ,L,rfl,rfl,ha,k1,k2,k3,k6⟩
  induction h with
  | root hp =>
    rintro b hb rfl
    refine ⟨0,.root (N b),none,rfl,?_,⟨le_rfl,(P0 b).le⟩,le_rfl,(P0' _).le⟩
    rintro K K' ⟨d,c,d',c',-,h1,h2⟩
    exact ⟨fun hl => absurd hl (here_range E.fine E.sides h1 _ (N b) trivial).1.not_gt,fun hl => absurd hl (here_range E.fine' E.sides' h2 _ (N' _) trivial).1.not_gt⟩
  | full hp =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    refine ⟨_,.full (N b),none,rfl,?_,⟨(P0 b).le,le_rfl⟩,(P0' _).le,le_rfl⟩
    rintro K K' ⟨d,c,d',c',-,h1,h2⟩
    exact ⟨fun _ => (here_range E.fine' E.sides' h2 _ (N' _) trivial).2.le,fun _ => (here_range E.fine E.sides h1 _ (N b) trivial).2.le⟩
  | source hp =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    obtain ⟨h1,⟨h2,h3⟩,h4,h5⟩ := source_sep (E.twin hb) (E.source hb)
    exact ⟨_,.source (N b),none,rfl,h1,⟨h2,h3.le⟩,h4,h5.le⟩
  | target hp =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    exact ⟨_,.target (N b),none,rfl,tgt b hb⟩
  | loose hp =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    exact ⟨_,.loose (N b),none,rfl,tgt b hb⟩
  | @low _ p s t₁ t₂ t₃ c₁ c₂ c₃ hp h1 h2 h3 h4 h5 =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    obtain ⟨e₁,k1,rfl⟩ := E.cuts.tick _ _ _ hb h1
    obtain ⟨e₂,k2,rfl⟩ := E.cuts.tick _ _ _ hb h2
    obtain ⟨e₃,k3,rfl⟩ := E.cuts.tick _ _ _ hb h3
    have h4' : Le e₁ e₃ := sh_le_iff h4
    have h5' : Le e₃ e₂ := sh_le_iff h5
    refine ⟨_,.low (N b) k1 k2 k3 h4' h5',_,⟨e₃,k3,rfl⟩,low_sep (E.twin hb) (E.source hb) h4' h5' (tick_good k1) (tick_live (N b) k2) (tick_live hp h2),⟨low_nonneg E.sides (N b) (le_trans' h4' h5') (tick_live (N b) k2),?_⟩,
      low_nonneg E.sides' hp (le_trans' h4 h5) (tick_live hp h2),?_⟩
    · exact (low_left _ _ h4' h5').trans ((low_le_val _ _ h4' (tick_good k3)).trans (val_le_len E.sides E.fine (N b) s e₃))
    · exact (low_left _ _ h4 h5).trans ((low_le_val _ _ h4 (tick_good h3)).trans (val_le_len E.sides' E.fine' hp s _))
  | @slice i r' _ p n' s τ' L' c' e hr hp h1 h2 h3 =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    obtain ⟨r,n,τ,L,k1,k2,rfl,k4,k5,k6⟩ := E.picked hb h1 h2
    obtain ⟨c,c1,rfl⟩ := E.cuts.slice i r r' b n s τ e c' hb hr k1 h1.1 h3
    have pr : RingPair v v' m φ θ (kid b n) (kid (φ b) n') := .inr ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,k6,h2⟩
    have F := E.frac (b := b) pr (frac_range c1).1 (frac_range c1).2
    have ran : ∀ {v : SurfaceInput} {b p n s τ L c}, TreeFine v → Sides v → nodeAt v b = some p → Kid v b n s τ true L → 0 ≤ c → c ≤ 1 →
        0 ≤ sideVal (path p) s τ - c * L ∧ sideVal (path p) s τ - c * L ≤ lenAt p (some (s,(τ,true))) := by
      intro v b p n s τ L c F S hp hk c0 c1
      obtain ⟨a1,a2,a3,a4⟩ := kid_jump hp hk
      simp only [ite_true] at a4
      have a5 := val_nonneg S (s := s) (t := (τ,false)) hp a2
      have a6 : sideVal (path p) s τ ≤ _ := val_le_len S F hp s (τ,true)
      constructor <;> nlinarith
    exact ⟨_,.slice (k2.trans hr) (N b) k1 k6 c1,_,⟨_,(jump_ticks k1).2,rfl⟩,slice_sep (E.twin hb) k6 h2 F,ran E.fine E.sides (N b) k6 F.low F.high,ran E.fine' E.sides' hp h2 F.low' F.high'⟩
  | @blue i t t' e c' p h1 hp h2 =>
    rintro b hb hφ
    have h0 : Encodable.encode ([] : S12.Address) < m := lt_of_le_of_lt (Nat.zero_le _) hb
    obtain rfl := E.cuts.inj _ _ hb h0 (hφ.symm.trans E.partners.blue.symm)
    obtain ⟨t₁,t₁',k1,k2⟩ := E.cuts.central i t t' h1
    obtain ⟨c,c1,rfl⟩ := k2 e c' h2
    have F := E.frac (b := []) (.inl ⟨rfl,rfl⟩) (frac_range c1).1 (frac_range c1).2
    have hp' : p = nd v' (φ []) := nd_of (hφ ▸ hp)
    subst hp'
    exact ⟨_,.blue k1 (N []) c1,none,rfl,ring_sep (s := .right) (P0 []) (P0' _) (blue_rim (N [])) (by show ∀ K e x, Here v' (φ []) none K e x → _; rw [E.partners.blue] at hp ⊢; exact blue_rim hp) F,
      onRing_range (s := .right) (P0 []).le F.low F.high,onRing_range (s := .right) (P0' _).le F.low' F.high'⟩
  | @red i t t' e c' p h1 hp h2 =>
    rintro b hb hφ
    have hb0 : b = [0] := by
      by_cases h0 : Encodable.encode ([0] : S12.Address) < m
      · exact E.cuts.inj _ _ hb h0 (hφ.symm.trans E.partners.red.symm)
      · have h1 : Encodable.encode ([0] : S12.Address) = 1 := by decide
        have h2 : Encodable.encode b = Encodable.encode ([] : S12.Address) := by
          show _ = 0
          omega
        obtain rfl := Encodable.encode_injective h2
        rw [E.partners.blue] at hφ; cases hφ
    subst hb0
    obtain ⟨t₁,t₁',k1,k2⟩ := E.cuts.central i t t' h1
    obtain ⟨c,c1,rfl⟩ := k2 e c' h2
    have F := E.frac (b := [0]) (.inl ⟨rfl,rfl⟩) (frac_range c1).1 (frac_range c1).2
    have hp' : p = nd v' (φ [0]) := nd_of (hφ ▸ hp)
    subst hp'
    exact ⟨_,.red k1 (N [0]) c1,none,rfl,ring_sep (s := .left) (P0 [0]) (P0' _) (red_rim (N [0])) (by show ∀ K e x, Here v' (φ [0]) none K e x → _; rw [E.partners.red] at hp ⊢; exact red_rim hp) F,
      onRing_range (s := .left) (P0 [0]).le F.low F.high,onRing_range (s := .left) (P0' _).le F.low' F.high'⟩
  | @inside i r' b₁ n' s τ' L' c' e hr h1 h2 h3 =>
    intro b hb hφ
    obtain ⟨a,n,r,τ,L,rfl,rfl,ha,k1,k2,rfl,k6⟩ := inner hb hφ h1 h2
    obtain ⟨c,c1,rfl⟩ := E.cuts.slice i r r' a n s τ e c' ha hr k1 h1.1 h3
    have pr : RingPair v v' m φ θ (kid a n) (kid (φ a) n') := .inr ⟨a,n,n',s,τ,L,L',ha,rfl,rfl,k6,h2⟩
    have F := E.frac (b := kid a n) pr (frac_range c1).1 (frac_range c1).2
    have l1 : perimOf (nd v (kid a n)) = L := by obtain ⟨-,x,e1,-,e2⟩ := id k6; rw [← nd_of e1]; exact e2
    have l2 : perimOf (nd v' (φ (kid a n))) = L' := by obtain ⟨-,x,e1,-,e2⟩ := id h2; rw [hφ] at e1; rw [← nd_of e1]; exact e2
    have p1 := P0 (kid a n)
    have p2 := P0' (φ (kid a n))
    rw [l1] at p1
    rw [l2] at p2
    refine ⟨_,.inside (k2.trans hr) k1 k6 c1,none,rfl,ring_sep p1 p2 (whole_rim (E.twin hb) rfl k6) (whole_rim (E.twin hb).swap hφ.symm h2) F,?_,?_⟩
    · show _ ∧ _ ≤ perimOf _
      rw [l1]; exact onRing_range p1.le F.low F.high
    · show _ ∧ _ ≤ perimOf _
      rw [l2]; exact onRing_range p2.le F.low' F.high'
  | @fall s f _ p y hp h1 h2 ih =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    obtain ⟨V,k1,_,rfl,k2,k3,k4⟩ := ih b hb rfl
    have Z := E.twin hb
    obtain ⟨n,-⟩ := aim_iff Z k2 k4.1 k4.2 h2
    obtain ⟨a1,a2,a3,a4⟩ := aim_pos Z
    have r1 := fall_range (s := s) a1.le a3 k3.1 k3.2 n (.inl a1)
    have r2 := fall_range (s := s) a2.le a4 k4.1 k4.2 h2 (.inl a2)
    refine ⟨_,.fall (N b) k1 n,_,⟨origin,⟨⟨_,N b,by simpa [origin] using (perim_two E.sides E.fine (N b)).2.2⟩,rfl⟩,rfl⟩,fall_sep Z s k2 k3.1 k3.2 k4.1 k4.2 h2,⟨r1.1.le,?_⟩,r2.1.le,?_⟩
    · simp only [lenAt, ite_true]; exact r1.2
    · rw [show shift (θ b) (some (s,origin)) = some (s,origin) from congrArg (fun t => some (s,t)) (sh_origin _)]
      simp only [lenAt, ite_true]; exact r2.2
  | @aim s _ p hp =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    have l0 := (perim_two E.sides E.fine (N b)).2.2
    have l0' := (perim_two E.sides' E.fine' hp).2.2
    have e0 : shift (θ b) (some (s,origin)) = some (s,origin) := congrArg (fun t => some (s,t)) (sh_origin _)
    refine ⟨_,.aim (N b),_,⟨origin,⟨⟨_,N b,by simpa [origin] using l0⟩,rfl⟩,rfl⟩,?_,⟨(P0 b).le,by simp [lenAt]⟩,(P0' _).le,by rw [e0]; simp [lenAt]⟩
    rintro K K' ⟨d,c,d',c',-,h1,h2⟩
    have a1 := (here_range E.fine E.sides h1 _ (N b) ⟨by simpa [origin] using l0,good_true 0⟩).2
    have h2 : Here v' (φ b) (some (s,origin)) K' d' c' := e0 ▸ h2
    have a2 := (here_range E.fine' E.sides' h2 _ hp ⟨by simpa [origin] using l0',good_true 0⟩).2
    simp only [lenAt, ite_true] at a1 a2
    exact ⟨fun _ => a2.le,fun _ => a1.le⟩
  | @stay _ p s t t' c c' f y hp h1 h2 h3 h4 ih =>
    rintro b hb rfl
    obtain rfl := nd_of hp
    obtain ⟨V,k1,_,⟨c₀,k0,rfl⟩,k2,k3,k4⟩ := ih b hb rfl
    obtain ⟨e,j1,rfl⟩ := E.cuts.tick _ _ _ hb h1
    obtain ⟨e',j2,rfl⟩ := E.cuts.tick _ _ _ hb h2
    obtain rfl := tick_unique E.fine k0 j1
    have Z := E.twin hb
    have l1 := tick_live (N b) j1
    have l2 := tick_live (N b) j2
    have l1' := tick_live hp h1
    have l2' := tick_live hp h2
    have U := under_back Z (E.source hb) (tick_good j1) (tick_good j2) l1 l1' l2 l2' k2 k3.2 h4
    exact ⟨V,.stay (N b) j1 j2 k1 U,_,⟨e',j2,rfl⟩,stay_sep Z (tick_good j1) l1 l1' l2 l2' k2 U h4,⟨k3.1,under_len E.fine E.sides (N b) U (tick_good j2)⟩,k4.1,under_len E.fine' E.sides' hp h4 (tick_good h2)⟩
  | @born i r' b₁ p n' s τ' L' f y hp h1 h2 h3 h4 h5 ih =>
    intro b hb hφ
    obtain ⟨a,n,r,τ,L,rfl,rfl,ha,k1,k2,rfl,k6⟩ := inner hb hφ h1 h2
    obtain rfl := nd_of hp
    obtain ⟨V,j1,_,⟨c₀,j0,rfl⟩,j2,j3,j4⟩ := ih a ha rfl
    obtain rfl := tick_unique E.fine j0 (jump_ticks k1).1
    have Z := E.twin ha
    obtain ⟨a1,a2,a3,a4⟩ := kid_jump (N a) k6
    obtain ⟨b1,b2,b3,b4⟩ := kid_jump hp h2
    simp only [Bool.false_eq_true, ite_false] at a4 b4
    have h0 : sideVal (path (nd v a)) s τ ≤ V := le_of Z (dense_at Z s (t := (τ,false)) a2 fun _ => a1) (jump_sep Z k6 h2) j2 j3.1
      ((by linarith : _ ≤ valAt (path (nd v a)) s (τ,false)).trans (val_le_len E.sides E.fine (N a) s _)) h4
    have h6 : V ≤ valAt (path (nd v a)) s (τ,false) := by
      have := j3.2
      rwa [lenAt, ite_eq_right (cut_ne _)] at this
    have l1 : perimOf (nd v (kid a n)) = L := by obtain ⟨-,x,e1,-,e2⟩ := id k6; rw [← nd_of e1]; exact e2
    have l2 : perimOf (nd v' (φ (kid a n))) = L' := by obtain ⟨-,x,e1,-,e2⟩ := id h2; rw [hφ] at e1; rw [← nd_of e1]; exact e2
    have Y := E.twin hb
    have key : Sep (duo v v' m φ θ g (kid a n)) none (onKid s (valAt (path (nd v a)) s (τ,false)) (sideVal (path (nd v a)) s τ) V)
        (onKid s (valAt (path (nd v' (φ a))) s (θ a τ,false)) (sideVal (path (nd v' (φ a))) s (θ a τ)) y) := by
      unfold duo at Y ⊢
      rw [← hφ] at Y ⊢
      exact born_sep Z k6 h2 Y j2 h0 h6
    refine ⟨_,.born (N a) k1 k6 j1 h0 h6,none,rfl,key,?_,?_⟩
    · show _ ∧ _ ≤ perimOf _
      rw [l1]
      cases s <;> simp only [onKid] <;> constructor <;> linarith
    · show _ ∧ _ ≤ perimOf _
      rw [l2]
      cases s <;> simp only [onKid] <;> constructor <;> linarith
end

/-- **Marked places are cuts among the places.** -/
theorem Gap8_of : P2114.Gap8 := by
  intro v v' γ γ' z a m φ θ g q u C q' u' C' F F' S S' P W K b l f f' w w' hb h h'
  have E : Setting v v' γ γ' z a m φ θ g q u C q' u' C' := ⟨F,F',S,S',P,W,K⟩
  obtain ⟨V,h1,e,h2,h3,h4,-⟩ := E.spotted h b hb rfl
  obtain ⟨V',h1',e',h2',h3',h4',-⟩ := E.spotted h' b hb rfl
  obtain rfl := at_unique F h2 h2'
  have Z := E.twin hb
  have D : Dense v b (nd v b) e := by
    cases l with
    | rim => rw [show e = none from h2]; exact Z.dense
    | side s t =>
      obtain ⟨c,k,rfl⟩ := h2
      exact dense_at Z s (tick_live (nd_eq F b) k) (tick_good k)
  exact ⟨V,V',h1,h1',fun hl => lt_of Z D h3 h3' h4.1 hl h4'.2,fun hl => lt_of Z D h3' h3 h4'.1 hl h4.2⟩

end CriticalFK.P2191
#print axioms CriticalFK.P2191.Gap8_of
