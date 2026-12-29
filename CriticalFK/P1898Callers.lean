import CriticalFK.P1898Names
import CriticalFK.P1896

/-! P1898: names of the callers at every level of a spot. The name of a caller at level k is the name (`P1898Names`) of its item: the rational balls of
the level which lie in the caller, read at the prototype for a shell, and the kind; the family are the items of the present callers which end inside the level.
* `apart`: domain near one rim point and kind determine the caller (`P1896.address_inj`); a ball of the caller lies in few others (`LargeFinite`), so a code exists.
* `agree`: partners have the same domain in level K, so the same items at all levels k ≤ K, and the families are equal. No classes have to be refined.
* `moved`: items and families of callers which correspond are equal.
The assembly is in `P1898`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1898
open S11 P1759 I01 S15 P557 P701 P1602
open P1896 (Typ baseOf)

/-! ### Places of the spots -/

/-- The similarity prototype ring → shell in the plane. -/
def simil (c : GridCode) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ ((ringAt c).radius : ℂ) (by exact_mod_cast (P1759.radius_pos c).ne')).trans (Homeomorph.addLeft (shellShift c))

theorem simil_apply (c : GridCode) (w : ℂ) : simil c w = shellShift c + ((ringAt c).radius : ℂ) * w := rfl

def place : Spot → ℂ ≃ₜ ℂ
  | .shell c => simil c
  | _ => Homeomorph.refl ℂ

/-- The level before the similarity. -/
def base : Spot → ℕ → Window
  | .patch U, k => inner U k
  | _, k => inner protoWindow k

theorem level_eq (a : Spot) (k : ℕ) : (level a k : Set ℂ) = place a '' (base a k : Set ℂ) := by
  cases a with
  | shell c => exact level_shell c k
  | proto => exact (image_id _).symm
  | patch U => exact (image_id _).symm

theorem inner_mono (U : Window) {k K : ℕ} (h : k ≤ K) : (inner U k : Set ℂ) ⊆ inner U K := fun z hz => by
  have h1 : (k : ℝ) ≤ K := by exact_mod_cast h
  exact ⟨lt_of_lt_of_le hz.1 (by linarith),(one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hz.2⟩

theorem level_mono (a : Spot) {k K : ℕ} (h : k ≤ K) : (level a k : Set ℂ) ⊆ level a K := by
  rw [level_eq, level_eq]
  cases a <;> exact image_mono (inner_mono _ h)

theorem simil_ring (c : GridCode) : simil c '' (protoWindow : Set ℂ) ⊆ (shellWindow c : Set ℂ) := by
  rintro _ ⟨w,⟨h1,h2⟩,rfl⟩
  have hr := P1759.radius_pos c
  have e : simil c w - (ringAt c).center = ((ringAt c).radius : ℂ) * (w - 10) := by
    have e0 : shellShift c = (ringAt c).center - (ringAt c).radius * 10 := rfl
    rw [simil_apply, e0]; ring
  have e2 : ‖simil c w - (ringAt c).center‖ = (ringAt c).radius * ‖w - 10‖ := by
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

theorem level_inside {a : Spot} (h : LeavesRoom a.win) (k : ℕ) : P598.Inside (level a k) a.win := by
  cases a with
  | proto => exact inner_inside h k
  | patch U => exact inner_inside h k
  | shell c =>
    obtain ⟨h1,h2⟩ := inner_inside protoWindow_room k
    have e : closure (level (.shell c) k : Set ℂ) = simil c '' closure (inner protoWindow k : Set ℂ) := by
      rw [level_eq, (simil c).image_closure]; rfl
    refine ⟨?_,?_⟩
    · show IsCompact (closure (level (.shell c) k : Set ℂ))
      rw [e]; exact h1.image (simil c).continuous
    · show closure (level (.shell c) k : Set ℂ) ⊆ _
      rw [e]; exact (image_mono h2).trans (simil_ring c)

theorem level_bounded (a : Spot) (k : ℕ) : Bornology.IsBounded (level a k : Set ℂ) := by
  have h : ∀ U : Window, Bornology.IsBounded (inner U k : Set ℂ) := fun U => by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := (k : ℝ) + 1)).subset fun z hz => ?_
    rw [mem_ball_zero_iff]; exact hz.1
  have hb : Bornology.IsBounded (base a k : Set ℂ) := by cases a <;> exact h _
  rw [level_eq]
  exact (hb.isCompact_closure.image (place a).continuous).isBounded.subset (image_mono subset_closure)

/-! ### Items and names -/

/-- What level k shows of a caller. -/
def itemOf (a : Spot) (k : ℕ) (C : UnroutedCaller) : Item := (tr (place a) (base a k) (points C.node.domain),C.kind)
def item (a : Spot) (k : ℕ) (b : Base) (n : ℕ) : Item := itemOf a k (callerOf b n)

/-- Items of the present callers which end inside level k. -/
def fam (a : Spot) (k : ℕ) (b : Base) : Set Item := {y | ∃ m, isPresent b m ∧ Cut (base a k) (item a k b m).1 ∧ y = item a k b m}

def N (a : Spot) (k : ℕ) (b : Base) (n : ℕ) : ℕ := if isPresent b n then nameOf (fam a k b) (item a k b n) else 0

theorem N_congr {a a' : Spot} {k : ℕ} {b b' : Base} {n m : ℕ} (hn : isPresent b n) (hm : isPresent b' m) (hf : fam a k b = fam a' k b')
    (h : item a k b n = item a' k b' m) : N a k b n = N a' k b' m := by
  unfold N; rw [ite_eq_left hn, ite_eq_left hm, hf, h]

/-! ### Partners -/

theorem item_partner {a : Spot} {k K : ℕ} (hk : k ≤ K) {b b' : Base} {n m : ℕ}
    (hp : restrictCaller (callerOf b n) (level a K) [] = restrictCaller (callerOf b' m) (level a K) []) : item a k b n = item a k b' m := by
  refine Prod.ext (tr_congr (place a) (O := points (level a K)) ?_ ?_) (congrArg CellPattern.kind hp)
  · rw [← level_eq]; exact level_mono a hk
  · have e : win (points (callerOf b n).node.domain ∩ points (level a K)) = win (points (callerOf b' m).node.domain ∩ points (level a K)) :=
      congrArg CellPattern.domain hp
    have e2 := congrArg points e
    have o : ∀ N : Window, interior (points N ∩ points (level a K)) = points N ∩ points (level a K) := fun N =>
      (N.isOpen.inter (level a K).isOpen).interior_eq
    change interior _ = interior _ at e2
    rwa [o, o] at e2

theorem touches_of {a : Spot} {k K : ℕ} (hk : k ≤ K) {b : Base} {n : ℕ} (h : Cut (base a k) (item a k b n).1) : Touches b n (level a K) := by
  obtain ⟨h1,h2⟩ := cut_meets (place a) h
  rw [← level_eq] at h1 h2
  exact ⟨h1.mono (inter_subset_inter (fun x hx => Or.inl (Or.inl hx)) (level_mono a hk)),h2.mono (inter_subset_inter_right _ (level_mono a hk))⟩

theorem fam_sub {a : Spot} {k K : ℕ} (hk : k ≤ K) {b b' : Base} {H : Base → Base → ℕ → ℕ → Prop} (h : AgreeIn (level a K) H b b') : fam a k b ⊆ fam a k b' := by
  rintro _ ⟨n,hn,hc,rfl⟩
  obtain ⟨m,h1,h2,-⟩ := h.2.2 n hn (touches_of hk hc)
  have e := item_partner hk h2.1
  exact ⟨m,h1,e ▸ hc,e⟩

theorem agree_names {a : Spot} {K : ℕ} {b b' : Base} (h : AgreeIn (level a K) (fun _ _ _ _ => True) b b')
    (h' : AgreeIn (level a K) (fun _ _ _ _ => True) b' b) : AgreeIn (level a K) (fun b b' n m => ∀ k ≤ K, N a k b n = N a k b' m) b b' := by
  refine ⟨h.1,h.2.1,fun n hn ht => ?_⟩
  obtain ⟨m,h1,h2,-⟩ := h.2.2 n hn ht
  exact ⟨m,h1,h2,fun k hk => N_congr hn h1 ((fam_sub hk h).antisymm (fam_sub hk h')) (item_partner hk h2.1)⟩

/-! ### Similarities -/

theorem item_moved {c : GridCode} {k : ℕ} {C D : UnroutedCaller} (h : MovedCaller c C D) : itemOf (.shell c) k C = itemOf .proto k D := by
  refine Prod.ext ?_ h.2.1
  show tr (simil c) (inner protoWindow k) (points C.node.domain) = tr (Homeomorph.refl ℂ) (inner protoWindow k) (points D.node.domain)
  rw [show points C.node.domain = simil c '' points D.node.domain from h.1]
  exact tr_image _ _ _

theorem match_names {c : GridCode} {r : ℝ≥0} {b b' : Base} (h : CallersMatch c r (fun _ _ => True) b b') :
    CallersMatch c r (fun n m => ∀ k, N (.shell c) k b n = N .proto k b' m) b b' := by
  obtain ⟨h1,h2,h3⟩ := h
  have hf : ∀ k, fam (.shell c) k b = fam .proto k b' := fun k => by
    ext y
    constructor
    · rintro ⟨n,hn,hc,rfl⟩
      obtain ⟨m,hm,hM⟩ := h1 n hn
      have e : item (.shell c) k b n = item .proto k b' m := item_moved hM
      exact ⟨m,hm,(e ▸ hc : Cut (inner protoWindow k) (item .proto k b' m).1),e⟩
    · rintro ⟨m,hm,hc,rfl⟩
      obtain ⟨n,hn,hM⟩ := h2 m hm
      have e : item (.shell c) k b n = item .proto k b' m := item_moved hM
      exact ⟨n,hn,(e ▸ hc : Cut (inner protoWindow k) (item (.shell c) k b n).1),e.symm⟩
  exact ⟨h1,h2,fun n m hn hm hM => ⟨fun k => N_congr hn hm (hf k) (item_moved hM),(h3 n m hn hm hM).2⟩⟩

/-! ### Different callers -/

/-- A caller with boundary length in V ends in V. -/
theorem rim_meets {u : Frame} (h : Typ u) {n : ℕ} {V : Window} (hn : isPresent u.2 n) (hr : rimLength u.2 n V ≠ 0) :
    (frontier (points (callerOf u.2 n).node.domain) ∩ points V).Nonempty := by
  by_contra hc
  apply hr
  by_cases h1 : (callerOf u.2 n).kind = 1
  · exact P1868.rim_half (D := ((u.2,fun _ => (0,fun _ => 0)),pole)) h.tidy ((P1896.half_iff _ _).1 h1) V
  · have m1 : K13.Met (idle u.2) n := ⟨hn,h1⟩
    obtain ⟨s,-,hs⟩ := (h.disks n m1).circle
    unfold rimLength localBoundaryMeasure
    exact Measure.restrict_eq_zero.2 (P223.rim_off (P231.fits_slot (h.charts n m1)) hs hc)

/-- The kind and the domain near one rim point determine the caller. -/
theorem germ_unique {u : Frame} (h : Typ u) {n m : ℕ} (hn : isPresent u.2 n) (hm : isPresent u.2 m) {O : Window}
    (hD : points (callerOf u.2 n).node.domain ∩ points O = points (callerOf u.2 m).node.domain ∩ points O)
    (hk : (callerOf u.2 n).kind = (callerOf u.2 m).kind) (hy : (frontier (points (callerOf u.2 n).node.domain) ∩ points O).Nonempty) : n = m := by
  obtain ⟨y,hy,hyO⟩ := hy
  obtain ⟨i,hi,hiO⟩ := P201.exists_bl O.isOpen hyO
  have hD' : points (callerOf u.2 n).node.domain ∩ (P201.bl i : Set ℂ) = points (callerOf u.2 m).node.domain ∩ (P201.bl i : Set ℂ) := by
    have e : points O ∩ (P201.bl i : Set ℂ) = P201.bl i := inter_eq_self_of_subset_right hiO
    rw [← e, ← inter_assoc, ← inter_assoc, hD]
  obtain ⟨R,hR,hRp⟩ := h.rooted
  obtain ⟨n₁,t₁,a₁,W₁,h1,e1⟩ := P231.slot_at hn
  obtain ⟨n₂,t₂,a₂,W₂,h2,e2⟩ := P231.slot_at hm
  have e1' : callerOf u.2 n = callerFrom P598.depth u.2.1 u.2.2.2.1 n₁ t₁ a₁ := e1
  have e2' : callerOf u.2 m = callerFrom P598.depth u.2.1 u.2.2.2.1 n₂ t₂ a₂ := e2
  rw [e1'] at hD' hy
  rw [e2'] at hD'
  have hk' := hk
  rw [e1', e2'] at hk'
  obtain ⟨rfl,rfl,rfl⟩ := P1896.address_inj h.fair.good hR hRp h1 h2 hD' hy hi (P231.kind_eq hk').1
  exact h.unique hn hm (by rw [e1', e2']) hk

/-- Every caller which ends inside the level has a code. -/
theorem code_exists {b : Base} {a : Spot} {k : ℕ} (hL : LargeFinite (level a k) b) {n : ℕ} (hc : Cut (base a k) (item a k b n).1) :
    ∃ e, Sep (fam a k b) (item a k b n) e := by
  obtain ⟨-,-,-,j,hj,-⟩ := id hc
  refine exists_sep hj (((hL _ (cb_ediam (place a) j)).image (item a k b)).subset ?_)
  rintro _ ⟨⟨m,hm,hm',rfl⟩,hjm⟩
  exact ⟨m,⟨hm,touches_of le_rfl hm',Metric.ediam_mono hjm.2⟩,rfl⟩

theorem names_apart {u : Frame} (h : Typ u) {a : Spot} {k : ℕ} (hL : LargeFinite (level a k) u.2) {n m : ℕ} (hn : isPresent u.2 n) (hm : isPresent u.2 m)
    (hnm : n ≠ m) (rn : rimLength u.2 n (level a k) ≠ 0) (rm : rimLength u.2 m (level a k) ≠ 0) : N a k u.2 n ≠ N a k u.2 m := by
  intro e
  have cut : ∀ {n}, isPresent u.2 n → rimLength u.2 n (level a k) ≠ 0 → Cut (base a k) (item a k u.2 n).1 := fun {n} hn rn => by
    have := rim_meets h hn rn
    rw [show points (level a k) = place a '' (base a k : Set ℂ) from level_eq a k] at this
    exact cut_of _ (base a k).isOpen (callerOf u.2 n).node.domain.isOpen this
  have cn := cut hn rn
  unfold N at e
  rw [ite_eq_left hn, ite_eq_left hm] at e
  have e2 := nameOf_inj (code_exists hL cn) (code_exists hL (cut hm rm)) ⟨n,hn,cn,rfl⟩ e
  have e3 := tr_eq (place a) (base a k).isOpen (callerOf u.2 n).node.domain.isOpen (callerOf u.2 m).node.domain.isOpen (congrArg Prod.fst e2)
  rw [← level_eq] at e3
  exact hnm (germ_unique h hn hm (O := level a k) e3 (congrArg Prod.snd e2) (rim_meets h hn rn))

end CriticalFK.P1898
