import CriticalFK.P2187Env

/-! P2187: limits of the cuts of the clocks. A jump request finds a child (`Env.jump`), a tick has a limit cut (`Env.tick`), and the order of the steps goes to the limit (`Env.order`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P965 (IsCut lowAt rimLen sourceAt targetAt sideLen)
open P1153 (path tot)
open P2036 (nd)
open P1995 (TreeName jumpOf Picks)
open P2067 (JumpIs Alive)

variable {Ω : Type} [MeasurableSpace Ω]

theorem jump_kind {r : MosaicRequest} (h : r.isJump = true) : ∃ f ε, jumpOf r = some (f, ε) ∧ P1311.asks r = some (r.address, ε, f) := by
  cases r <;> first | exact ⟨_, _, rfl, rfl⟩ | cases h

/-- What the jump request i finds: the child n of b, at the steps I and the time τ. -/
structure Finds (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest) (b : S12.Address) (f : Bool) (ε : ℚ) (I : ℕ → ℕ) (τ : ℝ≥0) (n : ℕ) : Prop where
  kind : jumpOf r = some (f, ε)
  lands : Lands x ω b n I τ
  is : ∃ l, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n l τ
  step : ∀ᶠ j in atTop, ∃ e, mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (u.2[i]?.getD 0) = some (I j, e)
  steps : ∀ᶠ j in atTop, stepAt (stages x h (ω,u) j) r.address (.beforeJump i) = I j ∧ stepAt (stages x h (ω,u) j) r.address (.afterJump i) = I j + 1

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address}
include E

theorem name (hf : P873.Follows x.primary ω A b) : TreeName (surfaceInput x ω) A b := by
  obtain ⟨a, h1, h2⟩ := names_often E.fit A (E.here hf).frequently
  exact E.same h1 hf ▸ h2

theorem jump {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (hf : P873.Follows x.primary ω r.address b) :
    ∃ f ε I τ n, Finds x h ω u i r b f ε I τ n := by
  obtain ⟨f, ε, k1, k2⟩ := jump_kind hj
  have hε : 0 < ε := P1311.Positive.asks E.legal.positive (List.mem_of_getElem? hr) k2
  obtain ⟨I, τ, n, a1, a2, a3⟩ := jump_often E.fit hf hε (f := f) (r := u.2[i]?.getD 0) ((E.legal.at hr).mono fun j hj => P1311.jump_piece k2 hj).frequently
  obtain ⟨l, hl⟩ := a1.born
  refine ⟨f, ε, I, τ, n, k1, a1, ⟨l, r, f, ε, hr, rfl, k1, hε, a3, hl⟩, a2, ?_⟩
  filter_upwards [a2] with j ⟨e, he⟩
  exact designated_eq (S := stages x h (ω,u) j) hr k1 he

/-- A cut of the clock of A fits to its limit cut. -/
theorem fits (hf : P873.Follows x.primary ω A b) {T : MosaicTime} (hT : IsCut h A T) :
    ∃ f, P1674.Fit x.primary ω b (nd (surfaceInput x ω) b) f (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) ∧ ∀ᶠ j in atTop, stepAt (stages x h (ω,u) j) A T = f j := by
  obtain ⟨f, h1, -, h2⟩ := P1674.fit_all E.set3 (E.tree b) hf E.adm hT
  exact ⟨f, h1, h2.mono fun j hj => hj.1⟩

/-- The limit cut of a designated jump is at the birth. -/
theorem jump_cut (hf : P873.Follows x.primary ω A b) {i : ℕ} {r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = A) (hj : r.isJump = true) {f ε I τ n} (F : Finds x h ω u i r b f ε I τ n) (e : Bool) :
    cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u (if e then .afterJump i else .beforeJump i)) = (τ, e) := by
  have hT : IsCut h A (if e then .afterJump i else .beforeJump i) := by cases e; exacts [.before hr ha hj, .after hr ha hj]
  obtain ⟨g, h1, h2⟩ := E.fits hf hT
  have h3 : (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u (if e then .afterJump i else .beforeJump i))).2 = e := by
    cases e <;> cases r <;> first | (simp only [specOf, jumpSpec, hr, ite_true, Bool.false_eq_true, ite_false]; rfl) | cases hj
  refine Prod.ext ?_ h3
  subst ha
  have t1 := h1.cut.fin.tendsto E.base (E.tree b)
  have t2 := (P1374.at_tendsto E.base (E.tree b) F.lands.at_).add ((tendsto_const_nhds (x := ((if e then 1 else 0 : ℕ) : ℝ))).div_atTop (P1153.T_atTop E.scale))
  rw [add_zero] at t2
  refine NNReal.coe_injective (tendsto_nhds_unique t1 (t2.congr' ?_))
  filter_upwards [h2, F.steps] with j q1 q2
  rw [← q1, ← add_div]
  cases e
  · simp only [Bool.false_eq_true, ite_false, q2.1, Nat.cast_zero, add_zero]
  · simp only [ite_true, q2.2, Nat.cast_add]

/-- **The name of a limit cut.** -/
theorem time_of (hf : P873.Follows x.primary ω A b) {T : MosaicTime} (hT : IsCut h A T) {C : ℝ} (hC : ∀ lo hi k, T = .mark lo hi k → C = mosaicTime u T) :
    TimeOf (surfaceInput x ω) (mosaicRequests h) u C A b T (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) := by
  have hv := P1674.cut_valid (m := u) (p := x.primary) (ω := ω) E.legal hT
  have jumpy : ∀ i, (T = .beforeJump i ∨ T = .afterJump i) → ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = A ∧ r.isJump = true := fun i hi => by
    obtain ⟨j, hj⟩ := hv.exists
    exact designated_request (hj.2.2 i hi)
  cases T with
  | start => rfl
  | stop => obtain ⟨j, hj⟩ := hv.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨b1, -, b3, -⟩ := hj.1
    refine ⟨?_, rfl⟩
    rw [hC _ _ _ rfl]
    exact Real.coe_toNNReal _ (b1.trans b3.le)
  | beforeJump i =>
    obtain ⟨r, h1, rfl, h3⟩ := jumpy i (.inl rfl)
    obtain ⟨f, ε, I, τ, n, F⟩ := E.jump h1 h3 hf
    have := E.jump_cut hf h1 rfl h3 F false
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this]
    exact ⟨rfl, n, F.is⟩
  | afterJump i =>
    obtain ⟨r, h1, rfl, h3⟩ := jumpy i (.inr rfl)
    obtain ⟨f, ε, I, τ, n, F⟩ := E.jump h1 h3 hf
    have := E.jump_cut hf h1 rfl h3 F true
    simp only [ite_true] at this
    rw [this]
    exact ⟨rfl, n, F.is⟩

/-- **The limit cut of a tick.** -/
theorem tick (hf : P873.Follows x.primary ω A b) {t : Tick} {j₀ : ℕ} (ht : (stages x h (ω,u) j₀).IsTick A t) :
    ∃ T, IsCut h A T ∧ TickIs (surfaceInput x ω) (mosaicRequests h) u (cutsOf (mosaicRequests h) u) b t (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) ∧
      ∀ᶠ j in atTop, (stages x h (ω,u) j).tick t = stepAt (stages x h (ω,u) j) A T := by
  have alive : ∀ {T}, IsCut h A T → Alive (surfaceInput x ω) b (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)).1 := fun hT => by
    obtain ⟨g, h1, -⟩ := E.fits hf hT
    exact ⟨_, E.node b, h1.cut.lt⟩
  have cuts : ∀ {i r} (_ : (mosaicRequests h)[i]? = some r) (e : Bool), cutsOf (mosaicRequests h) u i e = mosaicTime u (endOf r e) := fun hr e => by simp [cutsOf, hr]
  have edge : ∀ {i r} (_ : (mosaicRequests h)[i]? = some r) (_ : r.address = A) (_ : P866.moves r = true) (e : Bool), IsCut h A (edgeOf i r e) ∧
      (∀ lo hi k, edgeOf i r e = .mark lo hi k → cutsOf (mosaicRequests h) u i e = mosaicTime u (edgeOf i r e)) ∧
      ∀ᶠ j in atTop, (if e then (stages x h (ω,u) j).last i else (stages x h (ω,u) j).first i) = stepAt (stages x h (ω,u) j) A (edgeOf i r e) := by
    intro i r hr ha hm e
    have hmem := List.mem_of_getElem? hr
    have jmp : r.isJump = true → (edgeOf i r e = if e then .afterJump i else .beforeJump i) → IsCut h A (edgeOf i r e) ∧
        (∀ lo hi k, edgeOf i r e = .mark lo hi k → cutsOf (mosaicRequests h) u i e = mosaicTime u (edgeOf i r e)) ∧
        ∀ᶠ j in atTop, (if e then (stages x h (ω,u) j).last i else (stages x h (ω,u) j).first i) = stepAt (stages x h (ω,u) j) A (edgeOf i r e) := fun hj he => by
      rw [he]
      subst ha
      obtain ⟨f, ε, I, τ, n, F⟩ := E.jump hr hj hf
      refine ⟨by cases e; exacts [.before hr rfl hj, .after hr rfl hj], fun lo hi k hk => (by cases e <;> cases hk), ?_⟩
      filter_upwards [F.step, F.steps] with j ⟨e', q1⟩ q2
      obtain ⟨q3, q4, -⟩ := jump_steps (S := stages x h (ω,u) j) hr F.kind q1
      cases e
      · exact q3.trans q2.1.symm
      · exact q4.trans q2.2.symm
    cases r with
    | fresh => cases hm
    | central => cases hm
    | sweep A' t t' =>
      cases ha
      refine ⟨by cases e; exacts [.sweep_first hmem, .sweep_last hmem], fun lo hi k _ => by rw [cuts hr]; cases e <;> rfl, .of_forall fun j => ?_⟩
      have := sweep_steps (S := stages x h (ω,u) j) hr
      cases e; exacts [this.1, this.2]
    | terminal A' t =>
      cases ha
      refine ⟨.stop hmem, fun lo hi k _ => by rw [cuts hr]; rfl, .of_forall fun j => ?_⟩
      have := terminal_steps (S := stages x h (ω,u) j) hr
      cases e; exacts [this.1, this.2]
    | bridge => exact jmp rfl rfl
    | face => exact jmp rfl rfl
    | chunk => exact jmp rfl rfl
  cases t with
  | start => exact ⟨.start, .start, ⟨alive .start, rfl⟩, .of_forall fun j => rfl⟩
  | first i =>
    obtain ⟨r, hr, ha, hm⟩ := ht
    obtain ⟨c1, c2, c3⟩ := edge hr ha hm false
    subst ha
    exact ⟨_, c1, ⟨alive c1, r, hr, E.name hf, E.time_of hf c1 c2⟩, c3⟩
  | last i =>
    obtain ⟨r, hr, ha, hm⟩ := ht
    obtain ⟨c1, c2, c3⟩ := edge hr ha hm true
    subst ha
    exact ⟨_, c1, ⟨alive c1, r, hr, E.name hf, E.time_of hf c1 c2⟩, c3⟩

/-- **The order of two cuts goes to the limit.** -/
theorem order (hf : P873.Follows x.primary ω A b) {T T' : MosaicTime} (hT : IsCut h A T) (hT' : IsCut h A T') (hle : ∃ᶠ j in atTop, stepAt (stages x h (ω,u) j) A T ≤ stepAt (stages x h (ω,u) j) A T') :
    Le (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T')) := by
  obtain ⟨g, h1, h2⟩ := E.fits hf hT
  obtain ⟨g', h1', h2'⟩ := E.fits hf hT'
  have hle' : ∃ᶠ j in atTop, g j ≤ g' j := (hle.and_eventually (h2.and h2')).mono fun j ⟨q1, q2, q3⟩ => by rwa [q2, q3] at q1
  rcases lt_trichotomy (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)).1 (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T')).1 with h3 | h3 | h3
  · exact .inl h3
  · refine .inr ⟨h3, fun h4 => ?_⟩
    by_contra h5
    have h6 : P1153.G (path (nd (surfaceInput x ω) b)) (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T')).1 ≠ 0 := fun h => h5 (h1'.flat h)
    obtain ⟨I, hI, e'⟩ := h1'.jump h6
    have e := h1.at_jump E.base (E.tree b) (I := I) (h3 ▸ h6) (h3 ▸ hI)
    obtain ⟨j, q1, q2, q3⟩ := (hle'.and_eventually (e.and e')).exists
    rw [q2, q3, ite_eq_left h4, ite_eq_right h5] at q1
    omega
  · have := P1374.lt_ev E.base tendsto_id (h1'.cut.fin.tendsto E.base (E.tree b)) (h1.cut.fin.tendsto E.base (E.tree b)) (NNReal.coe_lt_coe.2 h3)
    obtain ⟨j, q1, q2⟩ := (hle'.and_eventually this).exists
    exact absurd q1 (not_le.2 q2)

/-- The least length of a side between two cuts. -/
theorem low_lim (hf : P873.Follows x.primary ω A b) (s) {T T' : MosaicTime} (hT : IsCut h A T) (hT' : IsCut h A T') :
    Tendsto (fun j => (P965.low (x.primary.finite j ω) A (stepAt (stages x h (ω,u) j) A T) (stepAt (stages x h (ω,u) j) A T') s : ℝ) / x.primary.scale j) atTop
      (𝓝 (lowLim (path (nd (surfaceInput x ω) b)) s (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T)) (cutOf (path (nd (surfaceInput x ω) b)) (specOf (mosaicRequests h) u T')))) :=
  ((E.lows A b _ (E.tree b) hf).2 s T T' hT hT').congr fun j => by simp only [lowAt, Int.cast_natCast]; rfl

end Env
end CriticalFK.P2187
