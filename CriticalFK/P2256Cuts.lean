import CriticalFK.P2256Path
import CriticalFK.P2254Chain
import CriticalFK.P966Fine

/-! P2256, part 2, one chart (`Gem`: `P2254.Gen` and the typical limit paths of `P1644.Set3`): the three facts of `P2256Path` for the cuts of a caller. A least length is not the length at the last cut, if this is a mark or stands before a jump (`last_ne`);
not the length at the first cut, if this is the start, a mark or stands after a jump (`first_ne`); not the length after a later jump which changes this side (`land_ne`). Moreover the length after a jump is no combination of numbers which were fixed before the caller began and of a least length of the other side (`land_free`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P872 P1647 P1680 P2254
open P1644 (Set3 set3_ae Cut Win mn low_mn len num Fine)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ}

/-- What is used of one sample and one choice of marks. -/
structure Gem (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  gen : Gen p ω h m
  set3 : Set3 p ω m

theorem gem_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Gem p z.1 h z.2 := by
  filter_upwards [gen_ae hT hF hp hm h, set3_ae hT hF hp hm] with z h1 h2 ha
  exact ⟨h1 ha, h2⟩

/-- The start of a caller, a mark, the place before or after a jump. -/
def Early : MosaicTime → Prop
  | .start | .mark _ _ _ | .afterJump _ => True
  | _ => False

def Late : MosaicTime → Prop
  | .mark _ _ _ | .beforeJump _ => True
  | _ => False

/-- A cut with its limit time. -/
structure Spot (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n a : S12.Address) (v : S12.PrimaryNode) (t : MosaicTime) (f : ℕ → ℕ) (x : ℝ≥0) : Prop where
  cut : Cut p ω a v f x
  eq : ∀ᶠ j in atTop, stp p ω h m n t j = f j ∧ f j ≤ (mosaicTrace (p.finite j ω) n).length
  late : Late t → G (path v) x ≠ 0 → At p ω a v f x
  early : Early t → G (path v) x ≠ 0 → ∃ I, At p ω a v I x ∧ ∀ᶠ j in atTop, f j = I j + 1
  jump : ∀ i, t = .beforeJump i → G (path v) x ≠ 0

variable (E : Gem p ω h m)
include E

theorem valid_cut {t : MosaicTime} (ht : IsCut h n t) : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
  have hV := E.gen.env.adm.mono fun j hj => hj.2.1
  have hp : ∀ {i r}, (mosaicRequests h)[i]? = some r → ∀ᶠ j in atTop,
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).Valid (p.scale j) (mosaicRequests h) m :=
    fun hr => hV.mono fun j hj => hj _ (P1311.piece_mem hr)
  cases ht with
  | start => exact .of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.2.1
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | before hr ha hj =>
    refine (hp hr).mono fun j hv => ⟨trivial, by simp, fun i' hi' => ?_⟩
    simp at hi'; subst hi'
    obtain ⟨k, hk, -⟩ := P1644.jump_ok hr ha hj hv
    rw [hk]; rfl
  | after hr ha hj =>
    refine (hp hr).mono fun j hv => ⟨trivial, by simp, fun i' hi' => ?_⟩
    simp at hi'; subst hi'
    obtain ⟨k, hk, -⟩ := P1644.jump_ok hr ha hj hv
    rw [hk]; rfl

theorem spot {a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) : ∃ f x, Spot p ω h m n a v t f x := by
  have g := E.set3.ready.base
  have hV := E.gen.env.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := P1644.cut_all E.set3 hv hf hn hV ht
  have hvt := valid_cut E ht
  have hq : P1374.Positive (mosaicRequests h) := by
    intro r hr b ε hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨-, -, -, hj⟩ := hj _ (P1311.piece_mem hi)
    rw [P562.readMosaicPiece_request] at hj
    rcases hk with rfl | rfl | ⟨t, u, rfl⟩
    · exact hj.1
    · exact hj.1
    · exact hj.1
  have ts := C.fin.tendsto g hv
  have des : ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → ∃ I, G (path v) x ≠ 0 ∧ At p ω a v I x ∧ (t = .beforeJump i → ∀ᶠ j in atTop, f j = I j) ∧ (t = .afterJump i → ∀ᶠ j in atTop, f j = I j + 1) := fun i hi => by
    obtain ⟨I, τ, -, r1, r2, r3⟩ := P1374.designated_limit g hv hf hq (i := i) (hvt.mono fun j hj => hj.2.2 i hi)
    have k1 : t = .beforeJump i → ∀ᶠ j in atTop, f j = I j := by
      rintro rfl; filter_upwards [e, r3] with j q1 q2; rw [← q1.1]; simp [requestStep, q2]
    have k2 : t = .afterJump i → ∀ᶠ j in atTop, f j = I j + 1 := by
      rintro rfl; filter_upwards [e, r3] with j q1 q2; rw [← q1.1]; simp [requestStep, q2]
    obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ᶠ j in atTop, f j = I j + c := by
      rcases hi with hi | hi
      exacts [⟨0, k1 hi⟩, ⟨1, k2 hi⟩]
    have r4 := (at_tendsto g hv r2).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at r4
    have r5 := tendsto_nhds_unique ts (r4.congr' (hc.mono fun j hj => by simp only [hj, Nat.cast_add, add_div]))
    obtain rfl := NNReal.coe_injective r5
    exact ⟨I, r1, r2, k1, k2⟩
  have flat : ∀ lo hi k, t = .mark lo hi k → G (path v) x = 0 := by
    rintro lo hi k rfl
    obtain ⟨j, hj⟩ := hvt.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    have h6 := P1644.floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
    have : x = (mosaicTime m (.mark lo hi k)).toNNReal := NNReal.coe_injective (tendsto_nhds_unique ts (h6.congr' (e.mono fun j hj => by
      change _ = (f j : ℝ) / T p j
      rw [← hj.1, Real.coe_toNNReal _ (b1.trans b3.le)]; rfl)))
    rw [this]
    exact (E.set3.ready.quiet lo hi k b2 a v hv).1
  refine ⟨f, x, C, e, fun hl h0 => ?_, fun hl h0 => ?_, fun i hi => (des i (.inl hi)).choose_spec.1⟩
  · cases t with
    | mark lo hi k => exact absurd (flat _ _ _ rfl) h0
    | beforeJump i =>
      obtain ⟨I, -, r2, r3, -⟩ := des i (.inl rfl)
      exact P966.At.congr r2 ((r3 rfl).mono fun j hj => hj.symm)
    | _ => exact hl.elim
  · cases t with
    | start =>
      have : (x : ℝ) = 0 := tendsto_nhds_unique ts (tendsto_const_nhds.congr' (e.mono fun j hj => by
        change (0:ℝ) = (f j : ℝ) / T p j
        rw [← hj.1]; simp [requestStep]))
      rw [NNReal.coe_eq_zero.1 this] at h0
      exact absurd (G_zero _) h0
    | mark lo hi k => exact absurd (flat _ _ _ rfl) h0
    | afterJump i =>
      obtain ⟨I, -, r2, -, r3⟩ := des i (.inr rfl)
      exact ⟨I, r2, r3 rfl⟩
    | _ => exact hl.elim

omit [MeasurableSpace Ω] E in
theorem lw_mn {a v} [MeasurableSpace Ω] {p : PrimaryData Ω} (hf : P873.Follows p ω n a) (hn : Here p ω n) {t t' f f' x x'} (A : Spot p ω h m n a v t f x) (B : Spot p ω h m n a v t' f' x') (s : F14.Side) :
    ∀ᶠ j in atTop, lw p ω h m n s t t' j = mn p ω a f f' (num s) j := by
  filter_upwards [hn, hf, A.eq, B.eq] with j ⟨c, r0⟩ r r1 r2
  have e1 := r1.1
  have e2 := r2.1
  simp only [stp] at e1 e2
  simp only [lw, lowAt, e1, e2]
  rw [low_mn r0 r r2.2 s]

omit [MeasurableSpace Ω] E in
theorem lw_ln {a v} [MeasurableSpace Ω] {p : PrimaryData Ω} (hf : P873.Follows p ω n a) (hn : Here p ω n) {t f x} (A : Spot p ω h m n a v t f x) (s : F14.Side) :
    ∀ᶠ j in atTop, lw p ω h m n s t t j = len p ω a j (f j) (num s) := by
  filter_upwards [hn, hf, A.eq] with j ⟨c, r0⟩ r r1
  rw [lw_len, r1.1, P1644.sideLen_eq r0 r r1.2 s]

omit [MeasurableSpace Ω] E in
theorem spot_lt {a v} [MeasurableSpace Ω] {p : PrimaryData Ω} {t t' f f' x x'} (A : Spot p ω h m n a v t f x) (B : Spot p ω h m n a v t' f' x') (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) : ∀ᶠ j in atTop, f j < f' j := by
  filter_upwards [hlt, A.eq, B.eq] with j r1 r2 r3
  rwa [r2.1, r3.1] at r1

theorem last_ne (hn : Here p ω n) {t t' : MosaicTime} (ht : IsCut h n t) (ht' : IsCut h n t') (hl : Late t') (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) (s : F14.Side) :
    ∀ᶠ j in atTop, lw p ω h m n s t t' j ≠ lw p ω h m n s t' t' j := by
  have g := E.set3.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, A⟩ := spot E hv hf hn ht
  obtain ⟨f', x', B⟩ := spot E hv hf hn ht'
  filter_upwards [lw_mn hf hn A B s, lw_ln hf hn B s, not_frequently.1 (end_ne g hv (E.set3.fine a v hv) A.cut B.cut (spot_lt A B hlt) (B.late hl) (num s))] with j q1 q2 q3
  rw [q1, q2]; exact_mod_cast q3

theorem first_ne (hn : Here p ω n) {t t' : MosaicTime} (ht : IsCut h n t) (ht' : IsCut h n t') (hl : Early t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) (s : F14.Side) :
    ∀ᶠ j in atTop, lw p ω h m n s t t' j ≠ lw p ω h m n s t t j := by
  have g := E.set3.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, A⟩ := spot E hv hf hn ht
  obtain ⟨f', x', B⟩ := spot E hv hf hn ht'
  filter_upwards [lw_mn hf hn A B s, lw_ln hf hn A s, not_frequently.1 (begin_ne g hv (E.set3.fine a v hv) A.cut B.cut (spot_lt A B hlt) (A.early hl) (num s))] with j q1 q2 q3
  rw [q1, q2]; exact_mod_cast q3

/-- The two cuts at a jump which changes the length of the side `s`. -/
structure Turn (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (i : ℕ) : Prop where
  before : IsCut h n (.beforeJump i)
  after : IsCut h n (.afterJump i)
  next : ∀ᶠ j in atTop, stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1
  moves : ∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j

theorem land_ne (hn : Here p ω n) {t u : MosaicTime} (W : Wn p ω h m n t u) {s : F14.Side} {i : ℕ} (J : Turn p ω h m n s i) (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) :
    ∀ᶠ j in atTop, lw p ω h m n s t u j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j := by
  have g := E.set3.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, A⟩ := spot E hv hf hn W.fst
  obtain ⟨f', x', B⟩ := spot E hv hf hn W.lst
  obtain ⟨I, y, D⟩ := spot E hv hf hn J.before
  obtain ⟨I', y', D'⟩ := spot E hv hf hn J.after
  have h0 := D.jump i rfl
  have eI : ∀ᶠ j in atTop, I' j = I j + 1 := by
    filter_upwards [J.next, D.eq, D'.eq] with j q1 q2 q3; rw [q2.1, q3.1] at q1; exact q1
  have hW : Win p ω a v f f' x x' := ⟨A.cut, B.cut, by
    filter_upwards [W.le, A.eq, B.eq] with j r1 r2 r3
    rwa [r2.1, r3.1] at r1⟩
  have hle' : ∀ᶠ j in atTop, f' j ≤ I j := by
    filter_upwards [hle, B.eq, D.eq] with j r1 r2 r3
    rwa [r2.1, r3.1] at r1
  have hJ : ∀ᶠ j in atTop, len p ω a j (I j) (num s) ≠ len p ω a j (I j + 1) (num s) := by
    filter_upwards [J.moves, lw_ln hf hn D s, lw_ln hf hn D' s, eI] with j q1 q2 q3 q4 q5
    rw [q2, q3, q4, q5] at q1; exact q1 rfl
  filter_upwards [lw_mn hf hn A B s, lw_ln hf hn D' s, eI, not_frequently.1 (jump_ne g hv (E.set3.fine a v hv) hW D.cut.lt h0 (D.late trivial h0) hle' (num s) hJ.frequently)] with j q1 q2 q4 q3
  rw [q1, q2, q4]; exact_mod_cast q3

theorem before_pos {i : ℕ} (hn : Here p ω n) (hb : IsCut h n (.beforeJump i)) : ∀ᶠ j in atTop, stp p ω h m n .start j < stp p ω h m n (.beforeJump i) j := by
  have g := E.set3.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, A⟩ := spot E hv hf hn .start
  obtain ⟨I, y, D⟩ := spot E hv hf hn hb
  have h0 := D.jump i rfl
  have hx : x = 0 := by
    have : (x : ℝ) = 0 := tendsto_nhds_unique (A.cut.fin.tendsto g hv) (tendsto_const_nhds.congr' (A.eq.mono fun j hj => by
      change (0:ℝ) = (f j : ℝ) / T p j
      rw [← hj.1]; simp [requestStep]))
    exact NNReal.coe_eq_zero.1 this
  have : x < y := hx ▸ pos_iff_ne_zero.2 (by rintro rfl; exact h0 (G_zero _))
  filter_upwards [P1514.lt_end g hv A.cut.fin D.cut.fin this, A.eq, D.eq] with j r1 r2 r3
  rwa [r2.1, r3.1]

/-- **The length after a jump** is free of the numbers which were fixed before the caller began. -/
theorem land_free (H : Parent p ω h m n₁ n) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) {s : F14.Side} {i : ℕ} (J : Turn p ω h m n s i) {e : ℤ} {s' : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u)
    (hs : s' = s → ∀ᶠ j in atTop, lw p ω h m n s t u j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j) :
    ¬ Fixed fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + e * lw p ω h m n s' t u j - A j := by
  intro h0
  have hn := H.here.2
  have W1 : Wn p ω h m n (.afterJump i) (.afterJump i) := .one J.after
  have Q : Parts p ω h m n (fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + e * lw p ω h m n s' t u j - A j) [(1, s, .afterJump i, .afterJump i), (e, s', t, u)] 0 fun j => - A j := by
    refine ⟨by simp [J.after, W.fst, W.lst], .of_forall fun j => ?_, .inr ⟨n₁, H, ((Seen.const n₁ 0).sub hA).congr (.of_forall fun j => by ring)⟩⟩
    simp [lowsAt]; ring
  obtain ⟨-, v, d, hl, hc⟩ := no_rel E.gen hn Q h0
  have k1 : limLow h m (path v) s (.afterJump i) (.afterJump i) ≠ sideVal (path v) s 0 := fun he => by
    rw [← start_low (h := h) (m := m)] at he
    obtain ⟨j, q1, q2⟩ := ((E.gen.eqv n s _ _ _ _ hn W1 (.one .start) _ (hl s _ _ W1).2 (he ▸ (hl s .start .start (.one .start)).2)).and
      (land_ne E hn (.one .start) J ((before_pos E hn J.before).mono fun j h => h.le))).exists
    exact q2 q1.symm
  have k2 : ¬ (s' = s ∧ limLow h m (path v) s' t u = limLow h m (path v) s (.afterJump i) (.afterJump i)) := by
    rintro ⟨rfl, he⟩
    obtain ⟨j, q1, q2⟩ := ((E.gen.eqv n s' _ _ _ _ hn W1 W _ (hl s' _ _ W1).2 (he ▸ (hl s' t u W).2)).and (hs rfl)).exists
    exact q2 q1.symm
  have h1 := hc s _ (hl s _ _ W1).1.ne'
  rw [Finset.sum_filter, ite_eq_right k1] at h1
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two] at h1
  simp [k2] at h1

end CriticalFK.P2256
