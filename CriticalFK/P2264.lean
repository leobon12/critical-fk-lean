import CriticalFK.P2264Feed
import CriticalFK.P2265
import CriticalFK.P2181Eat

/-! P2264: **`P2181.Gap4`: the active slot at the begin of a passage or remaining cell.** It has the number 0 in both side lists. If the slice made it, then it stands at the end of a long run of the same list or of the other one, and conversely.
Route: near the active slot the slice lies along one side only (`P2264Reach.slice_goal`), and there its common slots go down to the number 0 or stay away from it; the two lists which are read are near the slot 0 the two full sides (`P2264Feed`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254 P2153 P1548
open P873 (IsCentral)
open P2181 (Hit Full Vis Tip)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The numbers along a slice increase. -/
theorem slice_sorted (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2) :
    ∀ᶠ j in atTop, (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)).Pairwise fun a b => a.2 < b.2 := by
  have hv := E.set.legal.at hi
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    filter_upwards [central_ev E hi, hv] with j ⟨pair, _, _, hp, _⟩ hv
    interval_cases k
    · rw [(central_read hi hv hp).2.2.1]; simpa using zip_sorted _ fun _ => true
    · rw [(central_read hi hv hp).2.2.2.1]; simpa using zip_sorted _ fun _ => true
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  filter_upwards [hv] with j hv
  interval_cases k
  · obtain ⟨z, e, s, runs, -, -, -, -, -, ⟨ρ, -, h1⟩, -⟩ := face_read hi hring hv
    rw [h1]; exact zip_sorted _ _
  · obtain ⟨z, e, s, runs, -, -, -, -, -, -, h1, -⟩ := face_read hi hring hv
    rw [h1]; simpa using zip_sorted _ fun _ => true

section one
variable (T : P1644.Set3 p ω m) (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hc : P1681.Cuts r) {k : ℕ} (hk : k < 2)
  (hF : Full p.scale fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) {i' : ℕ} {n : S12.Address} {t : MosaicTime} (hT : First t) {l : ℕ} (hl : l < 2)
include T Z hi hc hk hF hT hl

/-- The rule for a passage, at one sample and choice of marks. -/
theorem sweep_tip {u : MosaicTime} (hi' : (mosaicRequests h)[i']? = some (.sweep n t u)) :
    (t = .start → Tip p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l))
      fun φ => l = 1 ∧ Vis p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, 0)) φ 0) ∧
    (t ≠ .start → Tip p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l))
      fun φ => Vis p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, 1 - l)) φ 0) := by
  have hr : r.isChunk = true := by rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  have W : Eater p ω h m i' (.sweep n t u) t :=
    { get := hi', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inl rfl⟩
      cut := .sweep_first (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl
      live := (P1647.sweep_states Z.gen.env hi').mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
  exact tips (G := fun l j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) Z.gen.scale W.live
    (slice_goal Z hi hr hk (P2181.slice_one Z.gen.env hi hc hk) W hT) hF (slice_sorted Z.gen.env hi hr hk) (fun l hl => sweep_feed T Z hi' hl) hl

omit T in
/-- The rule for a remaining cell which does not read its whole rim. -/
theorem rest_tip (hi' : (mosaicRequests h)[i']? = some (.terminal n t))
    (hw : t = .start → ∀ᶠ j in atTop, ¬ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) :
    (t = .start → Tip p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l))
      fun φ => l = 1 ∧ Vis p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, 0)) φ 0) ∧
    (t ≠ .start → Tip p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l))
      fun φ => Vis p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, 1 - l)) φ 0) := by
  have hr : r.isChunk = true := by rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  have hv := Z.gen.env.set.legal.at hi'
  have hc' : ¬ IsCentral (.terminal n t) := by rintro ⟨_, _, h⟩; cases h
  have hlv : Live p ω h m n t := live_of Z.gen.env hi' hc' (hv.mono fun j hj => hj.2.2.1)
  have W : Eater p ω h m i' (.terminal n t) t :=
    { get := hi', cen := hc', fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inr (.inr ⟨t, rfl⟩)⟩
      cut := .stop (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl, live := hlv }
  have hw' : ∀ᶠ j in atTop, ¬ (stp p ω h m n t j = 0 ∧ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) := by
    by_cases h0 : t = .start
    · exact (hw h0).mono fun j a b => a b.2
    · exact hv.mono fun j a b => absurd b.1 (Nat.ne_of_gt (a.2.2.2.2 h0))
  exact tips (G := fun l j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) Z.gen.scale hlv
    (slice_goal Z hi hr hk (P2181.slice_one Z.gen.env hi hc hk) W hT) hF (slice_sorted Z.gen.env hi hr hk) (fun l hl => rest_feed Z hi' hlv hw' hl) hl
end one

/-- A stop which is read as the begin of a part. -/
theorem first_of {v : SurfaceInput} {q : MosaicRequests} {A a : S12.Address} {t : MosaicTime} {e : Stop} (H : ReadsFrom v q m A a t e) : First t ∧ (e = .start ↔ t = .start) := by
  cases t <;> cases e <;> first | exact H.elim | skip
  all_goals first
    | exact ⟨.inl rfl, by simp⟩
    | exact ⟨.inr (.inl ⟨_, _, _, rfl⟩), by simp⟩
    | exact ⟨.inr (.inr ⟨_, rfl⟩), by simp⟩

/-- **`P2181.Gap4`: the active slot.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2181.Gap4 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hG : ∀ᵐ ω ∂y.primary.law, P1860.Fit y ω ∧ ∀ᵐ u ∂mosaicMarkLaw, P2181.Calm y ω u ∧ P1644.Set3 y.primary ω u ∧ ∀ h, eventuallyAdmissible y.primary ω h u → Sure y.primary ω h u := by
    have : SFinite mosaicMarkLaw := P599.marks_sfinite
    filter_upwards [P1860.fit_ae hT hF hy, P2181.calm_ae hT hF hy, Measure.ae_ae_of_ae_prod (P1644.set3_ae hT hF (.inl hp.1) hp.2),
      Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible y.primary z.1 h z.2 → Sure y.primary z.1 h z.2)
      (ae_all_iff.2 fun h => sure_ae hT hF (.inl hp.1) hp.2 h)] with ω h0 h1 h2 h3 using ⟨h0.1, h1.and (h2.and h3)⟩
  refine ⟨_, univ, hG, .of_forall fun _ => trivial, fun ω ⟨fit, hω⟩ r _ er => ?_⟩
  filter_upwards [hω] with u ⟨T, T3, hu⟩ e J π ok p i P s j Q s1 t1 hi k hk l hl hm hw
  have E := hu _ (P2176.ok_admitted ok)
  obtain ⟨-, a2, -, -⟩ := P2181.base (j := j) T ok s1 hi hk l
  obtain ⟨r1, b1, c1⟩ := P2181.chunk_cuts (P2176.spot_reads ok s1) hi
  have rd := P2176.spot_reads (p := s) (i := j) (P := Q) ok t1
  cases Q with
  | sweep a e f =>
    obtain ⟨A, t, t', h1, h2, h3, -⟩ := rd
    obtain ⟨f1, f2⟩ := first_of h3
    have R := sweep_tip T3 E b1 c1 hk a2 f1 hl h1
    by_cases h0 : e = .start
    · subst h0; exact R.1 (f2.1 rfl)
    · have R := R.2 (mt f2.2 h0)
      cases e <;> first | exact absurd rfl h0 | exact R
  | rest a e =>
    obtain ⟨A, t, h1, h2, h3⟩ := rd
    obtain ⟨f1, f2⟩ := first_of h3
    have R := rest_tip E b1 c1 hk a2 f1 hl h1 fun h0 => by
      obtain rfl := f2.2 h0
      dsimp only at h2 hw
      rw [← er] at h2 hw
      exact P2265.fresh_whole fit h2 hw
    by_cases h0 : e = .start
    · subst h0; exact R.1 (f2.1 rfl)
    · have R := R.2 (mt f2.2 h0)
      cases e <;> first | exact absurd rfl h0 | exact R
  | _ => exact hm.elim

end CriticalFK.P2264
#print axioms CriticalFK.P2264.Gap4_of
