import CriticalFK.P1338Seen

/-! P1338: numbers which marks cut from rings, in the unit of the scale. A slice of a ring is a run on the rim of the inside, and its ends are equal or
infinitely far apart, also around the rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P1514 P1680
open P1681 (ringNum ringLen Legit Cuts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- **A mark which cuts a ring is inside the unit interval.** -/
theorem Good.mark_time (G : Good p ω h m) {e : ℤ} {b : Bool} {i : ℕ} {t : MosaicTime} (hl : Legit p ω h n (e, b, i, t)) : 0 < mosaicTime m t ∧ mosaicTime m t < 1 := by
  obtain ⟨t0, t1, t2⟩ := G.ring.times hl
  obtain ⟨⟨r, hr, hc, ht⟩, ⟨lo, hi, k, rfl⟩, -⟩ := id hl
  obtain ⟨y, hy, hy1, -⟩ := P1681.ring_limits G.ring.ready G.ring.slice G.ring.legal hr hc
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
  have hlt := t2 lo hi k rfl
  have low : ∀ᶠ j in atTop, (η : ℝ) ≤ (ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j := (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le
  constructor
  · refine lt_of_le_of_ne t0 fun h0 => G.ring.free [] [] 1 i lo hi k η (by simp) (by simp) one_ne_zero hlt (by exact_mod_cast hη) ⟨?_, low⟩
    refine tendsto_const_nhds.congr fun j => ?_
    have h0 : mosaicTime m (.mark lo hi k) = 0 := h0.symm
    dsimp only
    rw [h0]; simp [P1681.rest, P1681.evalW]
  · refine lt_of_le_of_ne t1 fun h1 => G.ring.free [] [(-1, i, .stop)] 1 i lo hi k η (by simp) (by simp [P1681.Avoids]) one_ne_zero hlt (by exact_mod_cast hη) ⟨?_, low⟩
    refine tendsto_const_nhds.congr fun j => ?_
    have h1 : mosaicTime m (.mark lo hi k) = 1 := h1
    have h2 : mosaicTime m .stop = 1 := rfl
    dsimp only
    simp only [P1681.rest, P1681.evalW, List.map_nil, List.sum_nil, Int.cast_zero, List.map_cons, List.sum_cons, h1, h2]
    push_cast; ring

/-- A difference of the order of the scale. -/
theorem sp_of_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {x y : Sq} {c : ℝ} (hc : c ≠ 0) (hx : Tendsto (fun j => ((x j - y j : ℤ) : ℝ) / P j) atTop (𝓝 c)) : Sp x y := by
  rcases lt_or_gt_of_ne hc with h0 | h0
  · refine .inr (.inr ?_)
    have h1 := top_of hP (y := fun j => y j - x j) (neg_pos.2 h0) (hx.neg.congr fun j => by push_cast; ring)
    exact tendsto_intCast_atTop_iff.1 h1
  · refine .inr (.inl ?_)
    have h1 := top_of hP (y := fun j => x j - y j) h0 hx
    exact tendsto_intCast_atTop_iff.1 h1

/-- A cut of the rim of `n`: at the part `θ` of its length `l`. -/
structure InCut (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (l : ℝ) (q : Sq) (θ : ℝ) : Prop where
  kk : KK p ω h m n q
  flat : Flat p ω h m n q
  lim : Tendsto (fun j => (q j : ℝ) / p.scale j) atTop (𝓝 (l * θ))
  ends : (θ = 0 ∧ ∀ᶠ j in atTop, q j = 0) ∨ (θ = 1 ∧ ∀ᶠ j in atTop, q j = rimLen (p.finite j ω) n) ∨ (0 < θ ∧ θ < 1)

theorem InCut.zero {l : ℝ} : InCut p ω h m n l (fun _ => 0) 0 :=
  ⟨.const n 0, .const 0, by simp, .inl ⟨rfl, .of_forall fun _ => rfl⟩⟩

theorem InCut.congr {l θ : ℝ} {q q' : Sq} (C : InCut p ω h m n l q θ) (e : ∀ᶠ j in atTop, q j = q' j) : InCut p ω h m n l q' θ := by
  refine ⟨.congr C.kk e, C.flat.congr e, C.lim.congr' (e.mono fun j hj => by simp only [hj]), ?_⟩
  rcases C.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, by filter_upwards [h2, e] with j a b; rw [← b, a]⟩
  · exact .inr (.inl ⟨h1, by filter_upwards [h2, e] with j a b; rw [← b, a]⟩)
  · exact .inr (.inr h)

theorem Good.full (G : Good p ω h m) (hn : Here p ω n) {l : ℝ} (hl : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l)) :
    InCut p ω h m n l (fun j => rimLen (p.finite j ω) n) 1 :=
  ⟨seen_rim G.env.set hn, .rim G hn, by simpa using hl, .inr (.inl ⟨rfl, .of_forall fun _ => rfl⟩)⟩

/-- A number of a ring, at a caller which sees the ring. -/
theorem Good.mark (G : Good p ω h m) {b : Bool} {i : ℕ} {t : MosaicTime} (hl : Legit p ω h n (1, b, i, t))
    (hN : ∀ᶠ j in atTop, (ringNum (p.finite j ω) (p.scale j) h m b i .stop : ℤ) = rimLen (p.finite j ω) n) {l : ℝ}
    (hlim : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l))
    (hk : KK p ω h m n fun j => ringNum (p.finite j ω) (p.scale j) h m b i t) :
    InCut p ω h m n l (fun j => ringNum (p.finite j ω) (p.scale j) h m b i t) (mosaicTime m t) := by
  obtain ⟨⟨r, hr, hc, ht⟩, -, -⟩ := id hl
  obtain ⟨y, hy, hy1, hy2⟩ := P1681.ring_limits G.ring.ready G.ring.slice G.ring.legal hr hc
  obtain ⟨t0, t1⟩ := G.mark_time hl
  have h1 := hy2 b .stop (by simp [mosaicTime]) (by simp [mosaicTime])
  obtain rfl : l = y := by
    refine tendsto_nhds_unique hlim ?_
    have h2 : y * mosaicTime m .stop = y := by simp [mosaicTime]
    rw [h2] at h1
    refine h1.congr' (hN.mono fun j hj => ?_)
    simp only [← hj, Int.cast_natCast]
  exact ⟨hk, .above (.ring hl), (hy2 b t t0.le t1.le).congr fun j => by push_cast; rfl, .inr (.inr ⟨t0, t1⟩)⟩

theorem InCut.unit {l θ : ℝ} {q : Sq} (C : InCut p ω h m n l q θ) : 0 ≤ θ ∧ θ ≤ 1 := by
  rcases C.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h1, h2⟩
  · norm_num
  · norm_num
  · exact ⟨h1.le, h2.le⟩

/-- Two cuts, around the rim. -/
theorem InCut.cyc (G : Good p ω h m) {l θ θ' : ℝ} {q q' : Sq} (hl : 0 < l) (hlim : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l))
    (C : InCut p ω h m n l q θ) (C' : InCut p ω h m n l q' θ') (hθ : θ < θ') (i : ℤ) : Sp (fun j => q' j + i * rimLen (p.finite j ω) n) q := by
  by_cases h0 : l * θ' + i * l - l * θ = 0
  · have h1 : θ' + i - θ = 0 := by
      have : l * (θ' + i - θ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hl.ne'
    have u := C.unit; have u' := C'.unit
    have h2 : (i : ℝ) < 0 := by linarith
    have h3 : (-1 : ℝ) ≤ i := by linarith
    have h2 : i < 0 := by exact_mod_cast h2
    have h3 : -1 ≤ i := by exact_mod_cast h3
    obtain rfl : i = -1 := by omega
    push_cast at h1
    have e1 : θ = 0 := by linarith
    have e2 : θ' = 1 := by linarith
    refine .inl ?_
    rcases C.ends with ⟨-, k⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · rcases C'.ends with ⟨k', -⟩ | ⟨-, k'⟩ | ⟨-, k'⟩
      · linarith
      · filter_upwards [k, k'] with j a b; rw [a, b]; ring
      · linarith
    · linarith
    · linarith
  · refine sp_of_lim G.line.ready.base.scale h0 ?_
    exact ((C'.lim.add (hlim.const_mul (i : ℝ))).sub C.lim).congr fun j => by push_cast; ring

theorem Good.rim_self (G : Good p ω h m) (hn : Here p ω n) (x : Sq) (i : ℤ) : Sp (fun j => x j + i * rimLen (p.finite j ω) n) x := by
  rcases lt_trichotomy i 0 with h0 | rfl | h0
  · refine .inr (.inr (tendsto_atTop.2 fun N => ?_))
    filter_upwards [G.rim_top hn N, G.rim_top hn 0] with j h1 h2
    have : i * rimLen (p.finite j ω) n ≤ -1 * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) h2
    omega
  · exact .inl (.of_forall fun j => by simp)
  · refine .inr (.inl (tendsto_atTop.2 fun N => ?_))
    filter_upwards [G.rim_top hn N, G.rim_top hn 0] with j h1 h2
    have : 1 * rimLen (p.finite j ω) n ≤ i * rimLen (p.finite j ω) n := mul_le_mul_of_nonneg_right (by omega) h2
    omega

/-- **One slice of the rim of a fresh caller.** -/
theorem FatF.arc (G : Good p ω h m) (ok : RimOK p ω h m S n) (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true)
    {l θ θ' : ℝ} {q q' : Sq} (hl : 0 < l) (hlim : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l))
    (C : InCut p ω h m n l q θ) (C' : InCut p ω h m n l q' θ') (hθ : θ < θ') {a b : Sq} {c : ℤ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hab : ((∀ᶠ j in atTop, a j = q j + c) ∧ ∀ᶠ j in atTop, b j = q' j + c) ∨
      ((∀ᶠ j in atTop, a j = rimLen (p.finite j ω) n - q' j + c) ∧ ∀ᶠ j in atTop, b j = rimLen (p.finite j ω) n - q j + c))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j ∧ q' j ≤ rimLen (p.finite j ω) n)
    (hr : ∀ᶠ j in atTop, ∀ k, (∃ d, OnRim p ω S n j (k % rimLen (p.finite j ω) n) d) ↔
      ∃ i : ℤ, a j ≤ k + i * rimLen (p.finite j ω) n ∧ k + i * rimLen (p.finite j ω) n < b j) : FatF p ω h m S n := by
  have hn := ok.here
  have K := cls G.env.set n
  have kN : KK p ω h m n fun j => rimLen (p.finite j ω) n := seen_rim G.env.set hn
  have fN : Flat p ω h m n fun j => rimLen (p.finite j ω) n := .rim G hn
  have cyc := C.cyc G hl hlim C' hθ
  have fa : (KK p ω h m n a ∧ Flat p ω h m n a) ∧ (KK p ω h m n b ∧ Flat p ω h m n b) := by
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨⟨K.congr (K.addc C.kk c) (e1.mono fun j hj => hj.symm), (C.flat.add G (.const c)).congr (e1.mono fun j hj => hj.symm)⟩,
        K.congr (K.addc C'.kk c) (e2.mono fun j hj => hj.symm), (C'.flat.add G (.const c)).congr (e2.mono fun j hj => hj.symm)⟩
    · exact ⟨⟨K.congr (K.addc (K.sub kN C'.kk) c) (e1.mono fun j hj => hj.symm), ((fN.sub G C'.flat).add G (.const c)).congr (e1.mono fun j hj => hj.symm)⟩,
        K.congr (K.addc (K.sub kN C.kk) c) (e2.mono fun j hj => hj.symm), ((fN.sub G C.flat).add G (.const c)).congr (e2.mono fun j hj => hj.symm)⟩
  have ba : ∀ i : ℤ, Sp (fun j => b j + i * rimLen (p.finite j ω) n) a := fun i => by
    refine (cyc i).of_sub ?_
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · filter_upwards [e1, e2] with j h1 h2; rw [h1, h2]; ring
    · filter_upwards [e1, e2] with j h1 h2; rw [h1, h2]; ring
  have ab : ∀ i : ℤ, Sp (fun j => a j + i * rimLen (p.finite j ω) n) b := fun i =>
    (ba (-i)).of_neg (.of_forall fun j => by ring)
  refine ⟨ok, hfr, {a, b}, ?_, ?_, [(a, b)], by simp, ?_⟩
  · rintro x (rfl | rfl)
    exacts [fa.1, fa.2]
  · rintro x (rfl | rfl) y (rfl | rfl) i
    exacts [G.rim_self hn _ i, ab i, ba i, G.rim_self hn _ i]
  · filter_upwards [hr, hq, G.rim_top hn 1, (show ∀ᶠ j in atTop, 0 ≤ a j ∧ b j ≤ rimLen (p.finite j ω) n + c by
      rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> filter_upwards [e1, e2, hq] with j h1 h2 h3 <;> omega)] with j h1 h2 h3 h4
    exact ⟨by simp only [List.mem_singleton, forall_eq]; omega, fun k => by simp only [List.mem_singleton, exists_eq_left]; exact h1 k⟩

end CriticalFK.P1338
