import CriticalFK.P580FourDips
import CriticalFK.P580Aperture
import CriticalFK.P580Protected

/-! P580: a protected half of a limit reading, read at all late bases near it; the initial wall
(pp. 183--185, 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

theorem positive_spec {w : S20.TangentRecord} (h : S20.ExactlyOnePositive w) :
    S20.TangentPositive w (positiveHalf w) ∧ ∀ b', b' ≠ positiveHalf w → S20.TangentDip w b' := by
  unfold positiveHalf
  rw [dite_eq_left h.2]
  exact h.2.choose_spec

section One
variable {c : S20.ScaleParameters} {e : PassageCase} {D : ℚ} {j k : ℕ} (he : e.regime = reg D j)
  {r P K : ℝ} {x : HelperSample × (Fin c.moment → ℤ)} {a : Fin c.moment} {dips : S21.Bit → Prop}
  (hS : Shape j D e.bound dips (labelPath x.1.main) ((x.2 a).toNat : ℤ) r P)
  (hP : Placed x.1.main ((x.2 a).toNat : ℤ) j r P K)
  (hb : ∀ m : ℕ, r ≤ m → (m:ℝ) ≤ S20.windowOuter j * r →
    0 < incr (labelPath x.1.main) ((x.2 a).toNat : ℤ) e.half m)
  (hK : 2*(e.bound:ℝ) + 4 ≤ K) (hj : k + 2 ≤ j) (hk : e.kind ≠ .none)
  (hm : ENNReal.ofReal (12*D) <
    (apertureReading x.1 x.2 r P a e.half.coordinate (!e.half.forward)).margin k)
include he hS hP hb hK hj hk hm

theorem view_aperture : (actualView e r a x).aperture =
    x.1.trace.aperture (x.1.trace.label (x.2 a).toNat e.half.coordinate) (!e.half.forward)
      (if !e.half.forward then (x.2 a).toNat - ⌈r⌉₊ else (x.2 a).toNat + ⌈r⌉₊) := by
  have h := aperture_same hS hP e.half hb hK (by omega : 1 ≤ j)
  change _ = (balancedTrace x.1.main.code).aperture _ _ _
  rw [show x.1.trace = balancedTrace x.1.main.code from rfl, h]
  unfold actualView
  dsimp only
  rw [ite_eq_right hk, outer_eq he]
  rfl

theorem view_cleared : Cleared (actualView e r a x).trace ((actualView e r a x).label e) e.half.forward
    (actualView e r a x).aperture (if e.half.forward then (actualView e r a x).base + outerCut e r true
      else (actualView e r a x).base - outerCut e r false) (12*D*P) := by
  have hA := view_aperture he hS hP hb hK hj hk hm
  have hr := hP.time
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hP0 : 0 < P := zero_lt_one.trans_le hP.unit
  obtain ⟨hio,ho,hl1,hl2⟩ := cuts (w := actualView e r a x) he rfl hS hP
  have hl := main_length x.1.main
  obtain ⟨hkind,hclear⟩ := margin_clear hP0 hm
  rw [← hA] at hkind hclear
  have hcut : ∀ b, ((k:ℝ)+1)*r ≤ outerCut e r b := by
    intro b
    rw [outer_eq he]
    have h1 := Nat.lt_floor_add_one (S20.windowOuter j * r)
    have h2 : ((k:ℝ)+2) ≤ j := by exact_mod_cast hj
    have h3 : ((k:ℝ)+3)*r ≤ S20.windowOuter j * r :=
      mul_le_mul_of_nonneg_right (by unfold S20.windowOuter; linarith) hr0.le
    nlinarith
  change outerCut e r false < (x.2 a).toNat at hl1
  change (x.2 a).toNat + outerCut e r true < _ at hl2
  have hA' : (actualView e r a x).aperture = x.1.trace.aperture
      (x.1.trace.label (x.2 a).toNat e.half.coordinate) (!e.half.forward)
      (if e.half.forward then (x.2 a).toNat + outerCut e r e.half.forward else
        (x.2 a).toNat - outerCut e r e.half.forward) := by
    unfold actualView; dsimp only; rw [ite_eq_right hk]
  change Cleared x.1.trace (x.1.trace.label (x.2 a).toNat e.half.coordinate) e.half.forward
    (actualView e r a x).aperture (if e.half.forward then (x.2 a).toNat + outerCut e r true
      else (x.2 a).toNat - outerCut e r false) (12*D*P)
  have hlen : x.1.trace.steps.length = x.1.main.word.length := hl
  cases hf : e.half.forward with
  | true =>
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hclear hA' ⊢
    have hcases := aperture_future_cases x.1.trace (H := x.1.trace.label (x.2 a).toNat e.half.coordinate)
      ((x.2 a).toNat + outerCut e r true)
    rw [← hA'] at hcases
    refine ⟨fun u hu hrg => hclear u hu ?_, fun u hu => ?_, fun _ => ?_, fun h => by simp at h⟩
    · simp only [Range, ite_true] at hrg
      refine ⟨?_,hrg.2⟩
      have h1 : (((x.2 a).toNat + outerCut e r true : ℕ) : ℝ) ≤ u := by exact_mod_cast hrg.1
      push_cast at h1
      linarith [hcut true]
    · simp only [ite_true] at hu
      rcases hcases with h | ⟨-,h1,-,h2⟩ | ⟨-,-,h1,-,h2⟩
      · exact absurd h hkind
      · exact h2 u hu.1 (h1 ▸ hu.2)
      · exact h2 u hu.1 hu.2
    · rcases hcases with h | ⟨h0,h1,h2,-⟩ | ⟨h0,h1,h2,-⟩
      · exact absurd h hkind
      · refine ⟨h1 ▸ h2, h1.le, fun h => absurd h0 h, by rw [h0]; simp⟩
      · exact ⟨h1, h2.le, fun _ => h2, by rw [h0]; simp⟩
  | false =>
    simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hclear hA' ⊢
    have hcases := aperture_past_cases x.1.trace (H := x.1.trace.label (x.2 a).toNat e.half.coordinate)
      ((x.2 a).toNat - outerCut e r false)
    rw [← hA'] at hcases
    refine ⟨fun u hu hrg => hclear u hu ?_, fun u hu => ?_, fun h => by simp at h, fun _ => ?_⟩
    · simp only [Range, Bool.false_eq_true, ite_false] at hrg
      refine ⟨hrg.1,?_⟩
      have h1 : ((u + outerCut e r false : ℕ) : ℝ) ≤ (x.2 a).toNat := by exact_mod_cast (by omega)
      push_cast at h1
      linarith [hcut false]
    · simp only [Bool.false_eq_true, ite_false] at hu
      rcases hcases with h | ⟨-,-,-,h2⟩ | ⟨h0,-,-,-,h2⟩
      · exact absurd h hkind
      · exact h2 u hu.2
      · rw [h0] at hu
        exact h2 u (by simpa using hu.1) hu.2
    · rcases hcases with h | ⟨h0,h1,h2,-⟩ | ⟨h0,h1,h2,-⟩
      · exact absurd h hkind
      · exact ⟨h2, fun h => absurd h0 h, fun _ => h1, by rw [h0]; simp⟩
      · exact ⟨h2, fun _ => h1, fun h => by rw [h0] at h; simp at h, by rw [h0]; simp⟩

end One

/-- The aperture of the selected half. -/
def selected {d : ℕ} (x : BaseReading d) : ApertureReading d :=
  x.aperture (positiveHalf x.main).coordinate (!(positiveHalf x.main).forward)

theorem continuous_aperture {d : ℕ} (i : Fin 2) (b : Bool) :
    Continuous fun y : BaseReading d => y.aperture i b :=
  (continuous_apply b).comp ((continuous_apply i).comp
    (continuous_snd.comp P574.base_inducing.continuous))
theorem continuous_kind {d : ℕ} : Continuous fun g : ApertureReading d => g.kind :=
  continuous_fst.comp P574.aperture_inducing.continuous
theorem continuous_margin {d : ℕ} (k : ℕ) : Continuous fun g : ApertureReading d => g.margin k :=
  (continuous_apply k).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp P574.aperture_inducing.continuous)))
theorem continuous_helper {d : ℕ} (k : Fin (2*d)) :
    Continuous fun g : ApertureReading d => g.helper k :=
  (continuous_apply k).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp P574.aperture_inducing.continuous)))

/-- What holds at every late base whose reading is near a protected reading. -/
structure Ready (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (e : PassageCase) (j : ℕ)
    (n : ℕ) (a : Fin c.moment) (z : (HelperSample × (Fin c.moment → ℤ)) × ℤ) : Prop where
  base : ((z.1.2 a).toNat : ℤ) = z.1.2 a
  shape : Shape j e.regime.D e.bound (· ≠ e.half) (labelPath z.1.1.main) ((z.1.2 a).toNat : ℤ)
    (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2)
  place : Placed z.1.1.main ((z.1.2 a).toNat : ℤ) j (levelTime c (s n) z.2)
    (levelPerimeter c (s n) z.2) (24*e.regime.D + 4*e.bound + 20)
  grid : (testGrid c (s n) : ℝ) < S20.windowInner j * levelTime c (s n) z.2
  aperture : (actualView e (levelTime c (s n) z.2) a z.1).aperture =
    z.1.1.trace.aperture (z.1.1.trace.label (z.1.2 a).toNat e.half.coordinate) (!e.half.forward)
      (if !e.half.forward then (z.1.2 a).toNat - ⌈levelTime c (s n) z.2⌉₊
        else (z.1.2 a).toNat + ⌈levelTime c (s n) z.2⌉₊)
  cleared : Cleared z.1.1.trace ((actualView e (levelTime c (s n) z.2) a z.1).label e) e.half.forward
    (actualView e (levelTime c (s n) z.2) a z.1).aperture
    (if e.half.forward then (z.1.2 a).toNat + outerCut e (levelTime c (s n) z.2) true
      else (z.1.2 a).toNat - outerCut e (levelTime c (s n) z.2) false)
    (12*e.regime.D*levelPerimeter c (s n) z.2)

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem kind_read (z : (HelperSample × (Fin c.moment → ℤ)) × ℤ) (n : ℕ) (a : Fin c.moment)
    (i : Fin 2) (past : Bool) : ((passageReading c (s n) z 0 a).aperture i past).kind =
      (z.1.1.trace.aperture (z.1.1.trace.label (z.1.2 a).toNat i) past
        (if past then (z.1.2 a).toNat - ⌈levelTime c (s n) z.2⌉₊
          else (z.1.2 a).toNat + ⌈levelTime c (s n) z.2⌉₊)).kind := by
  rw [reading_main]; rfl

/-- Near a protected reading: for every small size of dips, all large windows and bounds. -/
theorem half_ready (hbuf : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (a : Fin c.moment)
    {x : BaseReading c.moment} (h1 : S20.ExactlyOnePositive x.main)
    (h2 : ⨆ K, (selected x).margin K = ∞) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℚ, 0 < D → (D:ℝ) ≤ D₀ → ∃ j₀, ∀ j ≥ j₀, ∃ M₀ : ℝ, ∀ e : PassageCase,
      e.regime = reg D j → 0 < e.bound → M₀ ≤ e.bound → e.half = positiveHalf x.main →
        e.kind ≠ .none → ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ z ∈ Late c buffers s interval n,
          passageReading c (s n) z 0 a ∈ U → Ready c s e j n a z ∧
            (actualView e (levelTime c (s n) z.2) a z.1).aperture.kind = (selected x).kind := by
  obtain ⟨hpos,hdip⟩ := positive_spec h1
  obtain ⟨D₀,hD₀,hD⟩ := near_shape h1.1 (dips := (· ≠ positiveHalf x.main)) hdip
  refine ⟨D₀,hD₀,fun D hD0 hDD => ?_⟩
  obtain ⟨j₀,hj⟩ := hD D (by exact_mod_cast hD0) hDD
  obtain ⟨k,hk⟩ := lt_iSup_iff.1 (h2 ▸ ENNReal.ofReal_lt_top (r := 12*D) :
    ENNReal.ofReal (12*(D:ℝ)) < ⨆ K, (selected x).margin K)
  refine ⟨max j₀ (k+2), fun j hjj => ?_⟩
  obtain ⟨M₀,-,hM⟩ := hj j ((le_max_left _ _).trans hjj)
  refine ⟨M₀, fun e he hb0 hbM hhalf hkind => ?_⟩
  obtain ⟨r₀,hN⟩ := near_main ((hM e.bound hbM).and (near_positive h1.1.1 hpos j))
  have hc := continuous_aperture (d := c.moment) (positiveHalf x.main).coordinate
    (!(positiveHalf x.main).forward)
  have hN2 := (continuous_kind.comp hc).continuousAt.preimage_mem_nhds
    (IsOpen.mem_nhds (isOpen_discrete {(selected x).kind}) rfl)
  have hN3 := ((continuous_margin k).comp hc).continuousAt.eventually_const_lt hk
  refine ⟨_, inter_mem hN (inter_mem hN2 hN3), ?_⟩
  have hD' : (0:ℝ) < D := by exact_mod_cast hD0
  have hb' : (0:ℝ) < e.bound := by exact_mod_cast hb0
  filter_upwards [placed (interval := interval) hbuf hs j (K := 24*D + 4*e.bound + 20)
    (by linarith) r₀] with n hn z hz hU
  obtain ⟨ht,hP,hg,hr,-⟩ := hn z hz a
  have hP0 : 0 < levelPerimeter c (s n) z.2 := zero_lt_one.trans_le hP.unit
  obtain ⟨hU1,hU2,hU3⟩ := hU
  obtain ⟨hS,hpp⟩ := hU1 _ _ _ _ hr hP0 (congrArg BaseReading.main (reading_main z n a)).symm
  rw [← ht] at hS hpp
  rw [← hhalf] at hS hpp
  change ((passageReading c (s n) z 0 a).aperture _ _).kind = (selected x).kind at hU2
  change _ < ((passageReading c (s n) z 0 a).aperture _ _).margin k at hU3
  rw [← hhalf] at hU2 hU3
  rw [reading_main] at hU3
  rw [kind_read] at hU2
  have hjk : k+2 ≤ j := (le_max_right _ _).trans hjj
  have hA := view_aperture he hS hP hpp (by linarith) hjk hkind hU3
  have hC := view_cleared he hS hP hpp (by linarith) hjk hkind hU3
  have hDe : (e.regime.D : ℝ) = D := by rw [he]; rfl
  refine ⟨⟨ht, by rw [hDe]; exact hS, by rw [hDe]; exact hP, hg, hA, by rw [hDe]; exact hC⟩, ?_⟩
  rw [hA]; exact hU2

/-- An initial wall behind a protected half gives a regular buffered record without helper. -/
theorem wall_record (hbuf : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (a : Fin c.moment)
    {x : BaseReading c.moment} (h1 : S20.ExactlyOnePositive x.main)
    (h2 : ⨆ K, (selected x).margin K = ∞) (h3 : (selected x).kind = .initialWall) :
    ∃ e, PassageCase.Valid e c.moment ∧ ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∀ z ∈ Late c buffers s interval n, passageReading c (s n) z 0 a ∈ U →
        z ∈ Recorded c s a e n := by
  obtain ⟨D₀,hD₀,hD⟩ := half_ready (interval := interval) hbuf hs a h1 h2
  obtain ⟨D,hD0,hDD⟩ := rat_below hD₀
  obtain ⟨j₀,hj⟩ := hD D hD0 hDD
  obtain ⟨M₀,hM⟩ := hj (max j₀ 1) (le_max_left _ _)
  set j := max j₀ 1 with hjdef
  obtain ⟨M,hM0,hMM⟩ := rat_above M₀
  have hd : 0 < c.moment := hs.1.2.2.2.2.2.2.1
  by_cases hf : (positiveHalf x.main).forward = true
  · -- no finite reading of the future has an initial wall
    let e₀ : PassageCase := ⟨reg D j, M, .none, ⟨0,true⟩, 0⟩
    let e : PassageCase := ⟨reg D j, M, .initialWall, positiveHalf x.main, 0⟩
    refine ⟨e₀, ⟨reg_valid hD0 (le_max_right _ _), hM0, by simp [e₀], by simp only [e₀]; omega,
      by simp [e₀], by simp [e₀]⟩, ?_⟩
    obtain ⟨U,hU,hn⟩ := hM e rfl hM0 hMM rfl (by simp [e])
    refine ⟨U,hU,?_⟩
    filter_upwards [hn] with n hn z hz hzU
    obtain ⟨h4,h5⟩ := hn z hz hzU
    exact absurd (h5.trans h3) (h4.cleared.future hf).2.2.2
  · have hf' : (positiveHalf x.main).forward = false := by simpa using hf
    let e : PassageCase := ⟨reg D j, M, .initialWall, positiveHalf x.main, 0⟩
    refine ⟨e, ⟨reg_valid hD0 (le_max_right _ _), hM0, by simp [e], by simp only [e]; omega,
      fun _ => hf', by simp [e]⟩, ?_⟩
    obtain ⟨U,hU,hn⟩ := hM e rfl hM0 hMM rfl (by simp [e])
    refine ⟨U,hU,?_⟩
    filter_upwards [hn] with n hn z hz hzU
    obtain ⟨h4,h5⟩ := hn z hz hzU
    rw [h3] at h5
    have hq : e.hasHelper = false := by simp [PassageCase.hasHelper, e]
    have hT : (actualView e (levelTime c (s n) z.2) a z.1).trace = balancedTrace z.1.1.main.code := rfl
    constructor
    · exact main_regular (e := e) rfl hT h4.shape h4.place (fun b hb => by
          rcases hb with hb | hb
          · simp [e] at hb
          · exact hb)
        (fun _ => half_large rfl hT h4.shape h4.place hD0 rfl h4.cleared)
        (by simp [passageRecord, e]) (by rw [hq]; simp [passageRecord, hq])
    · refine half_buffered rfl hT h4.shape h4.place hD0 hM0 rfl h4.grid (by simp [e])
        ⟨by rw [h5]; simp [e], fun h => by rw [hq] at h; simp at h⟩ h4.cleared
        (by rw [h5]) (fun h => by rw [hq] at h; simp at h) (fun _ => rfl)

end CriticalFK.P580
