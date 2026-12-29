import CriticalFK.P25Split

/-! P25, existence: the splitting of the half-plane with the boundary values `x.1` and `x.2` by a
level line of height `s`: it is a splitting in the sense of `Spl.Ok`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open QuantumZipper (zeroGFFTestCov)
open MoT.S13S2 (spot slot dom_eq_of_mem slot_inj measurableSet_slot measurable_chart)
open scoped ENNReal ContDiff Classical
namespace CriticalFK.P25

/-- `λ = π / 2`. -/
abbrev lm4 : ℝ := Real.pi / 2

/-- The weights of the line at height `s` and orientation `σ`. -/
def wl (x : ℝ × ℝ) (s σ : ℝ) : ℝ := -1 - σ * (x.1 - s) / lm4
def wr (x : ℝ × ℝ) (s σ : ℝ) : ℝ := -1 + σ * (x.2 - s) / lm4

/-- The heights for which the line exists. -/
structure Fits (x : ℝ × ℝ) (s σ : ℝ) : Prop where
  sg : σ = 1 ∨ σ = -1
  left : σ * (x.1 - s) < lm4
  right : -lm4 < σ * (x.2 - s)

theorem lm4_pos : 0 < lm4 := by unfold lm4; positivity

theorem Fits.wl {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) : -2 < wl x s σ := by
  have h1 : σ * (x.1 - s) / lm4 < 1 := (div_lt_one lm4_pos).2 h.left
  unfold P25.wl; linarith

theorem Fits.wr {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) : -2 < wr x s σ := by
  have h1 : -1 < σ * (x.2 - s) / lm4 := by rw [lt_div_iff₀ lm4_pos]; linarith [h.right]
  unfold P25.wr; linarith

theorem Fits.sq {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) : σ * σ = 1 := by
  rcases h.sg with h | h <;> rw [h] <;> norm_num

theorem Fits.hl {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) : s + σ * hl (P25.wl x s σ) = x.1 := by
  have h1 := h.sq
  have h2 := lm4_pos.ne'
  have e : P25.hl (P25.wl x s σ) = σ * (x.1 - s) := by
    unfold P25.hl P25.wl; field_simp; ring
  rw [e, ← mul_assoc, h1]; ring

theorem Fits.hr {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) : s + σ * hr (P25.wr x s σ) = x.2 := by
  have h1 := h.sq
  have h2 := lm4_pos.ne'
  have e : P25.hr (P25.wr x s σ) = σ * (x.2 - s) := by
    unfold P25.hr P25.wr; field_simp; ring
  rw [e, ← mul_assoc, h1]; ring

/-- The list of the pockets on the side `t`. -/
def pk (l r : ℝ) (t : Side) : ℕ → Curve → Pocket :=
  if h : -2 < l ∧ -2 < r then (exists_list t h.1 h.2).choose else fun _ _ => default

theorem pk_spec {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (t : Side) :
    (∀ i, Measurable (pk l r t i)) ∧ ∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → p.side = t →
      ∃ i, c ∈ slot t (pk l r t) i ∧ (pk l r t i c).dom = p.dom := by
  have e : pk l r t = (exists_list t hl hr).choose := dite_eq_left ⟨hl, hr⟩
  rw [e]; exact (exists_list t hl hr).choose_spec

/-- The mean given the line. -/
def mn (l r : ℝ) : Curve → ℂ → ℝ :=
  if h : -2 < l ∧ -2 < r then (star h.1 h.2).choose else fun _ _ => 0

/-- The entries of the list which count. -/
def oks (l r : ℝ) (i : Ix) : Set Curve := slot i.1 (pk l r i.1) i.2 ∩ {c | N4_5I.Good c}

/-- The charts of the pockets. -/
def kd (l r : ℝ) (i : Ix) (c : Curve) : SphereMap :=
  if c ∈ oks l r i then (pk l r i.1 i.2 c).chart else id

section
variable {l r : ℝ} (hl : -2 < l) (hr : -2 < r)

theorem kd_eq {i : Ix} {c : Curve} (hc : c ∈ oks l r i) : kd l r i c = (pk l r i.1 i.2 c).chart :=
  ite_eq_left hc

theorem V_kd {i : Ix} {c : Curve} (hc : c ∈ oks l r i) :
    V (kd l r i c) = points (pk l r i.1 i.2 c).dom := by
  rw [kd_eq hc]; exact (gd_chart hc.1.1).2

theorem kd_gd (i : Ix) (c : Curve) : Gd (kd l r i c) := by
  by_cases hc : c ∈ oks l r i
  · rw [kd_eq hc]; exact (gd_chart hc.1.1).1
  · rw [show kd l r i c = id from ite_eq_right hc]; exact gd_id

theorem kd_disj {c : Curve} {i j : Ix} (hij : i ≠ j) (hi : c ∈ oks l r i) (hj : c ∈ oks l r j) :
    Disjoint (V (kd l r i c)) (V (kd l r j c)) := by
  rw [V_kd hi, V_kd hj]
  refine disjoint_left.2 fun z hz hz' => hij ?_
  have hd := dom_eq_of_mem hi.1.1 hj.1.1 hz hz'
  have hs := (MoT.S12G.same_pocket ⟨hi.2.1, good_chord hi.2⟩ hi.1.1 hj.1.1 hd).1
  have h1 : i.1 = j.1 := hi.1.2.1.symm.trans (hs.trans hj.1.2.1)
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  obtain rfl : a = b := h1
  exact Prod.ext rfl (slot_inj hi.1 hj.1 hd)

include hl hr

theorem oks_meas (i : Ix) : MeasurableSet (oks l r i) :=
  (measurableSet_slot (pk_spec hl hr i.1).1 i.2).inter N4_5I.measurableSet_good

theorem kd_meas (i : Ix) (z : Sph) : Measurable fun c => kd l r i c z := by
  have e : (fun c => kd l r i c z) =
      fun c => if c ∈ oks l r i then (pk l r i.1 i.2 c).chart z else z := by
    funext c; unfold kd; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (oks_meas hl hr i) ((measurable_chart z).comp ((pk_spec hl hr i.1).1 i.2))
    measurable_const

/-- The cells fill the complement of the line. -/
theorem kd_reg : ∀ᵐ c ∂ln l r, (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c)) = H \ c.finiteTrace := by
  filter_upwards [(pk_spec hl hr .left).2, (pk_spec hl hr .right).2, ln_good hl hr] with c h1 h2 h3
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi, hz⟩
    rw [V_kd hi] at hz
    obtain ⟨w, -, e⟩ := hi.1.1.2.2.2.1
    rw [e] at hz; exact connectedComponentIn_subset _ _ hz
  · intro hz
    obtain ⟨p, hp, e⟩ := good_pocket h3 (A := connectedComponentIn (H \ c.finiteTrace) z) ⟨z, hz, rfl⟩
    have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
    obtain ⟨i, hi, hd⟩ : ∃ i, c ∈ slot p.side (pk l r p.side) i ∧ (pk l r p.side i c).dom = p.dom := by
      rcases hs : p.side with _ | _
      · exact h1 p hp hs
      · exact h2 p hp hs
    refine ⟨(p.side, i), ⟨hi, h3⟩, ?_⟩
    rw [V_kd (i := (p.side, i)) ⟨hi, h3⟩]
    show z ∈ points (pk l r p.side i c).dom
    rw [hd]; exact hzp

theorem mn_spec : (∀ c, Measurable (mn l r c)) ∧
    (∀ᵐ c ∂ln l r, ∀ p : Pocket, p.ofChord c → ∀ z ∈ H,
      mn l r c (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z) ∧
    ∀ Φ : HTest, Integrable (fun c => gCF (offTr c) (mn l r c) Φ) (ln l r) ∧
      ∫ c, gCF (offTr c) (mn l r c) Φ ∂ln l r = gCF HO (two (P25.hl l) (P25.hr r)) Φ := by
  have e : mn l r = (star hl hr).choose := dite_eq_left ⟨hl, hr⟩
  obtain ⟨h1, h2, h3⟩ := (star hl hr).choose_spec
  rw [e]
  exact ⟨fun c => h1.comp measurable_prodMk_right, h2, h3⟩

/-- The line is a null set. -/
theorem ln_vol : ∀ᵐ c ∂ln l r, volume (H ∩ c.finiteTrace) = 0 := by
  filter_upwards [N4_7Meas.conj1 4 ord4 _ (N5_2.ready_of_legal (N7_1.legal_adj hl hr))] with c h
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (h.trans_lt ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **The identity of the line** with a height and an orientation. -/
theorem lin_id (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (Φ : HTest) :
    AEStronglyMeasurable (fun c => gc (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c))
      (fun z => s + σ * mn l r c z) Φ) (ln l r) ∧
    ∫ c, gc (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c)) (fun z => s + σ * mn l r c z) Φ ∂ln l r =
      gc H (fun z => s + σ * two (P25.hl l) (P25.hr r) z) Φ := by
  obtain ⟨h1, h2, h3⟩ := mn_spec hl hr
  set C := max (max |pL l .left| |pL l .right|) (max |pR r .left| |pR r .right|) with hC
  have hb : ∀ t, |pL l t| ≤ C ∧ |pR r t| ≤ C := fun t => by
    rcases t with _ | _
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have key : (fun c => gc (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c))
      (fun z => s + σ * mn l r c z) Φ) =ᵐ[ln l r] fun c =>
        Complex.exp (Complex.I * ((s * ∫ z, Φ z : ℝ) : ℂ)) * gCF (offTr c) (mn l r c) (σ • Φ) := by
    filter_upwards [kd_reg hl hr, h2, ln_vol hl hr] with c e hv h0
    have hO : (⋃ i, ⋃ _ : c ∈ oks l r i, V (kd l r i c)) = (offTr c : Set ℂ) := e
    rw [hO]
    refine gc_affine (offTr_sub c) ?_ (h1 c) (C := C) (fun z hz => ?_) s hσ Φ
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
      exact ⟨hzH, fun h => hz ⟨hzH, h⟩⟩
    · rw [← SetLike.mem_coe, ← hO] at hz
      simp only [mem_iUnion] at hz
      obtain ⟨i, hi, w, hw, rfl⟩ := hz
      rw [kd_eq hi, hv _ hi.1.1 w hw, abs_le]
      exact two_mem hw (abs_le.1 (hb _).1) (abs_le.1 (hb _).2)
  refine ⟨((h3 (σ • Φ)).1.aestronglyMeasurable.const_mul _).congr key.symm, ?_⟩
  rw [integral_congr_ae key, integral_const_mul, (h3 (σ • Φ)).2]
  refine (gc_affine (D := HO) subset_rfl (ae_of_all _ fun z hz => hz) (measurable_two _ _)
    (C := max |P25.hl l| |P25.hr r|) (fun z hz => ?_) s hσ Φ).symm
  rw [abs_le]
  exact two_mem hz (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _))

end

/-- **The splitting by a level line.** -/
def std (x : ℝ × ℝ) (s σ : ℝ) : Spl where
  law := ln (wl x s σ) (wr x s σ)
  ok := oks (wl x s σ) (wr x s σ)
  kid := kd (wl x s σ) (wr x s σ)
  lr i := if i.1 = .left then (x.1, s - σ * lm4) else (s + σ * lm4, x.2)
  M c z := s + σ * mn (wl x s σ) (wr x s σ) c z

theorem std_ok {x : ℝ × ℝ} {s σ B : ℝ} (h : Fits x s σ) (hb : |x.1| ≤ B ∧ |x.2| ≤ B)
    (hs : |s - σ * lm4| ≤ B ∧ |s + σ * lm4| ≤ B) : (std x s σ).Ok x B where
  prob := ln_prob h.wl h.wr
  mok := oks_meas h.wl h.wr
  mkid i z := kd_meas h.wl h.wr i (pt z)
  gd := kd_gd
  disj c i j hij hi hj := kd_disj hij hi hj
  hit z hz := by
    have hne : z.im ≠ 0 := (show (0 : ℝ) < z.im from hz).ne'
    filter_upwards [kd_reg h.wl h.wr, N35_4FinCho.ae_notMem_chordal (k := 4) (by norm_num)
      (by norm_num) (N7_1.legal_adj h.wl h.wr).1 hne] with c h1 h2
    show z ∈ ⋃ i, ⋃ _ : c ∈ oks _ _ i, V (kd _ _ i c)
    rw [h1]
    exact ⟨hz, h2⟩
  bd i := by
    show |(if i.1 = .left then (x.1, s - σ * lm4) else (s + σ * lm4, x.2)).1| ≤ B ∧
      |(if i.1 = .left then (x.1, s - σ * lm4) else (s + σ * lm4, x.2)).2| ≤ B
    split_ifs
    · exact ⟨hb.1, hs.1⟩
    · exact ⟨hs.2, hb.2⟩
  bx := hb
  mM c := ((mn_spec h.wl h.wr).1 c |>.const_mul σ).const_add s
  val := by
    filter_upwards [(mn_spec h.wl h.wr).2.1] with c hc i hi z hz
    show s + σ * mn _ _ c (localCoord (kd _ _ i c) z) = _
    rw [kd_eq hi, hc _ hi.1.1 z hz, hi.1.2.1]
    show _ = two (if i.1 = .left then (x.1, s - σ * lm4) else (s + σ * lm4, x.2)).1
      (if i.1 = .left then (x.1, s - σ * lm4) else (s + σ * lm4, x.2)).2 z
    rcases i with ⟨_ | _, i⟩
    · show s + σ * two (P25.hl _) (-(Real.pi / 2)) z = two x.1 (s - σ * lm4) z
      rw [← h.hl]; unfold two lm4; ring
    · show s + σ * two (Real.pi / 2) (P25.hr _) z = two (s + σ * lm4) x.2 z
      rw [← h.hr]; unfold two lm4; ring
  id Φ := by
    obtain ⟨h1, h2⟩ := lin_id h.wl h.wr s h.sg Φ
    refine ⟨h1, h2.trans ?_⟩
    congr 1
    funext z
    rw [← h.hl, ← h.hr]; unfold two; ring

end CriticalFK.P25
