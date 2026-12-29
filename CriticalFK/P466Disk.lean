import CriticalFK.P466Track
import CriticalFK.P466Cut
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-! P466: the exploration, read in the disk, is a walk along its trunk with the loops of its field (`Walk`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44
open S07 (geometricMarks)
open P110 (Mo)

theorem norm_cis (w : ℂ) : (‖w‖ : ℂ) * cis w.arg = w := Complex.norm_mul_exp_arg_mul_I w

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

/-- **Winding numbers in the disk.** -/
theorem winds_mo {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hi : 0 < m.im) {F : ℝ≥0 → ℂ} {a b : ℝ≥0} {z : ℂ} {k : ℤ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hF0 : ∀ t ∈ Icc a b, 0 ≤ (F t).im) (hz : 0 ≤ z.im) (hc : F a = F b) (h : Winds F a b z k) :
    Winds (fun t => Mo x m (F t)) a b (Mo x m z) k := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  set C : ℂ := x * m * (m * m - 1) / (z + m) with hC
  have hzm := P110.mo_den hi hz
  have hC0 : C ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (P110.ne_zero_of_norm hx) (P110.ne_zero_of_norm hm)) fun h => P110.sq_ne hi hm ?_) hzm
    linear_combination -h
  have key : ∀ w : ℂ, 0 ≤ w.im → Mo x m w - Mo x m z = C * (w - z) / (w + m) := fun w hw => by
    have hwm := P110.mo_den hi hw
    rw [hC]; unfold Mo; field_simp; ring
  have hpos : ∀ t ∈ Icc a b, 0 < (F t + m).im := fun t ht => by
    rw [Complex.add_im]; exact add_pos_of_nonneg_of_pos (hF0 t ht) hi
  refine ⟨fun t => θ t + C.arg - (F t + m).arg, ?_, fun t ht => ?_, ?_⟩
  · refine (h1.add continuousOn_const).sub fun t ht => ?_
    have h4 : ContinuousAt Complex.arg (F t + m) := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hpos t ht).ne'))
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => F t + m) h4 ((hF.add continuousOn_const) t ht)
  · have h4 := h2 t ht
    have hq : F t + m ≠ 0 := P110.mo_den hi (hF0 t ht)
    have e := key (F t) (hF0 t ht)
    constructor
    · intro h5
      have h6 : C * (F t - z) / (F t + m) = 0 := by rw [← e]; exact sub_eq_zero.2 h5
      exact div_ne_zero (mul_ne_zero hC0 (sub_ne_zero.2 h4.1)) hq h6
    · show Mo x m (F t) - Mo x m z = ‖Mo x m (F t) - Mo x m z‖ * cis (θ t + C.arg - (F t + m).arg)
      rw [e, norm_div, norm_mul]
      have e1 : cis (θ t + C.arg) = cis (θ t + C.arg - (F t + m).arg) * cis (F t + m).arg := by rw [← cis_add, sub_add_cancel]
      have hc0 : cis (F t + m).arg ≠ 0 := Complex.exp_ne_zero _
      have hn0 : ((‖F t + m‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)
      have e2 : cis (θ t + C.arg - (F t + m).arg) = cis (θ t) * cis C.arg / cis (F t + m).arg := by rw [eq_div_iff hc0, ← e1, cis_add]
      rw [e2]
      calc C * (F t - z) / (F t + m)
          = ((‖C‖ : ℂ) * cis C.arg) * ((‖F t - z‖ : ℂ) * cis (θ t)) / ((‖F t + m‖ : ℂ) * cis (F t + m).arg) := by
            rw [norm_cis, norm_cis, ← h4.2]
        _ = _ := by push_cast; field_simp
  · show θ b + C.arg - (F b + m).arg - (θ a + C.arg - (F a + m).arg) = _
    rw [hc, ← h3]; ring

/-- Image of a cell with compact closure in the domain. -/
theorem frontier_image {φ : ℂ → ℂ} {C : Window} (hK : IsCompact (closure (points C))) (hc : ContinuousOn φ (closure (points C)))
    (hd : DifferentiableOn ℂ φ (points C)) (hi : InjOn φ (closure (points C))) :
    frontier (φ '' points C) = φ '' frontier (points C) := by
  have h1 : IsOpen (φ '' points C) := (IGBlueprint.Lib.N4_1.imgWin C φ hd (hi.mono subset_closure)).isOpen
  have h2 : closure (φ '' points C) = φ '' closure (points C) :=
    (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed).antisymm hc.image_closure
  have h3 : IsOpen (points C) := C.isOpen
  rw [h1.frontier_eq, h2, h3.frontier_eq, hi.image_sdiff_subset subset_closure]

/-- The loops of `h`, in the disk, with their directions. -/
def Loo (x y : ℂ) (h : HField) (V : Set ℂ) (k : ℤ) : Prop :=
  ∃ n, S10.CellIndex dWin (loopLayer h) n ∧ V = Mo x (P101.mid x y) '' filling h n ∧ k = turn h n

theorem ring_disk {x y : ℂ} (hd : GoodMarks x y) {h : HField} {n : ℕ} (hn : closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D) :
    frontier (Mo x (P101.mid x y) '' filling h n) = Mo x (P101.mid x y) '' ring h n := by
  have hK : IsCompact (closure (points (S10.cell dWin (loopLayer h) n))) :=
    ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (subset_closure.trans hn)).isCompact_closure
  rw [show IGBlueprint.D = points dWin from Metric.isOpen_ball.interior_eq.symm] at hn
  have c1 := toHalf_conf'
  have c2 := mo_conf hd
  have e1 := frontier_image hK (c1.diff.continuousOn.mono hn) (c1.diff.mono (subset_closure.trans hn)) (c1.inj.mono hn)
  have m1 : MapsTo toHalf (closure (points (S10.cell dWin (loopLayer h) n))) (points hWin) := c1.maps.mono_left hn
  have d2 : DifferentiableOn ℂ (Mo x (P101.mid x y) ∘ toHalf) (closure (points (S10.cell dWin (loopLayer h) n))) :=
    c2.diff.comp (c1.diff.mono hn) m1
  have e2 := frontier_image hK d2.continuousOn (d2.mono subset_closure) (c2.inj.comp (c1.inj.mono hn) m1)
  unfold filling ring filling
  rw [e1, ← image_comp, ← image_comp]
  exact e2

/-- **The walk.** -/
theorem walk_of {c : ℝ} {x y : ℂ} {J : Fld dWin} (hd : GoodMarks x y) {g : S05.Geometry}
    (H : IsTour (chordField c x y J) g) (ht : Continuous (trunkAt (chordField c x y J))) (hti : Function.Injective (trunkAt (chordField c x y J)))
    (ht0 : ∀ u, 0 ≤ (trunkAt (chordField c x y J) u).im)
    (hL : ∀ n, S10.CellIndex dWin (loopLayer (chordField c x y J)) n →
      closure (points (S10.cell dWin (loopLayer (chordField c x y J)) n)) ⊆ IGBlueprint.D) :
    Walk (S05.parentTrace (geometricMarks x y) g) (tr c x y J) g.clock (fun a b => ∃ j, g.excursion j = some (a, b)) (Loo x y (chordField c x y J)) := by
  set h := chordField c x y J with hh
  set m := P101.mid x y with hm
  have hm1 : ‖m‖ = 1 := P101.mid_norm x y
  have hi : 0 < m.im := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hgt : P103.Tame g := H.fine.gen.tame
  have hβ : ∀ t, S05.parentTrace (geometricMarks x y) g t = Mo x m (g.full t) := fun t => P112.trace_eq (d := geometricMarks x y) hd hgt t
  have hinj := P110.mo_inj hd.1 hm1 hi
  have hmc : ContinuousOn (Mo x m) {z | 0 ≤ z.im} := fun z hz => (P110.mo_cont hi hz).continuousAt.continuousWithinAt
  have hrim : ∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ z ∈ ring h n, 0 ≤ z.im := fun n hn z hz => (ring_im (hL n hn) hz).le
  have hfr : ∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ u, tr c x y J u ∈ frontier (Mo x m '' filling h n) ↔ trunkAt h u ∈ ring h n := by
    intro n hn u
    rw [ring_disk hd (hL n hn)]
    constructor
    · rintro ⟨z, hz, e⟩
      rw [← hinj (hrim n hn z hz) (ht0 u) e]; exact hz
    · intro hz; exact ⟨_, hz, rfl⟩
  have hfi : ∀ n, S10.CellIndex dWin (loopLayer h) n → first (tr c x y J) (Mo x m '' filling h n) = contact h n := fun n hn => by
    unfold first contact
    congr 1; ext u; exact hfr n hn u
  have lap : ∀ {n a b}, S10.CellIndex dWin (loopLayer h) n → Tours h g n a b →
      Lap (S05.parentTrace (geometricMarks x y) g) (tr c x y J) g.clock (Mo x m '' filling h n) (turn h n) a b := by
    intro n a b hn T
    refine ⟨T.lt, fun t htt => (T.still t htt).trans (hfi n hn).symm, by rw [hβ, hβ, T.closed], ?_, ?_, ?_⟩
    · intro s hs t htt e
      rw [hβ, hβ] at e
      exact T.once hs htt (hinj (H.full.2 s) (H.full.2 t) e)
    · rw [ring_disk hd (hL n hn), ← T.onto, image_image]
      exact image_congr fun t _ => hβ t
    · rintro _ ⟨z, hz, rfl⟩
      have hz0 : 0 ≤ z.im := by
        obtain ⟨w, hw, rfl⟩ := hz
        have : w ∈ points dWin := by
          rw [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq]; exact hL n hn (subset_closure hw)
        exact (show 0 < (toHalf w).im from toHalf_conf'.maps this).le
      have := winds_mo hd.1 hm1 hi T.lt.le H.full.1.continuousOn (fun t _ => H.full.2 t) hz0 T.closed (T.winds z hz)
      rwa [show (fun t => Mo x m (g.full t)) = S05.parentTrace (geometricMarks x y) g from funext fun t => (hβ t).symm] at this
  refine ⟨P103.parentTrace_continuous _ hgt, hmc.comp_continuous ht ht0, fun u v e => hti (hinj (ht0 u) (ht0 v) e), H.clock, fun t hn => ?_,
    fun s t hst e => ?_, ?_, ?_, ?_⟩
  · have hn' : ¬ InTour g t := fun ⟨j, a, b, hj, hI⟩ => hn ⟨a, b, ⟨j, hj⟩, hI⟩
    rw [hβ, (H.off t hn').1, H.trunk]; rfl
  · obtain ⟨j, a, b, hj, h1, h2⟩ := H.pause s t hst e
    exact ⟨a, b, ⟨j, hj⟩, h1, h2⟩
  · rintro a b ⟨j, hj⟩
    obtain ⟨n, ⟨hn, u, hu⟩, T⟩ := H.tours j a b hj
    exact ⟨_, _, ⟨n, hn, rfl, rfl⟩, ⟨u, (hfr n hn u).2 hu⟩, lap hn T⟩
  · rintro V k ⟨n, hn, rfl, rfl⟩ ⟨u, hu⟩
    obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := H.all n ⟨hn, u, (hfr n hn u).1 hu⟩
    exact ⟨a, b, ⟨j, hj⟩, lap hn T⟩
  · rintro V k ⟨n, hn, rfl, rfl⟩
    refine ⟨?_, by rcases turn_eq h n with e | e <;> rw [e] <;> decide⟩
    have h1 : S10.rationalPoint n ∈ points (S10.cell dWin (loopLayer h) n) := by
      rw [P202.cell_of_index hn]
      have : S10.rationalPoint n ∈ points (P202.offL dWin (loopLayer h)) := by rw [P202.points_offL]; exact hn.1
      exact mem_connectedComponentIn this
    exact ⟨_, _, ⟨_, h1, rfl⟩, rfl⟩

/-- The trunk up to the clock of `s` is on the past of the path. -/
theorem Walk.trunk_mem {β T : ℝ≥0 → ℂ} {c : ℝ≥0 → ℝ≥0} {E : ℝ≥0 → ℝ≥0 → Prop} {Λ : Set ℂ → ℤ → Prop} (W : Walk β T c E Λ) {s u : ℝ≥0}
    (hu : u ≤ c s) : ∃ r ≤ s, β r = T u := by
  obtain ⟨t, hts, ht⟩ := intermediate_value_Icc (zero_le : 0 ≤ s) W.clock.1.continuousOn
    (show u ∈ Icc (c 0) (c s) from ⟨by rw [W.clock.2.2.1]; exact zero_le, hu⟩)
  by_cases hI : ∃ a b, E a b ∧ t ∈ Ioo a b
  · obtain ⟨a, b, hab, hI⟩ := hI
    refine ⟨a, hI.1.le.trans hts.2, ?_⟩
    rw [W.at_start hab, ← (W.fiber hab).2 (Ioo_subset_Icc_self hI), ht]
  · exact ⟨t, hts.2, by rw [W.off t hI, ht]⟩

end CriticalFK.P466
