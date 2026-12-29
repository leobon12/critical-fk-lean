import CriticalFK.P587Rows
import CriticalFK.I01StatementsActual11Code
import CriticalFK.I01StatementsAddressScales

/-! A retained sample has too large bins or an exact choice which occurs on it (pp.198--202). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ} {f : AddressFrame d}

/-- The main event of the plan of the exact choice. -/
theorem choice_event (h : Regime f) (z : FiniteBalancedSample) (hz : z.1 = f.perimeter)
    {o : WitnessObservation d} (hoz : o.main = labelPath z) {C c' α : ℝ} (hC : 0 < C)
    {w : TagTable d f.scales.J} {q : Fin (f.scales.J+1) → Fin d → ℤ}
    (hw : Witnessed f o C c' α w q) {δ : ℕ × ℕ × ℕ} {c : f.Code w} (y : f.Assignment w c)
    (hδ : AddressFrame.dims y = δ)
    (hrows : RowsHold o.main (AddressFrame.graphOf y))
    (hbase : f.baseTime w c = o.base)
    (hH : ∀ e, (AddressFrame.leavesOf y).time e ≤ f.horizon)
    (hforced : ∀ e k, y.forced e = some k → f.scales.P (w.link e).1 < moveSize o.main k.val) :
    prefixWord z f.horizon ∈ shiftedEvent (f.planOf w y hδ) f.offset (C+1) c' := by
  have hoff : f.offset = (z.1 : ℝ) - 1 := by unfold AddressFrame.offset; rw [hz]
  refine ⟨fun e => ?_, fun i => ?_, fun i => ?_⟩
  · have := (hrows e).1
    rw [hoz] at this
    rw [hoff]
    change |endHeight ((z.1 : ℝ)-1) (prefixWord z f.horizon)
        ((AddressFrame.leavesOf y).time ((AddressFrame.graphOf y).row e).source)
        ((AddressFrame.graphOf y).row e).sourceCoord -
      endHeight ((z.1 : ℝ)-1) (prefixWord z f.horizon)
        ((AddressFrame.leavesOf y).time ((AddressFrame.graphOf y).row e).target)
        ((AddressFrame.graphOf y).row e).targetCoord| ≤ _
    rw [endHeight_eq z _ _ (hH _), endHeight_eq z _ _ (hH _)]
    exact this
  · rw [passes_iff]
    refine choice_tests h hC hw (prefixWord z f.horizon)
      (fun a => if a = 1 then (z.1 : ℝ) - 1 else 0) (fun t ht a => ?_)
      (AddressFrame.graphOf y) hrows rfl (fun a => ?_) _ _ ?_ _ (Option.some_get _).symm
    · rw [hoz]; exact labelPath_eq z _ t ht a
    · exact (leaves_base y a).trans (congrFun hbase a)
    · exact Nat.lt_succ_iff.1 (Fin.isLt _)
  · obtain ⟨k,hk⟩ : ∃ k, k = (f.planOf w y hδ).forcedTime i := ⟨_,rfl⟩
    have hki : k ∈ y.indices := by rw [hk]; exact (y.indices.equivFin.symm _).2
    obtain ⟨e0,he0⟩ := (Finset.mem_filter.1 hki).2
    have hne : {j | ∃ e ∈ y.group k, j = (w.link e).1.val}.Nonempty :=
      ⟨_, e0, Finset.mem_filter.2 ⟨Finset.mem_univ _,he0⟩, rfl⟩
    obtain ⟨e,he,hj⟩ := Nat.sInf_mem hne
    have h1 := hforced e k (Finset.mem_filter.1 he).2
    rw [hoz, moveSize_eq z _ (Int.natCast_nonneg _), Int.toNat_natCast, ← hj] at h1
    change f.scales.P (sInf {j | ∃ e ∈ y.group ((f.planOf w y hδ).forcedTime i),
      j = (w.link e).1.val}) < |((z.increment ((f.planOf w y hδ).forcedTime i)).2 : ℝ)|
    rw [← hk]; exact h1

/-- All charges of the selected singletons are true auxiliary tests. -/
theorem choice_charges {o : WitnessObservation d} {C c' α : ℝ}
    {w : TagTable d f.scales.J} {q : Fin (f.scales.J+1) → Fin d → ℤ}
    (hw : Witnessed f o C c' α w q) (D : EqualityData (d+w.links) w.links) :
    ∀ y ∈ AddressFrame.chargesOf (f := f) D,
      AuxiliaryTest o f.scales f.L C c' α y.base y.probe y.level y.tag := by
  intro y hy
  unfold AddressFrame.chargesOf at hy
  obtain ⟨z,-,hz⟩ := List.mem_filterMap.1 hy
  split_ifs at hz with hs
  · obtain ⟨u,hu,hz⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨⟨h1,h2,h3⟩,-⟩ := charged_some D hu
    have h4 := hw u.1 h1 h2 u.2
    rcases htag : w u.1 u.2 with _ | ⟨b,b'⟩ | ⟨b,b'⟩ | ⟨b,g⟩ | _
    · rw [htag] at hz; simp at hz
    · rw [htag] at hz; simp at hz
    · rw [htag] at hz; simp at hz
    · rw [htag] at hz h4
      obtain rfl := Option.some.inj hz
      exact (h4 _ h3).2
    · rw [htag] at hz; simp at hz

/-- The deterministic extraction for one frame. -/
theorem extraction (h : Regime f) (x : HelperSample × (Fin d → ℤ))
    (o : HelperSample × (Fin d → ℤ) → WitnessObservation d) (hz : x.1.main.1 = f.perimeter)
    (hoz : (o x).main = labelPath x.1.main) (hob : (o x).base = x.2) {C c' α : ℝ} (hC : 0 < C)
    (hr : f.Retained (o x) C c' α) :
    x ∈ f.overflowEvent ∨ ∃ w, f.Proper w ∧ ∃ δ, ∃ q ∈ (f.family w δ).keep 0, ∃ i,
      x ∈ f.chargedEvent w o C c' α (C+1) c' δ q i := by
  obtain ⟨hcand,w,q,hp,hw',hex⟩ := hr
  have hw : Witnessed f (o x) C c' α w q := fun i h1 h2 => (hw' i h1 h2).1
  obtain ⟨c,hkeep,hbase,hc⟩ := exists_choice h w (o x).base q (o x).main hcand
    fun e => (link_near hp hw e).1
  rcases hc with hover | ⟨y,hval,hl,hbin,hforced,hrep⟩
  · left
    exact ⟨w,hp,c,hkeep,hbase.trans hob,by rw [← hoz]; exact hover⟩
  right
  obtain ⟨hrows,hfar⟩ := choice_rows h hp hw y hl hbin hrep
  have hmem : y ∈ f.admissible w (AddressFrame.dims y) c := by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,hval⟩,rfl,?_,hfar⟩
    rw [hl]; exact hex
  have hH : ∀ e, (AddressFrame.leavesOf y).time e ≤ f.horizon := by
    refine fun e => Fin.addCases (fun a => ?_) (fun a => ?_) e
    · rw [leaves_base]; exact (hval.2.2.2.1 a).2
    · rw [leaves_link]; exact (hval.2.2.2.2.1 a).2
  have key : ∀ u : {u // u ∈ f.admissible w (AddressFrame.dims y) c}, u.1 = y →
      prefixWord x.1.main f.horizon ∈ shiftedEvent (f.planOf w u.1
        (Finset.mem_filter.mp u.2).2.1) f.offset (C+1) c' := by
    rintro ⟨u,hu⟩ hy
    have hy : u = y := hy
    subst hy
    exact choice_event h x.1.main hz hoz hC hw u _ hrows hbase hH hforced
  have hck : c ∈ (f.family w (AddressFrame.dims y)).keep 0 := by
    change c ∈ Finset.univ.filter (f.Keep w)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hkeep⟩
  refine ⟨w,hp,AddressFrame.dims y,c,hck,
    (f.admissible w (AddressFrame.dims y) c).equivFin ⟨y,hmem⟩,hbase.trans hob,?_,?_,?_⟩
  · exact key _ (by rw [Equiv.symm_apply_apply])
  · exact choice_charges hw _
  · exact fun j h1 h2 => (hw' j h1 h2).2

/-- The numerical facts hold for all large sizes. -/
theorem regime_eventually (hb : AddressScaleBounds) (c : S20.ScaleParameters)
    (hR : 64 ≤ c.shellRatio) (s : ℕ → S20.LargeParameters) (hs : S20.AdmissibleSequence c s) :
    ∀ᶠ n in atTop, ∀ (interval K h φ : ℕ) (U tolerance base slope η : ℝ), φ < K →
      U ∈ Set.Ico 0 (s n).T →
      Regime (addressFrame c (s n) interval K h φ U tolerance base slope η) := by
  obtain ⟨a,b,ha,-,hbd⟩ := hb c s hs c.shellRatio (by omega)
  have h1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ (s n).pStar ^ a :=
    ((tendsto_rpow_atTop ha).comp hs.2.1).eventually_ge_atTop 1
  filter_upwards [hbd 1, h1] with n hn h1 interval K h φ U tolerance base slope η hφ hU
  have hTpos : (0 : ℝ) < (s n).T := lt_of_le_of_lt hU.1 hU.2
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  have hR1 : (1 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 1 < c.shellRatio)
  have hg : 0 < Real.log c.shellRatio := Real.log_pos hR1
  refine ⟨hR,rfl,(Nat.cast_pos (α := ℝ)).1 hTpos,Nat.succ_le_of_lt (Nat.zero_lt_of_lt hφ),hU,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  · -- the last box holds at most `2R+1` grid points
    set W := (s n).T * Real.exp (-(c.exponents.b * (s n).N)) with hW
    have hW0 : 0 < W := by positivity
    have hsp : W ≤ 2 * (S19.gridSpacing (s n).T c.exponents.b (s n).N : ℝ) := by
      have h3 : (1 : ℝ) ≤ S19.gridSpacing (s n).T c.exponents.b (s n).N := by
        exact_mod_cast le_max_left _ _
      have h4 : (⌊W⌋₊ : ℝ) ≤ S19.gridSpacing (s n).T c.exponents.b (s n).N := by
        exact_mod_cast le_max_right _ _
      have := Nat.lt_floor_add_one W
      linarith
    have hJ : Real.exp (c.exponents.b * (s n).N) ≤
        (c.shellRatio : ℝ) ^ ((S20.shellScales c (s n)).J + 1) := by
      have h3 : c.exponents.b * (s n).N / Real.log c.shellRatio <
          (S20.shellScales c (s n)).J + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hg] at h3
      rw [← Real.exp_log (pow_pos hR0 _), Real.log_pow]
      push_cast
      exact Real.exp_le_exp.2 h3.le
    have h5 : (S20.shellScales c (s n)).r (S20.shellScales c (s n)).J ≤ c.shellRatio * W := by
      unfold Scales.r
      change (s n).T / (c.shellRatio : ℝ) ^ (S20.shellScales c (s n)).J ≤ _
      rw [div_le_iff₀ (by positivity), hW, Real.exp_neg]
      have : (1 : ℝ) ≤ (Real.exp (c.exponents.b * (s n).N))⁻¹ *
          (c.shellRatio : ℝ) ^ ((S20.shellScales c (s n)).J + 1) := by
        rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]; exact hJ
      calc (s n).T = (s n).T * 1 := (mul_one _).symm
        _ ≤ (s n).T * ((Real.exp (c.exponents.b * (s n).N))⁻¹ *
          (c.shellRatio : ℝ) ^ ((S20.shellScales c (s n)).J + 1)) :=
            mul_le_mul_of_nonneg_left this hTpos.le
        _ = _ := by rw [pow_succ]; ring
    change (S20.shellScales c (s n)).r (S20.shellScales c (s n)).J ≤
      (2*(c.shellRatio : ℝ)+1) * (S19.gridSpacing (s n).T c.exponents.b (s n).N : ℝ)
    have h6 : (0 : ℝ) ≤ S19.gridSpacing (s n).T c.exponents.b (s n).N := Nat.cast_nonneg _
    nlinarith
  · intro t ht
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h3,h4,-⟩ := Finset.mem_filter.1 hm
    refine ⟨?_,Int.natCast_nonneg _,?_⟩
    · exact Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h4)
    · have := Finset.mem_range.1 h3
      exact Int.ofNat_le.2 (by change m ≤ F14.segmentBudget (s n).p; omega)
  · intro j hj
    have := hn j hj
    exact ⟨h1.trans this.1,this.2.2.2⟩

theorem CodeExtraction_actual_of (hb : CriticalFK.I01.AddressScaleBounds) :
    CriticalFK.I01.CodeExtraction_actual := by
  intro C c₀ hC hc₀
  refine ⟨C+1,c₀,by linarith,hc₀,?_⟩
  intro ξ e B Cb aPlus bMinus _ _ _ _ _ _ d _
  refine ⟨64,le_rfl,fun R hR => ?_⟩
  intro c tolerance base slope _ h s K η α hs _ _ _
  filter_upwards [regime_eventually hb c hR s hs] with n hn
  intro interval φ hφ U hU x hx hp
  exact extraction (hn interval (K n) h φ U tolerance base slope (η n) hφ hU) x
    (actualWitness c (s n)) hp rfl rfl hC hx

end CriticalFK.P587
