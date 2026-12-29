import CriticalFK.P435Far

/-! P435, second cut, part 12: the limit of the first piece on the left. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (Lst)
open MoT.S15B2 (On)
open MoT.S05M5 (Occ ob len_occ)
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P434 (LineOk Agree Marked)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The first entry of a cut gives the value of `rawFst`. -/
theorem lst_first {c : Curve} {s : Side} {V : HField} {e : CutData} (hL : Lst (V, c) s e) {p : Piece} (hp : On c s p) (hf : Fs c s p)
    {F : HField → ℝ≥0∞} (hF : ∀ a : ℝ, 0 < a → ∀ i : Occ e.out, F (dl a (ob e.out i)) = F (ob e.out i)) :
    rawFst F e.out = F (chg 2 hWin (localCoord p.F) V) ∧ ∃ i : Occ e.out, ∃ a : ℝ, 0 < a ∧ chg 2 hWin (localCoord p.F) V = dl a (ob e.out i) := by
  obtain ⟨i, hi⟩ := fam_index hL hp
  have hpi := hL.piece i i.2
  have ht := (MoT.S15B2.on_same hL.good hpi hp hi).1
  have h0 : ¬∃ m, (e.out m).isSome ∧ lab e.out m < lab e.out i := by
    rintro ⟨m, hm, hl⟩
    have := (hL.ord m i hm i.2).1 hl
    rw [ht] at this
    exact hf _ (hL.piece m hm) this
  obtain ⟨a, ha, -, -, -, -, h1⟩ := two_charts hL.good hp hpi hi.symm
  have h2 : chg 2 hWin (localCoord p.F) V = dl a (ob e.out i) := by rw [h1, fam_fld hL i]
  refine ⟨?_, i, a, ha, h2⟩
  unfold rawFst
  rw [tsum_occ e.out fun n hn => by rw [len_none hn, ite_self], tsum_eq_single i fun j hj => ?_, ite_eq_right h0, len_occ, h2, hF a ha i]
  rcases fam_ne hL hj with h | h
  · exact absurd ⟨j, j.2, h⟩ h0
  · exact ite_eq_left ⟨i, i.2, h⟩

/-- Two pockets with a common point have one domain. -/
theorem pocket_same {c : Curve} (hc : Good c) {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c) {x : Sph} (h1 : x ∈ onSphere p.dom)
    (h2 : x ∈ onSphere q.dom) : p.side = q.side ∧ onSphere p.dom = onSphere q.dom := by
  have k : ∀ {p : Pocket}, p.ofChord c → ∃ z, onSphere p.dom = connectedComponentIn (half \ c.trace) z := fun {p} hp => by
    obtain ⟨z, -, e⟩ := S12E1.pocket_comp hp
    exact ⟨z, e⟩
  have hU : onSphere p.dom = onSphere q.dom := by
    obtain ⟨z, e⟩ := k hp
    obtain ⟨w, e'⟩ := k hq
    rw [e] at h1 ⊢
    rw [e'] at h2 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  exact ⟨((S28C3.outer_pocket hq).1 (hU ▸ (S28C3.outer_pocket hp).2 rfl)).symm, hU⟩

/-- **The first piece on the left converges**, with its area. -/
theorem fst_tendsto {c : Curve} {D : ℕ → Curve} (h : LineOk c) (hD : ∀ n, Good (D n)) (ha : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (D n))
    {e : ℕ → ℝ} (hl : Tendsto e atTop (𝓝 0)) {k : HField} (A : Af k) (hz : ∀ᵐ z ∂ar k, pt z ∉ c.trace)
    {E : ℕ → CutData} {E₀ : CutData} (hE : ∀ n, Lst (chg 2 hWin (mo (e n)) k, D n) .left (E n)) (hE₀ : Lst (k, c) .left E₀) :
    ∃ g : HField, Af g ∧ (∃ i : Occ E₀.out, ∃ a : ℝ, 0 < a ∧ g = dl a (ob E₀.out i)) ∧ ∀ Θ, Ct Θ →
      rawFst (wr Θ) E₀.out = wr Θ g ∧ Tendsto (fun n => rawFst (wr Θ) (E n).out) atTop (𝓝 (wr Θ g)) := by
  have hav : avoid 4 = 0 := P289.avoid4
  obtain ⟨h1, ⟨A₁, ⟨q₁, hq₁, hs₁, -⟩, hA⟩, h2⟩ := h.geom.one .left (by rw [hav]; exact le_refl (0 : ℝ))
  -- a base point
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  have hx₁ := P434.dom_mem hq₁ hI
  obtain ⟨⟨z₀, hz₀, ez⟩, hn₀⟩ := Lib.N6_6Region.dom_in hq₁ hx₁
  rw [← ez] at hx₁ hn₀
  obtain ⟨q, hq⟩ := P434.exists_marked h.good hz₀ hn₀
  have hzq : pt z₀ ∈ onSphere q.dom := by obtain ⟨w, hw, -, e'⟩ := hq.2; rw [← e']; exact P434.dom_mem hq.1 hw
  have hs : q.side = .left := (pocket_same h.good hq.1 hq₁ hzq hx₁).1.trans hs₁
  obtain ⟨h3, h4, -⟩ := h2 q hq.1 hs
  have hrun : c.run q.last = pole := by rw [h4]; exact h.good.2.2.1
  -- the pieces which contain it
  have hex : ∀ᶠ n in atTop, ∃ p', Marked (D n) z₀ p' := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ‖z₀‖ < r := exists_gt _
    filter_upwards [ha r] with n hn
    exact P434.exists_marked (hD n) hz₀ fun hn' => hn₀ ((hn.trace_iff (mem_image_of_mem pt (mem_ball_zero_iff.2 hr))).2 hn')
  let P : ℕ → Pocket := fun n => if hn : ∃ p', Marked (D n) z₀ p' then hn.choose else q
  have hP : ∀ᶠ n in atTop, Marked (D n) z₀ (P n) := hex.mono fun n hn => by
    show Marked (D n) z₀ (if hn : ∃ p', Marked (D n) z₀ p' then hn.choose else q)
    rw [dite_eq_left hn]; exact hn.choose_spec
  have cf : ∀ {d : Curve} {p : Pocket}, Good d → p.ofChord d → Conf (localCoord p.chart) hWin hWin := fun hd hp => by
    obtain ⟨p', hp', -, e1⟩ := P289.piece_of_pocket hd hp
    rw [← e1]; exact (S13O.piece_fin (c := fun _ => _) hp').1
  have hPc : ∀ n, Conf (localCoord (P n).chart) hWin hWin := fun n => by
    by_cases hn : ∃ p', Marked (D n) z₀ p'
    · have e1 : P n = hn.choose := dite_eq_left hn
      rw [e1]; exact cf (hD n) hn.choose_spec.1
    · have e1 : P n = q := dite_eq_right hn
      rw [e1]; exact cf h.good hq.1
  obtain ⟨k1, k2⟩ := P434.left_tendsto h.good hD hq hs h3 h4 h1 ha hP
  have k3 : ∀ᶠ n in atTop, (P n).first = 0 := by
    obtain ⟨r, hr⟩ := P434.exists_size hq.1 hrun 2
    filter_upwards [ha r, hP] with n n1 n2
    have hT : P434.Two r 2 c (D n) z₀ q (P n) := ⟨h.good, hD n, hq, n2, hs, h3, h4, h1, by norm_num, hr, n1⟩
    exact (hD n).1 ⟨n2.1.1, n2.1.2.1.le.trans n2.1.2.2.1⟩ ⟨le_rfl, zero_le_one⟩ (hT.first_zero.trans (hD n).2.1.symm)
  -- pockets which begin at time 0 are first
  have k4 : ∀ {d : Curve} {p : Pocket}, Good d → p.ofChord d → p.side = .left → p.first = 0 → ∃ p', On d .left p' ∧ p'.F = p.chart ∧ Fs d .left p' :=
    fun {d p} hd hp hsp hfp => by
      obtain ⟨p', hp', e2, e1⟩ := P289.piece_of_pocket hd hp
      obtain ⟨p'', hp'', e3, e4, -⟩ := S13C1.pocket_piece_times hd hp
      rw [hsp] at hp' hp'' e4
      have hp' : On d .left p' := hp'
      have hp'' : On d .left p'' := hp''
      refine ⟨p', hp', e1, fun r hr hlt => ?_⟩
      rw [(MoT.S15B2.on_same hd hp' hp'' (e2.trans e3.symm)).1, e4, hfp] at hlt
      exact not_lt.2 (S13P1.mem_a hr _).1 hlt
  -- the readings
  have k5 : ∀ {d : Curve} {p : Pocket} {V : HField} {E : CutData}, Lst (V, d) .left E → Af V → p.ofChord d → p.side = .left → p.first = 0 →
      (∃ i : Occ E.out, ∃ a : ℝ, 0 < a ∧ chg 2 hWin (localCoord p.chart) V = dl a (ob E.out i)) ∧
      ∀ Θ, Ct Θ → rawFst (wr Θ) E.out = wr Θ (chg 2 hWin (localCoord p.chart) V) := fun {d p V E} hE hV hp hsp hfp => by
    obtain ⟨p', h5, h6, h7⟩ := k4 hE.good hp hsp hfp
    rw [← h6]
    exact ⟨(lst_first hE h5 h7 (F := fun _ => 0) fun _ _ _ => rfl).2, fun Θ T =>
      (lst_first hE h5 h7 fun a ha i => ((lst_fst hE hV T.meas).2.2 i).wr_dil T.meas ha).1⟩
  have hqc := cf h.good hq.1
  refine ⟨chg 2 hWin (localCoord q.chart) k, A.chart hqc, (k5 hE₀ A hq.1 hs h3).1, fun Θ T => ⟨(k5 hE₀ A hq.1 hs h3).2 Θ T, ?_⟩⟩
  have hdom : ∀ {d : Curve} {p : Pocket}, Good d → p.ofChord d → ∀ z, pt z ∈ onSphere p.dom ↔ z ∈ localCoord p.chart '' H := fun {d p} hd hp z => by
    obtain ⟨p', hp', e2, e1⟩ := P289.piece_of_pocket hd hp
    have h5 := S13P1.image_dom (show On d p.side p' from hp')
    change _ '' H = _ at h5
    rw [← e1, h5, e2]; rfl
  have k6 := wr_tendsto T (f := fun n => mo (e n) ∘ localCoord (P n).chart) (F := localCoord q.chart) (fun n => (mo_conf (e n)).comp (hPc n)) hqc
    (tlu_comp (f := fun n => mo (e n)) (F := id) continuousOn_id hqc.diff.continuousOn hqc.maps (mo_tlu hl) k2) A (by
      filter_upwards [hz, ar_pos k] with z hz1 hzH hzq'
      obtain ⟨q', hq'⟩ := P434.exists_marked h.good hzH hz1
      have hm : pt z ∈ onSphere q'.dom := by obtain ⟨w, hw, -, e'⟩ := hq'.2; rw [← e']; exact P434.dom_mem hq'.1 hw
      have hs' : q'.side = .right := by
        cases hc : q'.side
        · exfalso
          have h5 := (hA _ ⟨q', hq'.1, hc, rfl⟩).trans (hA _ ⟨q, hq.1, hs, rfl⟩).symm
          refine hzq' ((hdom h.good hq.1 z).1 ?_)
          obtain ⟨w, hw, e'⟩ := hm
          exact ⟨w, h5 ▸ hw, e'⟩
        · rfl
      have hop : IsOpen (localCoord q'.chart '' H) := (P87.source_inj (cf h.good hq'.1)).openI
      have hz2 := (hdom h.good hq'.1 z).1 hm
      filter_upwards [right_kept h hD ha hq'.1 hs', hP, k1, (mo_inv_lim hl hzH).eventually (hop.mem_nhds hz2)] with n ⟨p, n1, n2, n3⟩ n4 n5 n6
      rintro ⟨w, hw, e1⟩
      have hw' : localCoord (P n).chart w ∈ H := (hPc n).maps hw
      have e2 : mo (-(e n)) z = localCoord (P n).chart w := by rw [← e1]; exact mo_inv hw'
      rw [e2, ← n3] at n6
      have := (pocket_same (hD n) n1 n4.1 ((hdom (hD n) n1 _).2 n6) ((hdom (hD n) n4.1 _).2 ⟨w, hw, rfl⟩)).1
      rw [n2, n5] at this
      cases this)
  refine k6.congr' ?_
  filter_upwards [hP, k1, k3] with n n1 n2 n3
  rw [(k5 (hE n) (A.chart (mo_conf (e n))) n1.1 n2 n3).2 Θ T, chg_comp 2 (mo_conf _) (hPc n)]

end CriticalFK.P435
