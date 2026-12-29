import CriticalFK.P1801Plain
import CriticalFK.P1801Direct

/-! P1801: `Plain` and `Roles` for a stable code (`plain_ae`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1801
open I01 S08 P866 P1649
open P965 (allEnds endOf sideLen)
open P1800 (labels allLabels rowAt row labels_mem rows_same port_mem Wide wide_out wide_in)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i y v b : ℕ} {n : S12.Address}

/-- The right port of each terminal at `.start` whose disk is not fresh shows two labels, in every realization. -/
def Two (c : FiniteChartCode) : Prop := ∀ (i : ℕ) (n : S12.Address), (P865.reqs c)[i]? = some (.terminal n .start) → ∀ x P m, c.Realized x P m → P866.freshAt x n ≠ some true →
  ∃ u ∈ labels x P c.key.requests m (i, false, 1), ∃ w ∈ labels x P c.key.requests m (i, false, 1), u ≠ w

/-- One sample is enough. -/
theorem two_of (hS : Steady c) (hx : c.Realized x P m) (h : ∀ (i : ℕ) (n : S12.Address), (P865.reqs c)[i]? = some (.terminal n .start) → P866.freshAt x n ≠ some true →
    Alive x n ∧ 0 < sideLen x n 0 .right) : Two c := by
  intro i n hi x' P' m' hx' hf'
  have hK : Known c n := ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩
  have hf : P866.freshAt x n ≠ some true := by rw [(hS.1 _ _ _ _ _ _ hx hx').fresh n hK]; exact hf'
  obtain ⟨H, hl⟩ := h i n hi hf
  have hq : (i, false, 1) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 hi).1 false (.inr rfl)
  obtain ⟨d, hd⟩ := H.1
  have hz := P874.requestState_zero hd
  have e := stop_ports (x := x) (P := P) (m := m) hi 1 hz
  rw [ite_eq_right (fun h => hf (by
    have := h.2
    rw [hd] at this
    simpa [P866.freshAt, hd] using this))] at e
  change _ = sideLabels (P874.start x d).frame .right at e
  have hv := (H.valid hz).2.1
  rw [sideLen_eq hz] at hl
  set f := (P874.start x d).frame
  have hl : f.right ≠ [] := by rintro h0; rw [show f.sideList .right = f.right from rfl, h0] at hl; simp at hl
  obtain ⟨w, l, hw⟩ := List.exists_cons_of_ne_nil hl
  have e1 : labels x P c.key.requests m (i, false, 1) = f.active :: f.right.reverse := by
    unfold labels; rw [e]; simp [sideLabels, SlotFrame.sideList]
  have hne : w ≠ f.active := active_side hv (s := .right) (h := 0) (by rw [show f.sideList .right = f.right from rfl, hw]; rfl)
  have h1 : Wide (rowAt x P c.key.requests m (i, false, 1)) := wide_in (labels_mem hq) (y := f.active) (z := w) (by rw [e1]; rfl) (by rw [e1, hw]; simp [List.getLast?_cons]) hne
  rw [rows_same hx hx' hq] at h1
  obtain ⟨y, z, g1, g2, g3⟩ := wide_out (labels_mem hq) h1
  exact ⟨z, g2, y, List.mem_of_mem_head? g1, g3⟩

theorem cut_ex (hN : P1629.Normal c) (hx : c.Realized x P m) : ∃ pair, embeddedCut (markedLoop x) = some pair := by
  obtain ⟨d, hd, -⟩ := P1800.blue_live hN.form hx
  exact P865.cut_of hd

/-- **Every label once.** -/
theorem onceAll_of (hN : P1629.Normal c) (h2 : Two c) (hx : c.Realized x P m) : OnceAll c x P m where
  other := fun _ hq => other_nil hq
  sorted := by
    rintro ⟨i, o, k⟩ - (rfl : o = true)
    exact (out_shape i k).sorted
  nodup := by
    rintro ⟨i, o, k⟩ hq
    obtain ⟨hi, hk⟩ := port_shape hq
    cases o with
    | true => exact nodup_of (out_shape i k).sorted (P1793.source_once hx (cut_ex hN hx) i hk)
    | false =>
      obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
      by_cases h0 : ∃ a, r = .terminal a .start
      · obtain ⟨a, rfl⟩ := h0
        exact start_once hx hr hk (h2 i a hr x P m hx)
      · exact moving_once hx hr (fun a h => h0 ⟨a, h⟩) hk

theorem head_pos (hx : c.Realized x P m) (H : OnceAll c x P m) {i k : ℕ} (hq : (i, false, k) ∈ prts c) {u} (hu : (chartInterface x P c.key.requests m (i, false, k)).head? = some u) : u.2 = 0 := by
  obtain ⟨hi, hk⟩ := port_shape hq
  obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  have hm := List.mem_of_mem_head? hu
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    exact P1802.bridge_zero hr (show (u.1, u.2) ∈ _ from hm)
  · have h1 := P1802.head_zero hx.1 hr (fun a ε h => hb ⟨a, ε, h⟩) (k := k) (v := u.1) (by rw [hu]; rfl)
    exact congrArg Prod.snd (once (H.nodup _ hq) hm h1 rfl)

theorem ports_mem {s t : BoundaryPort} (hp : Ports s t) (h1 : s.1 < (P865.reqs c).length) (h2 : t.1 < (P865.reqs c).length) : s ∈ prts c ∧ t ∈ prts c := by
  obtain ⟨i, o, k⟩ := s
  obtain ⟨i', o', k'⟩ := t
  exact ⟨port_mem h1 o hp.source_kind, port_mem h2 o' hp.consumer_kind⟩

theorem plain_of (hN : P1629.Normal c) (h2 : Two c) : Plain c := by
  intro s t hp x P m hx
  have H := onceAll_of hN h2 hx
  have nd : ∀ q, ((chartInterface x P c.key.requests m q).map Prod.fst).Nodup := fun q => by
    by_cases hq : q ∈ prts c
    · exact H.nodup q hq
    · rw [other_nil hq]; simp
  refine ⟨?_, nd s, nd t, fun u hu => ?_⟩
  · obtain ⟨i, o, k⟩ := s
    obtain rfl : o = true := hp.source
    exact (out_shape i k).sorted
  · obtain ⟨i, o, k⟩ := t
    obtain rfl : o = false := hp.consumer
    have ht : (i, false, k) ∈ prts c := by
      by_contra h; rw [other_nil h] at hu; cases hu
    exact head_pos hx H ht hu

/-- A slot at the position 0 is an end. -/
theorem zero_end (hx : c.Realized x P m) (H : OnceAll c x P m) {i k : ℕ} (hq : (i, false, k) ∈ prts c) (hv : (v, 0) ∈ chartInterface x P c.key.requests m (i, false, k)) :
    ∃ l, endOf (labels x P c.key.requests m (i, false, k)) l = some v := by
  obtain ⟨hi, hk⟩ := port_shape hq
  obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    have hV := (P865.fine_of hx.1).valid i _ hr
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hr rfl hV
    have A : Alive x a := P1793.alive_step k3
    obtain ⟨e', σ, j, hev, hs, -, -⟩ := P865.bridge_kind hV
    obtain rfl : e' = e := by simpa using hev.symm.trans k5
    obtain ⟨d, hd⟩ := A.1
    obtain ⟨g1, -, -, g4⟩ := P1647.bridge_eats hd A.2 k2 k3 hs
    set E := e'.after.disk.boundary ++ e'.child.boundary
    have e1 : (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).inputs = (z.freshSides E).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [P865.request_eq, k4, k5]; rfl
    have e2 : labels x P c.key.requests m (i, false, k) = ((sideLabels z.frame (P1793.sd k)).filter fun a => a.1 ∉ E).map Prod.fst := by
      unfold labels
      rw [P1647.interface_eq x P hr]
      simp only [Bool.false_eq_true, ite_false, e1]
      rcases hk with rfl | rfl <;> (change (List.map _ (List.filter _ _)).map Prod.fst = _; rw [List.map_map]; rfl)
    have e3 : labels x P c.key.requests m (i, false, k) = z.frame.active :: ((z.frame.sideList (P1793.sd k)).reverse.filter (· ∉ E)) := by
      rw [e2]
      have : (sideLabels z.frame (P1793.sd k)).map Prod.fst = z.frame.active :: (z.frame.sideList (P1793.sd k)).reverse := by simp [sideLabels]
      rw [show ((sideLabels z.frame (P1793.sd k)).filter fun a => a.1 ∉ E).map Prod.fst = ((sideLabels z.frame (P1793.sd k)).map Prod.fst).filter (· ∉ E) by
        rw [List.filter_map]; rfl, this, List.filter_cons_of_pos (by simpa using g1)]
    have hm : v ∈ labels x P c.key.requests m (i, false, k) := List.mem_map.2 ⟨_, hv, rfl⟩
    have hn := H.nodup _ hq
    rw [e3] at hm hn ⊢
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨false, rfl⟩
    -- one paired slot
    have one : ∀ w ∈ (z.frame.sideList (P1793.sd k)).reverse.filter (· ∉ E), w = v := by
      have key : ∀ w ∈ (z.frame.sideList (P1793.sd k)).reverse.filter (· ∉ E), (z.frame.sideList (P1793.sd k))[(e'.after.frame.sideList σ).length + 1]? = some w := by
        intro w hw
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
        obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h1)
        obtain ⟨-, h3⟩ := (g4 _ g w hg).1 (by simpa using h2)
        rw [← h3]; exact hg
      intro w hw
      exact Option.some.inj ((key w hw).symm.trans (key v hm))
    refine ⟨true, ?_⟩
    change List.getLast? (_ :: _) = _
    have hne := List.ne_nil_of_mem hm
    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hne]
    exact congrArg some (one _ (List.getLast_mem hne))
  · refine ⟨false, ?_⟩
    have := P1802.zero_head hr (fun a ε h => hb ⟨a, ε, h⟩) hv
    change (List.map _ _).head? = _
    rw [List.head?_map]; exact this

/-- The first position of a source is the first label. -/
theorem first_end {i k : ℕ} (hv : (v, 0) ∈ chartInterface x P c.key.requests m (i, true, k)) : endOf (labels x P c.key.requests m (i, true, k)) false = some v := by
  obtain ⟨l, p, e⟩ := out_shape (c := c) (x := x) (P := P) (m := m) i k
  change (List.map _ _).head? = _
  rw [List.head?_map]
  rw [e] at hv ⊢; exact P1802.zip_head hv

theorem roles_of (hN : P1629.Normal c) (h2 : Two c) : Roles c := by
  intro s t hp x P m x' P' m' hx hx' y hy h0
  have H := onceAll_of hN h2 hx
  have H' := onceAll_of hN h2 hx'
  obtain ⟨h3, h4, h5⟩ := mem_comm.1 hy
  obtain ⟨i, o, k⟩ := s
  obtain ⟨i', o', k'⟩ := t
  obtain rfl : o = true := hp.source
  obtain rfl : o' = false := hp.consumer
  obtain ⟨⟨v, a⟩, ⟨w, b⟩⟩ := y
  obtain rfl : w = v := h5
  dsimp only at h3 h4 h0 ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h3) (port_lt h4)
  have hend : w ∈ ends c x P m := by
    rcases h0 with rfl | rfl
    · obtain ⟨l, hl⟩ := zero_end hx H ht h4
      exact (ends_mem ht hl).1
    · exact (ends_mem hs (first_end h3)).1
  obtain ⟨w', hw⟩ := match_ex hx hx' hs hend
  obtain ⟨⟨_, a'⟩, g1, rfl⟩ := List.mem_map.1 (match_mem hx hx' hs hw (List.mem_map.2 ⟨_, h3, rfl⟩))
  obtain ⟨⟨_, b'⟩, g2, g3⟩ := List.mem_map.1 (match_mem hx hx' ht hw (List.mem_map.2 ⟨_, h4, rfl⟩))
  dsimp only at g3 hw
  subst g3
  exact ⟨((_, a'), (_, b')), mem_comm.2 ⟨g1, g2, rfl⟩, match_near hx hx' H H' hs rfl hw h3 g1⟩

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The two sides of a present caller are long at the start. -/
theorem start_long {h : ℕ} (G : P1338.Good p ω h m) (hn : P1645.Here p ω n) (s : F14.Side) : ∀ᶠ j in atTop, 0 < sideLen (p.finite j ω) n 0 s := by
  have h1 := (G.low_zero hn (.start : P965.IsCut h n .start) .start s).cases
  simp only [P1680.start_side] at h1
  rcases h1 with h1 | h1 | h1
  · exact (G.no_one hn (s := s) (f := 1) (.inl rfl) (.const 0) ⟨0, h1.mono fun j hj => by dsimp only; rw [hj]; rfl⟩).elim
  · exact (h1 1).mono fun j hj => by omega
  · obtain ⟨j, hj⟩ := (h1 1).exists; omega

/-- Good samples of a stable code. -/
theorem nice_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) →
      P1338.Good p ω c.key.requests m ∧ ∀ᶠ j in atTop, P1684.Nice c (p.finite j ω) (p.scale j) m := by
  have pr := (P1629.extr_of hp hm).prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hty := P1514.typical_ae hT hF hp hm
  have hty' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hty
  refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) →
    P1338.Good p z.1 c.key.requests z.2 ∧ ∀ᶠ j in atTop, P1684.Nice c (p.finite j z.1) (p.scale j) z.2) ?_
  filter_upwards [hty', P1160.quiet_ae mt (hty.mono fun ω h => h.2), ae_all_iff.2 fun h => P1338.good_ae hT hF hp hm h] with z a1 a2 a3 c hR
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  refine ⟨a3 c.key.requests (hR.mono fun j hj => hj.1), ?_⟩
  filter_upwards [hR, P1514.sit_ev H, P1683.clean_ev H] with j k1 k2 k3 using P1684.nice_of k1 k2 k3

/-- **The right ports are wide.** -/
theorem two_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : OnStable fun c => Steady c → Two c := by
  intro Ω _ p hp hm
  filter_upwards [nice_ae hT hF hp hm] with ω h1
  filter_upwards [h1] with m h2 c hc hS
  obtain ⟨G, N⟩ := h2 c hc
  have key : ∀ᶠ j in atTop, ∀ i < (P865.reqs c).length, ∀ n, (P865.reqs c)[i]? = some (.terminal n .start) → 0 < sideLen (p.finite j ω) n 0 .right := by
    refine (finite_Iio _).eventually_all.2 fun i hi => ?_
    by_cases h : ∃ n, (P865.reqs c)[i]? = some (.terminal n .start)
    · obtain ⟨n, hn⟩ := h
      have hH : P1645.Here p ω n := by
        filter_upwards [hc] with j hj
        obtain ⟨d, hd, -⟩ := (P865.adm_of hj.1).darts hn
        exact ⟨d, hd⟩
      filter_upwards [start_long G hH .right] with j hj n' hn'
      cases hn.symm.trans hn'; exact hj
    · exact .of_forall fun j n hn => (h ⟨n, hn⟩).elim
  obtain ⟨j, k1, k2, k3⟩ := (hc.and (N.and key)).exists
  refine two_of hS k1 fun i n hi _ => ⟨?_, k3 i (List.getElem?_eq_some_iff.1 hi).1 n hi⟩
  obtain ⟨d, hd, hl⟩ := P1684.trace_pos k2 (P1514.named_of_occurs (P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  exact ⟨⟨d, hd⟩, hl⟩

/-- **Every label once, and the ends pass over**, for a stable code. -/
theorem plain_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) :
    OnStable fun c => P1629.Normal c → Steady c → Plain c ∧ Roles c ∧ ∀ x P m, c.Realized x P m → OnceAll c x P m := by
  intro Ω _ p hp hm
  filter_upwards [two_ae hT hF Ω p hp hm] with ω h1
  filter_upwards [h1] with m h2 c hc hN hS
  exact ⟨plain_of hN (h2 c hc hS), roles_of hN (h2 c hc hS), fun x P m hx => onceAll_of hN (h2 c hc hS) hx⟩
end limit

end CriticalFK.P1801
#print axioms CriticalFK.P1801.plain_ae
