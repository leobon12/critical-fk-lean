import CriticalFK.P587Runs

/-! The cost of the charges of one run, given its history. -/
noncomputable section
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open I01 F14 S19 S21 P574

variable {d : ℕ} {s : Scales} {t : Fin d → ℤ} {L C c α M A : ℝ} {p₀ n : ℕ}
  {Y : Finset (AuxiliaryCharge d)}

/-- The data of one charge of run `n`. -/
lemma charge_data {x : HelperSample} (hx : x ∈ runEvent s t L C c α Y n) {y : AuxiliaryCharge d}
    (hy : y ∈ Y) (hn : runIndex s t x y = n) :
    ∃ sl q pos, Reads x t (s.r y.probe) y.base y.tag sl q pos ∧
      child x t (s.r y.probe) y.base y.tag = n/(2*d) ∧ y.tag.path.val = n%(2*d) := by
  obtain ⟨sl,q,pos,h⟩ := reads_of_available (test_margin (hx y hy hn).1).1
  exact ⟨sl,q,pos,h,index_split h.path hn⟩

theorem charged_facts (hP : Plan s t L C c α M A p₀ Y) {x : HelperSample}
    (hx : x ∈ runEvent s t L C c α Y n) :
    Charged s C c L M A (Y.filter fun y => runIndex s t x y = n)
      (fun y => (reading s t x y).placement) := by
  have hm : ∀ {y}, y ∈ Y.filter (fun y => runIndex s t x y = n) → y ∈ Y ∧ runIndex s t x y = n :=
    fun hy => Finset.mem_filter.1 hy
  have hD : ∀ y ∈ Y, 0 ≤ c * Real.exp (2*L) * s.P y.probe := fun y hy =>
    ((hP.posA _ (hP.level y hy).1).trans (hP.near y hy)).le
  -- two different charges of one level
  have hpair : ∀ y ∈ Y, runIndex s t x y = n → ∀ y' ∈ Y, runIndex s t x y' = n → y ≠ y' →
      y.level = y'.level →
      (∀ a, c * Real.exp (2*L) * s.P y.probe ≤
        |dep (reading s t x y).placement a - dep (reading s t x y').placement a|) ∧
      ∀ ε, 2*ε < c * Real.exp (2*L) * s.P y.probe →
        ¬ (|(reading s t x y).placement.originOffset| ≤ ε ∧
          |(reading s t x y').placement.originOffset| ≤ ε) := by
    intro y hy hn y' hy' hn' hne hl
    obtain ⟨sl,q,pos,h1,h2,h3⟩ := charge_data hx hy hn
    obtain ⟨sl',q',pos',h1',h2',h3'⟩ := charge_data hx hy' hn'
    have hpr := hP.probe y hy y' hy' hl
    have hqq : q' = q := by
      have e1 := h1.run; have e2 := h1'.run
      rw [h2, h3] at e1; rw [h2', h3'] at e2
      exact Option.some.inj (e2.symm.trans e1)
    subst hqq
    obtain ⟨d1,⟨d2,d3⟩,d4,d5,d6,d7⟩ := run_data h1
    obtain ⟨d1',⟨d2',d3'⟩,d4',d5',d6',d7'⟩ := run_data h1'
    have hsep := (hx y hy hn).2 y' hy' hn' hpr (hP.base y hy y' hy' hne hl)
      (d7.trans ((h2.trans h2'.symm).trans d7'.symm))
    have m1 := (test_margin (hx y hy hn).1).2.1
    have m2 := (test_margin (hx y' hy' hn').1).2.1
    unfold reading at hsep
    rw [d5, d5', d6] at hsep
    change _ < (taggedHelper x t (s.r y.probe) y.base y.tag).placement.rightMargin at m1
    change _ < (taggedHelper x t (s.r y'.probe) y'.base y'.tag).placement.rightMargin at m2
    rw [d1] at m1
    rw [d1'] at m2
    have p1 := h1.place
    have p2 := h1'.place
    have hr := run_some h1.run
    have hF : (helperPolygons x t (child x t (s.r y.probe) y.base y.tag) y.tag.path.val).polygon
        q'.key = some q'.filling := hr.1
    rw [h2', h3'] at p2 m2
    rw [h2, h3] at p1 hF m1
    rw [h2] at hsep
    have hG : Good (n%(2*d)) (helperPolygons x t (n/(2*d)) (n%(2*d))) := good_before _ _ _ _
    have hb1 : pos < q'.filling.1 := by
      obtain ⟨F,g1,g2⟩ := hG.bound _ _ p1
      dsimp only at g1 g2
      rw [hF] at g1; rw [Option.some.inj g1]; exact g2
    have hb2 : pos' < q'.filling.1 := by
      obtain ⟨F,g1,g2⟩ := hG.bound _ _ p2
      dsimp only at g1 g2
      rw [hF] at g1; rw [Option.some.inj g1]; exact g2
    have hb3 : q'.slot < q'.filling.1 := by
      obtain ⟨sl₀,-,p0⟩ := run_from h1.run
      have p0' : (helperPolygons x t (child x t (s.r y.probe) y.base y.tag) y.tag.path.val).place
        sl₀ = some (q'.key,q'.slot) := p0
      rw [h2, h3] at p0'
      obtain ⟨F,g1,g2⟩ := hG.bound _ _ p0'
      dsimp only at g1 g2
      rw [hF] at g1; rw [Option.some.inj g1]; exact g2
    have hsep' : c * Real.exp (2*L) * s.P y.probe ≤ min |(sl':ℝ)-sl|
        (((x.trace.fillingAt (n/(2*d))).1:ℝ) - |(sl':ℝ)-sl|) := by
      rw [abs_sub_comm (sl':ℝ)]; exact hsep
    have hda := depths_apart hb1 hb2 hb3 (D := c * Real.exp (2*L) * s.P y.probe) fun u hu =>
      ⟨no_shift hG _ hF p1 p2 m1 hsep u hu,
        no_shift hG _ hF p2 p1 (by rw [hpr]; exact m2) hsep' u hu⟩
    refine ⟨fun a => ?_, fun ε hε hc => hda.2 ε hε ⟨d4 ε hc.1,d4' ε hc.2⟩⟩
    unfold reading
    fin_cases a
    · change _ ≤ |dep _ 0 - dep _ 0|; rw [d2, d2']; exact hda.1.1
    · change _ ≤ |dep _ 1 - dep _ 1|; rw [d3, d3']; exact hda.1.2
  refine ⟨fun y hy => hP.level y (hm hy).1,fun y hy hk =>
      (test_margin (hx y (hm hy).1 (hm hy).2).1).2.2.1 hk,?_,?_,?_,fun y hy => (hP.near y (hm hy).1).le,
    fun y hy => hP.thin y (hm hy).1,hP.wide,hP.anti,hP.radius,hP.pos⟩
  · intro y hy y' hy' hs
    obtain ⟨sl,q,pos,h1,h2,h3⟩ := charge_data hx (hm hy).1 (hm hy).2
    obtain ⟨sl',q',pos',h1',h2',h3'⟩ := charge_data hx (hm hy').1 (hm hy').2
    have hqq : q' = q := by
      have e1 := h1.run; have e2 := h1'.run
      rw [h2, h3] at e1; rw [h2', h3'] at e2
      exact Option.some.inj (e2.symm.trans e1)
    subst hqq
    have hbase : y.base = y'.base := Fin.ext (by rw [← h1.seed, ← h1'.seed, hs])
    have hcoord : tagCoord y.tag = tagCoord y'.tag := by unfold tagCoord; rw [hs]
    have hsl : sl = sl' := by
      have e1 := h1.slot; have e2 := h1'.slot
      rw [h2, hbase, hcoord] at e1; rw [h2'] at e2
      exact Option.some.inj (e1.symm.trans e2)
    have hpos : pos = pos' := by
      have e1 := h1.place; have e2 := h1'.place
      rw [h2, h3, hsl] at e1; rw [h2', h3'] at e2
      exact congrArg Prod.snd (Option.some.inj (e1.symm.trans e2))
    obtain ⟨-,⟨d2,d3⟩,-⟩ := run_data h1
    obtain ⟨-,⟨d2',d3'⟩,-⟩ := run_data h1'
    funext a
    unfold reading
    fin_cases a
    · change dep _ 0 = dep _ 0; rw [d2, d2', hpos]
    · change dep _ 1 = dep _ 1; rw [d3, d3', hpos]
  · intro y hy y' hy' hne hl _ _ a
    exact lt_of_lt_of_le (hP.near y (hm hy).1)
      ((hpair y (hm hy).1 (hm hy).2 y' (hm hy').1 (hm hy').2 hne hl).1 a)
  · intro y hy y' hy' hl hk hk'
    by_contra hne
    have hpr := hP.probe y (hm hy).1 y' (hm hy').1 hl
    refine (hpair y (hm hy).1 (hm hy).2 y' (hm hy').1 (hm hy').2 hne hl).2 (α * s.P y.probe)
      (hP.offset _ (hP.level y (hm hy).1).2) ⟨?_,?_⟩
    · exact (test_margin (hx y (hm hy).1 (hm hy).2).1).2.2.2 hk
    · rw [hpr]
      exact (test_margin (hx y' (hm hy').1 (hm hy').2).1).2.2.2 hk'

/-- Given the history of run `n`, its charges cost their bound. -/
theorem run_cost {b κ : ℝ} (hC : 0 < C) (hP : Plan s t L C c α M A p₀ Y)
    (hb : ∀ (q : PathRequests) (m Ko Ki : ℕ), q.Placed s d 0 Ko Ki C c L M A → Inside q s m →
      rawIntegral m (fun z => if q.Tests s C c z then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (b - κ * (Ko+Ki : ℕ)))) {p : ℕ} {w : Word}
    {x₀ : HelperSample} (hx₀ : x₀ ∈ runEvent s t L C c α Y n) (hp : x₀.main.1 = p)
    (hw : x₀.main.word = w) (hne : ∃ y ∈ Y, runIndex s t x₀ y = n) :
    (helperHistory x₀ t (n/(2*d)) (n%(2*d))).available = true ∧
    p₀ ≤ (helperHistory x₀ t (n/(2*d)) (n%(2*d))).startingPerimeter ∧
    S08.rawWordLaw S03.cStar S03.f S03.gTilde
      (F14.segmentBudget (helperHistory x₀ t (n/(2*d)) (n%(2*d))).startingPerimeter)
      {b | ∃ x ∈ runEvent s t L C c α Y n, x.main.1 = p ∧ x.main.word = w ∧
        helperHistory x t (n/(2*d)) (n%(2*d)) = helperHistory x₀ t (n/(2*d)) (n%(2*d)) ∧
        helperAugmentedWord x t (n/(2*d)) (n%(2*d)) = List.ofFn b} ≤
      ENNReal.ofReal (Real.exp (b - κ * (Y.filter fun y => runIndex s t x₀ y = n).card)) := by
  obtain ⟨y₁,hy₁,hn₁⟩ := hne
  obtain ⟨sl,q,pos,h1,h2,h3⟩ := charge_data hx₀ hy₁ hn₁
  have hrun := h1.run
  rw [h2, h3] at hrun
  obtain ⟨hav,hper⟩ := hist_facts hrun
  refine ⟨hav,?_,?_⟩
  · rw [hper]
    have m1 := (test_margin (hx₀ y₁ hy₁ hn₁).1).2.1
    change _ < (taggedHelper x₀ t (s.r y₁.probe) y₁.base y₁.tag).placement.rightMargin at m1
    rw [(run_data h1).1] at m1
    have m2 := margin_le (J := x₀.trace.fillingAt (child x₀ t (s.r y₁.probe) y₁.base y₁.tag))
      h1.place (run_some h1.run).1 true
    have m3 := hP.size _ (hP.level y₁ hy₁).2
    have m4 : (p₀:ℝ) < q.filling.1 := (m3.trans_lt m1).trans_le (by exact_mod_cast m2)
    exact_mod_cast m4.le
  · rw [hper]
    refine le_trans ?_ (requests_bound hC hP.posA (charged_facts hP hx₀)
      (F14.segmentBudget q.filling.1) fun q' Ko Ki => hb q' _ Ko Ki)
    rw [← P419.wordLaw_lintegral, ← lintegral_indicator_one .of_discrete]
    refine lintegral_mono fun e => ?_
    by_cases he : e ∈ {b : Fin (F14.segmentBudget q.filling.1) → S08.RawMove |
        ∃ x ∈ runEvent s t L C c α Y n, x.main.1 = p ∧ x.main.word = w ∧
        helperHistory x t (n/(2*d)) (n%(2*d)) = helperHistory x₀ t (n/(2*d)) (n%(2*d)) ∧
        helperAugmentedWord x t (n/(2*d)) (n%(2*d)) = List.ofFn b}
    swap
    · rw [Set.indicator_of_notMem he]; exact zero_le
    rw [Set.indicator_of_mem he, ite_eq_left]
    · exact le_rfl
    obtain ⟨x,hx,hxp,hxw,hH,haug⟩ := he
    intro y hy
    obtain ⟨hyY,hyn⟩ := Finset.mem_filter.1 hy
    have hpp : x₀.main.1 = x.main.1 := hp.trans hxp.symm
    obtain ⟨hww,hearl⟩ := history_words hpp hH.symm
    obtain ⟨sl',q',pos',g1,g2,g3⟩ := charge_data hx₀ hyY hyn
    have hearl' : ∀ i < y.tag.path.val,
        earlier x₀ t (child x₀ t (s.r y.probe) y.base y.tag) i =
          earlier x t (child x₀ t (s.r y.probe) y.base y.tag) i := by
      rw [g2, g3]; exact hearl
    obtain ⟨q'',hk,g⟩ := reads_congr hpp hww g1 hearl'
    obtain ⟨e1,e2,-⟩ := static_congr hpp hww g1 g hk hearl'
    have hc := child_congr (t := t) (r := s.r y.probe) (a := y.base) (g := y.tag) hpp hww
    have hyn' : runIndex s t x y = n := by unfold runIndex at hyn ⊢; rw [← hc]; exact hyn
    have hqq : q'.filling.1 = q.filling.1 := by
      have r1 := g1.run
      rw [g2, g3, hrun] at r1
      rw [Option.some.inj r1]
    have hor : (taggedHelper x t (s.r y.probe) y.base y.tag).horizon =
        F14.segmentBudget q.filling.1 := by
      rw [← e2, g1.value, ← hqq]; rfl
    have htest := test_raw (hx y hyY hyn').1
    change rawTest s C c (taggedHelper x t (s.r y.probe) y.base y.tag).placement y
      (taggedHelper x t (s.r y.probe) y.base y.tag).moves at htest
    rw [← e1] at htest
    refine rawTest_cast hor (fun i hi hi' => ?_) htest
    refine moves_eq g hor.symm ?_ i hi' hi
    rw [← hc, g2, g3]; exact haug

end CriticalFK.P587
