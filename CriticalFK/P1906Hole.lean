import CriticalFK.P1158Final

/-! P1906: **the hole at one address, without charts.** Given everything outside of a disk which was cut off, the number of triangles inside has the law
`S03.volumeLaw` of its perimeter. The proof is that of `P1158.FreshHole_plan`; the event is `Cut x l` alone. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1906
open I01 P594 S03
open P1158 (Cut Outside Tape FanLift HoleDisk ED Sd withTape ofCore core part Pt Swap Same tree_read hole_sum)

/-- What is read outside of the disk at l: the tree without the disk, the other cuts and perimeters, the perimeter of the disk, the triangles outside. -/
abbrev Rest := S12.PrimaryInput × (S12.Address → Bool × ℕ) × ℕ × ℕ

def restRead (P : ℝ) (l : S12.Address) (x : PalmSample) : Rest :=
  (outTree P l x, (fun a => if l <+: a then (false, 0) else (decide (Cut x a), diskPerimeter a x)), diskPerimeter l x, sphereSize x - diskSize l x)

theorem restRead_measurable (P : ℝ) (l : S12.Address) : Measurable (restRead P l) := by
  refine (P1157.outTree_measurable P l).prodMk ((measurable_pi_iff.2 fun a => ?_).prodMk
    ((P1157.diskPerimeter_measurable l).prodMk (P1157.sphereSize_measurable.sub (P1157.diskSize_measurable l))))
  by_cases h : l <+: a
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    exact ((measurable_of_countable (fun p : Prop => decide p)).comp (P1158.cut_measurable a)).prodMk (P1157.diskPerimeter_measurable a)

variable {P : ℝ} {l : S12.Address} {x x' : PalmSample}

/-- Nothing outside changes when the disk at l is replaced. -/
theorem rest_same {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hd : HoleDisk l x D)
    (hc : Cut x l) : HoleDisk l x' D' ∧ Cut x' l ∧ restRead P l x' = restRead P l x := by
  have hf : FanLift l x x' D D' ρ := P1616.Gap5_of P1615.Gap4_of l x x' D D' ρ h ht hd hc
  obtain ⟨t1, t2, t3, t4⟩ := tree_read h ht hf hd P
  refine ⟨hf.hole, (hf.callers l fun _ => rfl).2.1 hc, ?_⟩
  unfold restRead
  rw [t1, t3, t4]
  refine Prod.ext rfl (Prod.ext (funext fun a => ?_) rfl)
  by_cases ha : l <+: a
  · simp only [ha, ite_true]
  · simp only [ha, ite_false]
    rw [t2 a ha, decide_eq_decide.2 (hf.callers a fun h => absurd h ha).2.symm]

/-- The marks of the mosaic play no part: one value of the counted coordinate is fixed, and the others are drawn. -/
def oneMark : Set MosaicMarks := {m | m.2 = []}

theorem oneMark_measurable : MeasurableSet oneMark := measurable_snd (measurableSet_singleton [])

theorem oneMark_mass : mosaicMarkLaw oneMark = 1 := by
  have h : oneMark = univ ×ˢ {[]} := by ext m; simp [oneMark]
  have hp := P657.seeds_probability
  rw [h, mosaicMarkLaw, Measure.prod_prod, measure_univ, Measure.count_singleton, one_mul]

/-- The integrand on the event at positive perimeter. -/
def onCut (P : ℝ) (l : S12.Address) (f : Rest → ℕ → ℝ≥0∞) (w : PalmSample × MosaicMarks) (v : ℕ) : ℝ≥0∞ :=
  oneMark.indicator (fun _ => if Cut w.1 l ∧ diskPerimeter l w.1 ≠ 0 then f (restRead P l w.1) v else 0) w.2

variable {f : Rest → ℕ → ℝ≥0∞}

theorem cutPart_eq (z : Pt) (v : ℕ) (hz : 0 < z.2.1.1.1) : part l (onCut P l f) z v =
    ∫⁻ u, (if HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ Cut (withTape z.1 u) l then f (restRead P l (withTape z.1 u)) v else 0) ∂seedsLaw := by
  unfold part
  refine lintegral_congr fun u => ?_
  by_cases h : HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)
  · rw [indicator_of_mem (show u ∈ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h)]
    have hp : diskPerimeter l (withTape z.1 u) ≠ 0 := by rw [h.perimeter]; exact hz.ne'
    unfold onCut
    simp only [h, hp, true_and, ne_eq, not_false_eq_true, and_true]
    rw [lintegral_indicator oneMark_measurable, setLIntegral_const, oneMark_mass, mul_one]
  · rw [indicator_of_notMem (show u ∉ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h)]
    simp [h]

theorem cutPart_same {a b : Pt} (h : Same a b) : part l (onCut P l f) a = part l (onCut P l f) b := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨σ, hσ, ht⟩ := P1614.Gap3_of a.1 b.1 _ _ ρ h
  have hb : 0 < b.2.1.1.1 := by have := h.per; have := h.pos; simp only [ofCore] at *; omega
  funext v
  rw [cutPart_eq a v h.pos, cutPart_eq b v hb]
  refine Eq.trans (lintegral_congr fun u => ?_) (hσ.lintegral_comp_emb σ.measurableEmbedding _)
  have ho : Outside (withTape a.1 u) (withTape b.1 (σ u)) (ofCore (x := a.1) a.2) (ofCore (x := b.1) b.2) ρ :=
    ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located, h.located', h.left, h.right, h.one,
      h.next, h.flip, h.link, h.color, h.slots, h.start⟩
  by_cases h1 : HoleDisk l (withTape a.1 u) (ofCore (x := a.1) a.2) ∧ Cut (withTape a.1 u) l
  · obtain ⟨g1, g2, g3⟩ := rest_same (P := P) ho (ht u) h1.1 h1.2
    rw [ite_eq_left h1, ite_eq_left ⟨g1, g2⟩, g3]
  · rw [ite_eq_right h1, ite_eq_right]
    rintro ⟨g1, g2⟩
    obtain ⟨g3, g4, -⟩ := rest_same (P := P) ho.symm (ht u).symm g1 g2
    exact h1 ⟨g3, g4⟩

theorem cutPart_support {z : Pt} (h : ∃ v, part l (onCut P l f) z v ≠ 0) :
    ∃ u, HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ 0 < z.2.1.1.1 := by
  obtain ⟨v, h⟩ := h
  by_contra hn
  push Not at hn
  refine h ?_
  unfold part
  refine (lintegral_congr fun u => ?_).trans lintegral_zero
  by_cases h1 : HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)
  · rw [indicator_of_mem (show u ∈ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h1)]
    have hz : diskPerimeter l (withTape z.1 u) = 0 := by rw [h1.perimeter]; exact Nat.le_zero.1 (hn u h1)
    simp [onCut, hz]
  · exact indicator_of_notMem (show u ∉ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h1) _

theorem cut_swap (hP : 1 < P) : Swap P l (onCut P l f) Same where
  symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  unique := fun ⟨_, h⟩ he => P1613.Gap2_of.2.2 _ _ _ _ h he
  code := fun ha hb ⟨_, h⟩ he => P1613.Gap2_of.2.1 P _ _ _ _ _ ha hb h he
  part := cutPart_same
  fibre a y ha hy hc hv := by
    obtain ⟨u, hu, hp⟩ := cutPart_support hv
    obtain ⟨D', ρ, h, hf⟩ := P1613.Gap2_of.1 P l a.1 y u (ofCore a.2) ha hy hc hu hp
    exact ⟨core D', ⟨ρ, ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located,
      ⟨⟨h.located'.flip, h.located'.cross, h.located'.vertex, h.located'.color, h.located'.rim⟩, h.located'.next⟩,
      h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩⟩, hf⟩
  refill a ha hv F := by
    obtain ⟨u, hu, hp⟩ := cutPart_support hv
    obtain ⟨x', D', ρ, hx, h, hf, hw⟩ := P1612.Gap1_of P l a.1 u (ofCore a.2) hP ha hu hp F
    exact ⟨⟨x',core D'⟩, hx, ⟨ρ, ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located,
      ⟨⟨h.located'.flip, h.located'.cross, h.located'.vertex, h.located'.color, h.located'.rim⟩, h.located'.next⟩,
      h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩⟩, hf, hw⟩

/-- **One hole**: the volume may be drawn again, given everything outside. -/
theorem hole_law (hP : 1 < P) (l : S12.Address) (hf : ∀ v, Measurable fun o => f o v) :
    ∫⁻ x in {x | Cut x l ∧ diskPerimeter l x ≠ 0}, f (restRead P l x) (diskSize l x) ∂pairLaw P =
      ∫⁻ x in {x | Cut x l ∧ diskPerimeter l x ≠ 0}, ∑' v : ℕ, f (restRead P l x) v * volumeLaw (diskPerimeter l x) {(v : ℤ)} ∂pairLaw P := by
  have hH : MeasurableSet {x : PalmSample | Cut x l ∧ diskPerimeter l x ≠ 0} :=
    measurableSet_setOfPred.2 ((P1158.cut_measurable l).and
      (measurableSet_setOfPred.1 ((P1157.diskPerimeter_measurable l) (measurableSet_singleton 0).compl)))
  have hg : ∀ v, Measurable fun x => if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) v else 0 := fun v =>
    Measurable.ite hH ((hf v).comp (restRead_measurable P l)) measurable_const
  have hJ : ∀ v, Measurable fun w => onCut P l f w v := fun v => by
    have e : (fun w => onCut P l f w v) = (Prod.snd ⁻¹' oneMark).indicator fun w : PalmSample × MosaicMarks =>
        if Cut w.1 l ∧ diskPerimeter l w.1 ≠ 0 then f (restRead P l w.1) v else 0 := by
      funext w; unfold onCut indicator; rfl
    rw [e]
    exact ((hg v).comp measurable_fst).indicator (measurable_snd oneMark_measurable)
  have h0 : ∀ w v, onCut P l f w v ≠ 0 → (finiteCaller w.1 l).isSome := by
    intro w v h
    by_cases hw : Cut w.1 l ∧ diskPerimeter l w.1 ≠ 0
    · obtain ⟨⟨d, _, hd, -⟩, -⟩ := hw
      rw [hd]; rfl
    · refine absurd ?_ h
      unfold onCut
      rw [ite_eq_right hw]
      simp
  have key := hole_sum (cut_swap (f := f) (l := l) hP) hJ h0
  rw [← lintegral_indicator hH, ← lintegral_indicator hH]
  have drop : ∀ g : PalmSample → ℝ≥0∞, Measurable g → ∫⁻ w, oneMark.indicator (fun _ => g w.1) w.2 ∂(pairLaw P).prod mosaicMarkLaw = ∫⁻ x, g x ∂pairLaw P := fun g hg => by
    have e : (fun w : PalmSample × MosaicMarks => oneMark.indicator (fun _ => g w.1) w.2) = (Prod.snd ⁻¹' oneMark).indicator fun w => g w.1 := by
      funext w; unfold indicator; rfl
    rw [lintegral_prod _ (by rw [e]; exact ((hg.comp measurable_fst).indicator (measurable_snd oneMark_measurable)).aemeasurable)]
    refine lintegral_congr fun x => ?_
    change ∫⁻ m, oneMark.indicator (fun _ => g x) m ∂mosaicMarkLaw = g x
    rw [lintegral_indicator oneMark_measurable, setLIntegral_const, oneMark_mass, mul_one]
  have ms := P1157.diskSize_measurable l
  have mp := P1157.diskPerimeter_measurable l
  have e1 : Measurable fun x => if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) (diskSize l x) else 0 :=
    Measurable.ite hH ((measurable_from_prod_countable_left (f := fun q : Rest × ℕ => f q.1 q.2) hf).comp ((restRead_measurable P l).prodMk ms)) measurable_const
  have e2 : Measurable fun x => ∑' v : ℕ, (if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) v else 0) * volumeLaw (diskPerimeter l x) {(v : ℤ)} :=
    Measurable.tsum fun v => (hg v).mul ((measurable_of_countable fun p : ℕ => volumeLaw p {(v : ℤ)}).comp mp)
  have a1 := drop _ e1
  have a2 := drop _ e2
  have b1 : ∫⁻ w, onCut P l f w (diskSize l w.1) ∂(pairLaw P).prod mosaicMarkLaw =
      ∫⁻ x, (if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) (diskSize l x) else 0) ∂pairLaw P := a1
  have b2 : ∫⁻ w, ∑' v : ℕ, onCut P l f w v * volumeLaw (diskPerimeter l w.1) {(v : ℤ)} ∂(pairLaw P).prod mosaicMarkLaw =
      ∫⁻ x, ∑' v : ℕ, (if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) v else 0) * volumeLaw (diskPerimeter l x) {(v : ℤ)} ∂pairLaw P := by
    refine Eq.trans (lintegral_congr fun w => ?_) a2
    by_cases hw : w.2 ∈ oneMark
    · simp only [onCut, indicator_of_mem hw]
    · simp [onCut, indicator_of_notMem hw]
  have c1 : ∀ x : PalmSample, {x | Cut x l ∧ diskPerimeter l x ≠ 0}.indicator (fun x => f (restRead P l x) (diskSize l x)) x =
      if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) (diskSize l x) else 0 := fun x => by
    by_cases hx : Cut x l ∧ diskPerimeter l x ≠ 0
    · rw [indicator_of_mem (show x ∈ {x | Cut x l ∧ diskPerimeter l x ≠ 0} from hx), ite_eq_left hx]
    · rw [indicator_of_notMem (show x ∉ {x | Cut x l ∧ diskPerimeter l x ≠ 0} from hx), ite_eq_right hx]
  have c2 : ∀ x : PalmSample, {x | Cut x l ∧ diskPerimeter l x ≠ 0}.indicator
        (fun x => ∑' v : ℕ, f (restRead P l x) v * volumeLaw (diskPerimeter l x) {(v : ℤ)}) x =
      ∑' v : ℕ, (if Cut x l ∧ diskPerimeter l x ≠ 0 then f (restRead P l x) v else 0) * volumeLaw (diskPerimeter l x) {(v : ℤ)} := fun x => by
    by_cases hx : Cut x l ∧ diskPerimeter l x ≠ 0
    · rw [indicator_of_mem (show x ∈ {x | Cut x l ∧ diskPerimeter l x ≠ 0} from hx)]
      exact tsum_congr fun v => by rw [ite_eq_left hx]
    · rw [indicator_of_notMem (show x ∉ {x | Cut x l ∧ diskPerimeter l x ≠ 0} from hx)]
      simp [ite_eq_right hx]
  rw [lintegral_congr c1, lintegral_congr c2, ← b1, ← b2]
  exact key

end CriticalFK.P1906
#print axioms CriticalFK.P1906.hole_law
