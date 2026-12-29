import CriticalFK.P2006Lists

/-! P2006, the assembly: `Found`, `Crossing` and `Inner` give `Curves` (`P1552.Gap4`) and, with `Finish`, `Arrivals` (`P1553.Gap2`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2006
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553

/-! ### Two copies -/

/-- A route of D which meets O has a partner in E: same look, same way in O, and the same end and target list if it ends in O. -/
structure Partner (O : Window) (D : Data) (n j : ℕ) (E : Data) (V' : Visits) (m k : ℕ) : Prop where
  right : Visited V' m
  look : Look O D n E m
  way : SameWay O D n j E m k
  ends : aim D n j ∈ onSphere O → aim D n j = aim E m k ∧ ∀ i, P598.localTarget D.1 n O i = P598.localTarget E.1 m O i

variable {O O₁ : Window} {w w' : Full} {V V' : Visits}

theorem exists_partner (hO : points O ⊆ points O₁) (f : ∀ n, Visited V n ↔ Live w.2 n) (f' : ∀ n, Visited V' n ↔ Live w'.2 n) (hc : Crossing O O₁ w.2 w'.2)
    (hi : Inner O₁ w.2 w'.2) {n j : ℕ} (hn : Visited V n) (hj : Meets O w.2 n j) : ∃ m k, Partner O w.2 n j w'.2 V' m k := by
  by_cases h : S11.InternalCaller (K13.caller w.2.1 n) (points O₁)
  · obtain ⟨m,a,b,c⟩ := hi n ((f n).1 hn) h
    refine ⟨m,j,(f' m).2 a,⟨b.pattern O,fun _ => b.same⟩,fun x _ y _ => (c j).2 x y,fun _ => ⟨(c j).1,fun i => ?_⟩⟩
    have e : S11.targetPoint (P598.alone w.2.1) 0 n = S11.targetPoint (P598.alone w'.2.1) 0 m := funext fun i => (c i).1
    refine Option.ext fun v => ?_
    rw [localTarget_iff,localTarget_iff,e]
  · obtain ⟨m,k,a,b,c,d,e⟩ := hc n ((f n).1 hn) h j hj
    exact ⟨m,k,(f' m).2 a,⟨c,fun hx => (hx.elim (fun hx => h (hx.trans hO)) fun hx => b (hx.trans hO)).elim⟩,d,e⟩

theorem curves (hO : points O ⊆ points O₁) (f : ∀ n, Visited V n ↔ Live w.2 n) (f' : ∀ n, Visited V' n ↔ Live w'.2 n) (hc : Crossing O O₁ w.2 w'.2)
    (hi : Inner O₁ w.2 w'.2) {P : Window} (hP : points P ⊆ points O) : Curves P O w V w' V' := by
  intro n hn j z hz hzz
  have hzO : z ∈ onSphere O := image_mono hP hz
  obtain ⟨m,k,h⟩ := exists_partner hO f f' hc hi hn (j := j) (Or.inr ⟨z,hzO,hzz⟩)
  exact ⟨m,k,h.right,h.look,(h.way z hzO z hzO).1 hzz,fun x hx y hy => and_congr (h.way x hx y hy) (h.way y hy z hzO)⟩

/-- A partner is a mate at every time at which the route is in O. -/
theorem mates (g : Good w V) (g' : Good w' V') {n j m k : ℕ} (hn : Visited V n) (h : Partner O w.2 n j w'.2 V' m k) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < life w.2 n j) (hO : track w.2 n j r ∈ onSphere O) : ∃ ρ, Mates O w.2 V n j r w'.2 V' m k ρ := by
  have way : ∀ x ∈ onSphere O, ∀ y ∈ onSphere O, Before w.2 n j x y ↔ Before w'.2 m k x y := fun x hx y hy =>
    ((g.level.line n hn j x y).trans (h.way x hx y hy)).trans (g'.level.line m h.right k x y).symm
  obtain ⟨-,ρ,-,h1,-,h2⟩ := (way _ hO _ hO).1 ⟨r,r,le_rfl,hr,rfl,rfl⟩
  exact ⟨ρ,hn,h.right,h.look,hr,h1,h2.symm,hO,fun x hx y hy => and_congr (way x hx y hy) (way y hy _ hO)⟩

theorem arrivals (hO : points O ⊆ points O₁) (f : ∀ n, Visited V n ↔ Live w.2 n) (f' : ∀ n, Visited V' n ↔ Live w'.2 n) (hc : Crossing O O₁ w.2 w'.2)
    (hi : Inner O₁ w.2 w'.2) (g : Good w V) (g' : Good w' V') (e : Finish w V) {P : Window} (hP : points P ⊆ points O) : Arrivals P O w V w' V' := by
  intro n hn j u hu hr
  have hfin : life w.2 n j ≠ ⊤ := (e.finite n hn j).ne
  have key : ∀ x : ℝ≥0, x < (life w.2 n j).toNNReal ↔ (x : ℝ≥0∞) < life w.2 n j := fun x => by rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hfin]
  have hu' := (key u).2 hu
  have ha : aim w.2 n j ∈ remnant w.2 n j u := by
    have hne : (𝓝[<] (life w.2 n j).toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨u,hu'⟩
    refine isClosed_closure.mem_of_tendsto (e.arrives n hn j) ?_
    filter_upwards [Ico_mem_nhdsLT hu'] with x hx
    exact e.around n hn j u x hx.1 ((key x).1 hx.2)
  have haO : aim w.2 n j ∈ onSphere O := image_mono hP (hr ha)
  obtain ⟨m,k,h⟩ := exists_partner hO f f' hc hi hn (j := j) (Or.inl haO)
  obtain ⟨h1,h2⟩ := h.ends haO
  exact ⟨m,k,h1,lists_smaller hP h2,fun r hur hrl => mates g g' hn h hrl (image_mono hP (hr (e.around n hn j u r hur hrl)))⟩

/-! ### Probability -/

/-- **The two relations, for the copies of one pool.** -/
theorem relations (hF : I01.FieldInputMeasurable) (h1 : Typical fun w V => ∀ n, Visited V n ↔ Live w.2 n)
    (h2 : InRoom fun O O₁ => Classes fun w w' => Crossing O O₁ w.2 w'.2) (h3 : InRoom fun O₁ _ => Classes fun w w' => Inner O₁ w.2 w'.2)
    {R : Window → Window → Window → Full → Visits → Full → Visits → Prop}
    (hR : ∀ (W P O O₁ : Window) w V w' V', points P ⊆ points O → points O ⊆ points O₁ → (∀ n, Visited V n ↔ Live w.2 n) → (∀ n, Visited V' n ↔ Live w'.2 n) →
      Crossing O O₁ w.2 w'.2 → Inner O₁ w.2 w'.2 → R W P O w V w' V') : Settled R := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hO
  obtain ⟨p1,p2,p3,-⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨O₁,c1,c2,c3⟩ := exists_room hO hOU
  obtain ⟨O₂,d1,d2,d3⟩ := exists_room c1 c3
  have a1 := onCopies_typical (κ := κ) (U := U) (h1 Ω _ x T F L hb q hq)
  have a2 := h2 O O₁ c2 c1 Ω _ x T F L hb q hq U hU κ hκ hK
  have a3 := h3 O₁ O₂ d2 d1 Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  filter_upwards [a1,a2,a3] with l l1 l2 l3
  filter_upwards [l1,l2,l3] with ω b1 b2 b3
  obtain ⟨M,c,hc⟩ := (b2 c3).and (b3 d3)
  exact ⟨M,c,fun s t e V V' hV hV' => hR W P O O₁ _ _ _ _ (subset_closure.trans hPO.2) (subset_closure.trans c2.2) (b1 s V hV) (b1 t V' hV') (hc s t e).1 (hc s t e).2⟩

end CriticalFK.P2006
#print axioms CriticalFK.P2006.arrivals
#print axioms CriticalFK.P2006.relations
