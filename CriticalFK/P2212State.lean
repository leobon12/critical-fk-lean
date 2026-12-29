import CriticalFK.P2212Reg
import CriticalFK.P2040Mates
import CriticalFK.P2006Assemble

/-! P2212, part 3: **finitely many states** (nothing random). Whatever two mates have in common (`F`) takes only finitely many values at the times at which a route of a crossing caller is at a point of a finite
set or at its start (`state_finite`): every copy of a class shows the values of one representative, and there the time and the past are fixed by the caller and the point (`P2058.Once`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open P1552 K13
open P598 (Inside)
open P2006 (Few Twins Live Crossing Inner Meets Partner)
open P2211 (dom tr Ok)

/-- What is used of one copy. -/
structure Fair (w : Full) : Prop where
  ok : Ok w
  slots : ∀ n, Met w.2.1 n → P227.Slot K13.depth (K13.alone w.2.1) 0 n
  rims : Rims w.2
  tour : ∃ V, Tour w V
  live : ∀ V, Tour w V → ∀ n, Visited V n ↔ Live w.2 n
  level : ∀ V, Tour w V → Level w V
  once : ∀ V, Tour w V → P2058.Once w V
  start : ∀ n, Met w.2.1 n → ∀ j k, track w.2 n j 0 = track w.2 n k 0

theorem Fair.good {w : Full} (G : Fair w) {V : Visits} (hV : Tour w V) : Good w V := ⟨hV, G.ok.births V hV, G.ok.cover V hV, G.level V hV⟩

theorem Fair.cross {w : Full} (G : Fair w) {V : Visits} (hV : Tour w V) {n : ℕ} (hn : Visited V n) {j : ℕ} {v : ℝ≥0} (hv : (v : ℝ≥0∞) < life w.2 n j) {K K' : Window}
    (hK : track w.2 n j v ∈ onSphere K) (hi : ¬S11.InternalCaller (caller w.2.1 n) (points K')) : Crosses K K' w.2 n :=
  route_cross G.slots G.rims (G.level V hV) hn (P2211.met hV hn) hv hK hi

/-- `P2006.exists_partner`, with the callers inside O₁ told apart. -/
theorem exists_partner {O O₁ : Window} {w w' : Full} {V V' : Visits} (hO : points O ⊆ points O₁) (f : ∀ n, Visited V n ↔ Live w.2 n) (f' : ∀ n, Visited V' n ↔ Live w'.2 n)
    (hc : Crossing O O₁ w.2 w'.2) (hi : Inner O₁ w.2 w'.2) {n j : ℕ} (hn : Visited V n) (hj : Meets O w.2 n j) :
    ∃ m k, Partner O w.2 n j w'.2 V' m k ∧ (P1896.Twin (caller w.2.1 n) (caller w'.2.1 m) ∨ ¬S11.InternalCaller (caller w'.2.1 m) (points O₁)) := by
  by_cases h : S11.InternalCaller (caller w.2.1 n) (points O₁)
  · obtain ⟨m, a, b, c⟩ := hi n ((f n).1 hn) h
    refine ⟨m, j, ⟨(f' m).2 a, ⟨b.pattern O, fun _ => b.same⟩, fun x _ y _ => (c j).2 x y, fun _ => ⟨(c j).1, fun i => ?_⟩⟩, .inl b⟩
    have e : S11.targetPoint (P598.alone w.2.1) 0 n = S11.targetPoint (P598.alone w'.2.1) 0 m := funext fun i => (c i).1
    refine Option.ext fun v => ?_
    rw [P2006.localTarget_iff, P2006.localTarget_iff, e]
  · obtain ⟨m, k, a, b, c, d, e⟩ := hc n ((f n).1 hn) h j hj
    exact ⟨m, k, ⟨(f' m).2 a, ⟨c, fun hx => (hx.elim (fun hx => h (hx.trans hO)) fun hx => b (hx.trans hO)).elim⟩, d, e⟩, .inr b⟩

section state
variable {β : Type} {ω : ℕ → Full} {K₁ K₁' K₂ K₂' Y Y' : Window}

/-- The callers which count. -/
def Hit (K₁ K₁' K₂ K₂' Y Y' : Window) (D : Data) (n : ℕ) : Prop := Crosses K₁ K₁' D n ∨ Crosses K₂ K₂' D n ∨ Crosses Y Y' D n

/-- The values of F in one copy. -/
def vals (K₁ K₁' K₂ K₂' Y Y' : Window) (Z : Set Sph) (F : Data → ℕ → ℕ → ℝ≥0 → β) (w : Full) : Set β :=
  {p | ∃ V n j, ∃ a : ℝ≥0, Tour w V ∧ Visited V n ∧ Hit K₁ K₁' K₂ K₂' Y Y' w.2 n ∧ (a : ℝ≥0∞) < life w.2 n j ∧ track w.2 n j a ∈ onSphere Y ∧ (track w.2 n j a ∈ Z ∨ a = 0) ∧ p = F w.2 n j a}

/-- **Finitely many states.** -/
theorem state_finite (G : ∀ s, Fair (ω s)) (hY : points Y ⊆ points Y') {R : Full → Full → Prop}
    (cl : Classes (fun w w' => Crossing Y Y' w.2 w'.2 ∧ Inner Y' w.2 w'.2 ∧ R w w') ω)
    (f1 : ∀ s, Few K₁ K₁' (ω s).2) (f2 : ∀ s, Few K₂ K₂' (ω s).2) (f3 : ∀ s, Few Y Y' (ω s).2) {Z : Set Sph} (hZ : Z.Finite) (F : Data → ℕ → ℕ → ℝ≥0 → β)
    (hF : ∀ s t V V' n j a m k b, Tour (ω s) V → Tour (ω t) V' → R (ω s) (ω t) → R (ω t) (ω s) → Mates Y (ω s).2 V n j a (ω t).2 V' m k b → F (ω s).2 n j a = F (ω t).2 m k b)
    (hF' : ∀ s V n j k (a : ℝ≥0), Tour (ω s) V → Visited V n → (a : ℝ≥0∞) < life (ω s).2 n j → (a : ℝ≥0∞) < life (ω s).2 n k →
      (∀ q ≤ a, track (ω s).2 n j q = track (ω s).2 n k q) → F (ω s).2 n j a = F (ω s).2 n k a) :
    (⋃ s, vals K₁ K₁' K₂ K₂' Y Y' Z F (ω s)).Finite := by
  obtain ⟨M, c, hc⟩ := cl
  have sub : ∀ s t, c s = c t → vals K₁ K₁' K₂ K₂' Y Y' Z F (ω s) ⊆ vals K₁ K₁' K₂ K₂' Y Y' Z F (ω t) := by
    rintro s t e _ ⟨V, n, j, a, hV, hn, hh, ha, haY, haZ, rfl⟩
    obtain ⟨V', hV'⟩ := (G t).tour
    obtain ⟨c1, c2, c3⟩ := hc s t e
    have g := (G s).good hV
    have g' := (G t).good hV'
    have hj : Meets Y (ω s).2 n j := .inr ⟨_, haY, (g.level.line n hn j _ _).1 ⟨a, a, le_rfl, ha, rfl, rfl⟩⟩
    obtain ⟨m, k, h, ht⟩ := exists_partner hY ((G s).live V hV) ((G t).live V' hV') c1 c2 hn hj
    obtain ⟨b, B⟩ := P2006.mates g g' hn h ha haY
    have hbY : track (ω t).2 m k b ∈ onSphere Y := B.point ▸ haY
    refine ⟨V', m, k, b, hV', h.right, ?_, B.alive', hbY, ?_, hF s t V V' n j a m k b hV hV' c3 (hc t s e.symm).2.2 B⟩
    · have hm := P2211.met hV' h.right
      rcases ht with T | hi
      · exact hh.imp (·.twin hm T) (·.imp (·.twin hm T) (·.twin hm T))
      · exact .inr (.inr ((G t).cross hV' h.right B.alive' hbY hi))
    · refine haZ.imp (fun h => B.point ▸ h) fun h0 => ?_
      by_contra hb
      have := P2040.partner_pos (g'.level.cont m h.right k) (P2040.two_of g.level g'.level B).symm (pos_iff_ne_zero.2 hb) le_rfl le_rfl B.point.symm hbY
      exact this.ne' h0
  refine P1896.union_finite c (fun s => ?_) fun s t e => (sub s t e).antisymm (sub t s e.symm)
  -- one copy
  let I : Set (Visits × ℕ × ℕ × ℝ≥0) := {x | Tour (ω s) x.1 ∧ Visited x.1 x.2.1 ∧ Hit K₁ K₁' K₂ K₂' Y Y' (ω s).2 x.2.1 ∧ (x.2.2.2 : ℝ≥0∞) < life (ω s).2 x.2.1 x.2.2.1 ∧
    (track (ω s).2 x.2.1 x.2.2.1 x.2.2.2 ∈ Z ∨ x.2.2.2 = 0)}
  let κ : Visits × ℕ × ℕ × ℝ≥0 → ℕ × Option Sph := fun x => (x.2.1, if x.2.2.2 = 0 then none else some (track (ω s).2 x.2.1 x.2.2.1 x.2.2.2))
  have hκ : (κ '' I).Finite := by
    have hN : {n | Hit K₁ K₁' K₂ K₂' Y Y' (ω s).2 n}.Finite := ((f1 s).union ((f2 s).union (f3 s))).subset fun n h => h
    refine (hN.prod ((hZ.image some).insert none)).subset ?_
    rintro _ ⟨x, ⟨-, -, h1, -, h2⟩, rfl⟩
    refine ⟨h1, ?_⟩
    show (if x.2.2.2 = 0 then none else some _) ∈ _
    split_ifs with h0
    · exact .inl rfl
    · exact .inr ⟨_, h2.resolve_right h0, rfl⟩
  refine (P227.finite_of_key (I := I) (k := κ) (f := fun x => F (ω s).2 x.2.1 x.2.2.1 x.2.2.2) hκ ?_).subset ?_
  · rintro ⟨V, n, j, a⟩ ⟨hV, hn, -, ha, -⟩ ⟨V', n', k, b⟩ ⟨-, -, -, hb, -⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    dsimp only at hV hn ha hb e1 e2 ⊢
    subst e1
    by_cases h0 : a = 0 <;> by_cases h1 : b = 0
    · subst h0 h1
      refine hF' s V n j k 0 hV hn ha hb fun q hq => ?_
      rw [le_zero_iff.1 hq]; exact (G s).start n (P2211.met hV hn) j k
    · rw [ite_eq_left h0, ite_eq_right h1] at e2; cases e2
    · rw [ite_eq_right h0, ite_eq_left h1] at e2; cases e2
    · rw [ite_eq_right h0, ite_eq_right h1] at e2
      have e3 := Option.some.inj e2
      obtain ⟨rfl, h⟩ := (G s).once V hV n hn j k a b ha hb e3
      refine hF' s V n j k a hV hn ha hb fun q hq => ?_
      rcases hq.eq_or_lt with rfl | hl
      · exact e3
      · exact (h q hl q le_rfl).1
  · rintro _ ⟨V, n, j, a, h1, h2, h3, h4, -, h5, rfl⟩
    exact ⟨⟨V, n, j, a⟩, ⟨h1, h2, h3, h4, h5⟩, rfl⟩

end state

/-! ### The past in a window -/

/-- The trunk in Y, and the traces in Q of the loops which the route has touched in Y. -/
def seen (Y Q : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) : Set Sph × Set Sph :=
  (track D n j '' Iic a ∩ onSphere Y, ⋃ A ∈ {A | A ∈ P2040.loops D n ∧ ∃ v ≤ a, track D n j v ∈ closure A ∧ track D n j v ∈ onSphere Y}, closure A ∩ onSphere Q)

theorem seen_congr {Y Q : Window} {D : Data} {n j k : ℕ} {a : ℝ≥0} (h : ∀ q ≤ a, track D n j q = track D n k q) : seen Y Q D n j a = seen Y Q D n k a := by
  unfold seen
  rw [image_congr (show ∀ q ∈ Iic a, _ from h)]
  have : ∀ A, (∃ v ≤ a, track D n j v ∈ closure A ∧ track D n j v ∈ onSphere Y) ↔ ∃ v ≤ a, track D n k v ∈ closure A ∧ track D n k v ∈ onSphere Y := fun A =>
    exists_congr fun v => and_congr_right fun hv => by rw [h v hv]
  simp only [this]

/-- Only the times with points in Y count. -/
theorem seen_cut {Y Q : Window} {D : Data} {n j : ℕ} {a c : ℝ≥0} (hc : c ≤ a) (h : ∀ v ≤ a, track D n j v ∈ onSphere Y → v ≤ c) : seen Y Q D n j a = seen Y Q D n j c := by
  unfold seen
  have h1 : track D n j '' Iic a ∩ onSphere Y = track D n j '' Iic c ∩ onSphere Y := by
    ext z
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩; exact ⟨⟨v, h v hv hz, rfl⟩, hz⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩; exact ⟨⟨v, le_trans hv hc, rfl⟩, hz⟩
  have : ∀ A, (∃ v ≤ a, track D n j v ∈ closure A ∧ track D n j v ∈ onSphere Y) ↔ ∃ v ≤ c, track D n j v ∈ closure A ∧ track D n j v ∈ onSphere Y := fun A =>
    ⟨fun ⟨v, h1, h2, h3⟩ => ⟨v, h v h1 h3, h2, h3⟩, fun ⟨v, h1, h2⟩ => ⟨v, h1.trans hc, h2⟩⟩
  rw [h1]
  simp only [this]

theorem seen_none {Y Q : Window} {D : Data} {n j : ℕ} {a : ℝ≥0} (h : ∀ v ≤ a, track D n j v ∉ onSphere Y) : seen Y Q D n j a = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨v, hv, rfl⟩, hz⟩; exact h v hv hz
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨A, ⟨-, v, h1, -, h3⟩, -⟩ := mem_iUnion₂.1 hz
    exact h v h1 h3

theorem clos_trace {A B O : Set Sph} (hO : IsOpen O) (h : A ∩ O = B ∩ O) : closure A ∩ O = closure B ∩ O := by
  have : ∀ {A B : Set Sph}, A ∩ O = B ∩ O → closure A ∩ O ⊆ closure B ∩ O := fun {A B} h => by
    rintro z ⟨hz, hzO⟩
    refine ⟨mem_closure_iff.2 fun N hN hzN => ?_, hzO⟩
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := mem_closure_iff.1 hz _ (hN.inter hO) ⟨hzN, hzO⟩
    exact ⟨t, t1, (h.subset ⟨t3, t2⟩).1⟩
  exact (this h).antisymm (this h.symm)

/-- **Mates have seen the same.** -/
theorem seen_mates {w w' : Full} {V V' : Visits} (l : Level w V) (l' : Level w' V') {Y W X Q : Window} (hY : points Y ⊆ points W) (hW : points W ⊆ points X) (hQ : points Q ⊆ points X)
    (h : P2040.SameLoops Y W X w V w' V') (h' : P2040.SameLoops Y W X w' V' w V) {n j m k : ℕ} {a b : ℝ≥0} (M : Mates W w.2 V n j a w'.2 V' m k b) :
    seen Y Q w.2 n j a = seen Y Q w'.2 m k b := by
  have half : ∀ {w w' : Full} {V V' : Visits}, Level w V → Level w' V' → P2040.SameLoops Y W X w V w' V' → ∀ {n j m k : ℕ} {a b : ℝ≥0}, Mates W w.2 V n j a w'.2 V' m k b →
      (seen Y Q w.2 n j a).1 ⊆ (seen Y Q w'.2 m k b).1 ∧ (seen Y Q w.2 n j a).2 ⊆ (seen Y Q w'.2 m k b).2 := by
    intro w w' V V' l l' h n j m k a b M
    have T := P2040.two_of l l' M
    have pr : ∀ v ≤ a, track w.2 n j v ∈ onSphere Y → ∃ v' ≤ b, track w.2 n j v = track w'.2 m k v' := fun v hv hvY => by
      obtain ⟨v', h1, h2, -⟩ := P2040.partner T hv le_rfl le_rfl M.point M.inside (image_mono hY hvY)
      exact ⟨v', h1, h2⟩
    constructor
    · rintro _ ⟨⟨v, hv, rfl⟩, hz⟩
      obtain ⟨v', h1, h2⟩ := pr v hv hz
      exact ⟨⟨v', h1, h2.symm⟩, hz⟩
    · intro z hz
      obtain ⟨A, ⟨hA, v, h1, h2, h3⟩, hzA, hzQ⟩ := mem_iUnion₂.1 hz
      obtain ⟨v', k1, k2⟩ := pr v h1 h3
      obtain ⟨A', hA', e, -⟩ := h n m M.left M.right M.look j k v v' (P2040.low h1 M.alive) (P2040.low k1 M.alive') k2 h3 A hA h2
      have ec := clos_trace (P2211.open_on X) e
      refine mem_iUnion₂.2 ⟨A', ⟨hA', v', k1, ?_, k2 ▸ h3⟩, (ec.symm.subset ⟨hzA, image_mono hQ hzQ⟩).1, hzQ⟩
      rw [← k2]
      exact (ec.symm.subset ⟨h2, image_mono (hY.trans hW) h3⟩).1
  obtain ⟨a1, a2⟩ := half l l' h M
  obtain ⟨b1, b2⟩ := half l' l h' (P2040.mates_symm M)
  exact Prod.ext (a1.antisymm b1) (a2.antisymm b2)

end CriticalFK.P2212
#print axioms CriticalFK.P2212.state_finite
#print axioms CriticalFK.P2212.seen_mates
