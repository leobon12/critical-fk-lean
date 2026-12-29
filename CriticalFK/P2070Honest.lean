import CriticalFK.P2070First
import CriticalFK.P2070Fill
import CriticalFK.P2070Lifts

/-! P2070: **equal values at the good sample of c are equal at every realization of c'** (`honest2_of`). After `P1886.Ctx.fair`: the value of a slot is a sum of perimeters with small weights, equal values at a
good sample have equal weights, and the weights pass from code to code with the type (`Shadow2`). The turn of the slot 0 of a ring (`Z`) is read from the order on the first rim (`turn_mate`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866
open P1801 (prts Ports endAt adr OnceAll Comm Plain Shadow IsEnd mem_comm comm_eq port_lt ports_mem once first_end known_of)
open P1886 (First Off Ctx Free Cross Way base wt way_of way_rims consumer_moves comm_data end_pos off_const eat)
open P965 (endOf rimLen)
open P1800 (labels)
open P865 (firstAt)

variable {c c' : FiniteChartCode} {s t : BoundaryPort} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {a a' a0 a0' : S12.Address} {l l' : List S12.Address} {Z Z' A A' : Prop} {y w y' w' u v u' v' : (ℕ × ℕ) × (ℕ × ℕ)}

/-- The perimeters are free at this sample, for every pair of ports; four cases as in `P1886.fair_ev`. -/
def Loose (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s t, Ports s t → (∃ y, y ∈ Comm c s t x P m) → (∀ y ∈ Comm c s t x P m, y.2.2 = 0) ∨ (∀ a ε, (P865.reqs c)[t.1]? ≠ some (.bridge a ε)) ∧
    (Off c s t ∨ ∃ a0 l Z A, Ctx c s t a0 l Z A ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0) ∧
      (A ↔ firstAt x P m (P865.reqs c) t.1 = 0) ∧ Free c t (adr c t :: l) A x P m)

/-- **The turn passes over.** -/
theorem turn_mate (hp : Ports s t) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (F : First c s t a0 Z) (hb : Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0)
    (F' : First c' s t a0' Z') (hR : Rims2 c' x' P' m' c x P m a0' a0) (hu : u ∈ Comm c s t x P m) (hv : v ∈ Comm c s t x P m) (hu' : u' ∈ Comm c' s t x' P' m') (hv' : v' ∈ Comm c' s t x' P' m')
    (n1 : Near2 c x P m c' x' P' m' s u.1.2 u'.1.2) (n2 : Near2 c x P m c' x' P' m' s v.1.2 v'.1.2) (h1 : u.1.2 = 0) (h1' : u'.1.2 = 0) (h2 : v.1.2 ≠ 0) (h2' : v'.1.2 ≠ 0) (hZ : Z) (hZ' : ¬ Z') : False := by
  obtain ⟨T, hT⟩ := F.read x P m hx
  obtain ⟨T', hT'⟩ := F'.read x' P' m' hx'
  obtain ⟨p1, -, p2⟩ := hT u hu
  obtain ⟨q1, -, q2⟩ := hT v hv
  obtain ⟨p1', -, p2'⟩ := hT' u' hu'
  obtain ⟨q1', -, q2'⟩ := hT' v' hv'
  have b := hb hZ x P m hx v hv
  have g1 := P1886.pos_nonneg (x := x) (a := a0) u.1.1
  have g2 := P1886.pos_lt q1
  simp only [h1, h1', h2, h2', hZ, hZ', and_self, and_false, false_and, ite_true, ite_false, Nat.cast_zero, mul_zero, add_zero, sub_zero] at p2 q2 p2' q2'
  have k1 : (0 : ℤ) < v.1.2 := by exact_mod_cast Nat.pos_of_ne_zero h2
  have k2 : (0 : ℤ) < v'.1.2 := by exact_mod_cast Nat.pos_of_ne_zero h2'
  have key : rimPos x a0 u.1.1 < rimPos x a0 v.1.1 ∧ rimPos x' a0' v'.1.1 < rimPos x' a0' u'.1.1 := by
    rcases P1886.sgn_cases s.2.2 with h | h <;> rw [h] at q2 q2' <;> constructor <;> linarith
  obtain ⟨m1, -⟩ := mem_comm.1 hu
  obtain ⟨m2, -⟩ := mem_comm.1 hv
  obtain ⟨m1', m3', -⟩ := mem_comm.1 hu'
  obtain ⟨m2', -⟩ := mem_comm.1 hv'
  have hs' : s ∈ prts c' := (ports_mem hp (port_lt m1') (port_lt m3')).1
  obtain ⟨i, o, k⟩ := s
  obtain rfl : o = true := hp.source
  have he : IsEnd c' x' P' m' u'.1.1 := ⟨_, hs', false, first_end (show (u'.1.1, 0) ∈ _ by rw [← h1']; exact m1')⟩
  have := (hR v'.1.1 v.1.1 ⟨_, hs', hp.source, v'.1.2, v.1.2, m2', m2, n2.symm⟩ q1').2 u'.1.1 u.1.1 he ⟨_, hs', hp.source, u'.1.2, u.1.2, m1', m1, n1.symm⟩ p1' key.2
  linarith [key.1]

section mates
variable (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m')
include K hx hx'

/-- Rims, base weights and crossing pass over with the type. -/
theorem base_mate (hy : y ∈ Comm c s t x P m) (h2 : y.2.2 = 0 ↔ y'.2.2 = 0) (h3 : SameType2 c x c' x' t y.1.1 y'.1.1) (hA : A ↔ A') (hM : Mate c c' a a') (ha : a <+: adr c t)
    (hr : y.1.1 ∈ rim x a) : base c t A x y a = base c' t A' x' y' a' := by
  have i2 := port_lt (mem_comm.1 hy).2.1
  obtain ⟨-, h4⟩ := h3 a a' hM ha
  have h4 := h4 hr
  have h8 : (AtBirth c t.1 a ∧ freshAt x a = some true) ↔ (AtBirth c' t.1 a' ∧ freshAt x' a' = some true) :=
    ⟨birth_mate K hx hx' hM, birth_mate K.symm hx' hx (mate_symm K.form hM)⟩
  have h6 : (rimPos x a y.1.1 < sourceAt x a ∧ ¬ (AtBirth c t.1 a ∧ freshAt x a = some true)) ↔
      (rimPos x' a' y'.1.1 < sourceAt x' a' ∧ ¬ (AtBirth c' t.1 a' ∧ freshAt x' a' = some true)) := by
    rw [← h8]
    by_cases h7 : AtBirth c t.1 a ∧ freshAt x a = some true
    · simp only [h7, and_self, not_true_eq_false, and_false]
    · simp only [h7, not_false_eq_true, and_true]; exact (h4 h7).1
  have h9 : a = adr c t ↔ a' = adr c' t := mate_inj K.form hM (K.adr i2)
  unfold base
  simp only [h6, h9, h2, hA]

omit hx hx' in
theorem cross_mate (hy : y ∈ Comm c s t x P m) (h3 : SameType2 c x c' x' t y.1.1 y'.1.1) (hA : A ↔ A') (hB : AtBirth c t.1 (adr c t) → A) (hr : y.1.1 ∈ rim x (adr c t)) :
    P1886.Cross c t A x y ↔ P1886.Cross c' t A' x' y' := by
  have i2 := port_lt (mem_comm.1 hy).2.1
  unfold P1886.Cross
  rw [← hA]
  refine and_congr_right fun h => ?_
  rw [((h3 _ _ (K.adr i2) List.prefix_rfl).2 hr fun h' => h (hB h'.1)).2]

/-- No rim in one code, no rim in the other one. -/
theorem off_mate (hS' : (∃ a0 Z, First c' s t a0 Z) ∨ Off c' s t) (hO : Off c s t) (hy : y ∈ Comm c s t x P m) (hy' : y' ∈ Comm c' s t x' P' m') (h3 : SameType2 c x c' x' t y.1.1 y'.1.1) : Off c' s t := by
  refine hS'.resolve_left fun ⟨a0, Z, F⟩ => ?_
  have i2 := port_lt (mem_comm.1 hy).2.1
  obtain ⟨T, hT⟩ := F.read x' P' m' hx'
  have hM := mate_symm K.symm.form (mate_prefix K.symm.form (mate_symm K.form (K.adr i2)) F.pre)
  have hpre := (prefix_iff K.form (K.adr i2) hM).2 F.pre
  exact hO x P m hx y hy _ hpre ((h3 _ _ hM hpre).1.2 (hT y' hy').1)
end mates

/-- **The clause on two codes.** -/
theorem honest2_of (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hSh : Shadow2 c c') (hSh' : Shadow c') (hP : Plain c) (hP' : Plain c')
    (hR : ∀ a a', Mate c c' a a' → Rims2 c x P m c' x' P' m' a a') (hR' : ∀ a a', Mate c' c a a' → Rims2 c' x' P' m' c x P m a a') (hL : Loose c x P m) : Honest2 c x P m c' x' P' m' := by
  intro s t rev hp hrev y hy w hw hv y' hy' w' hw' n1 n2
  obtain ⟨e1, e2, e3⟩ := hSh s t hp _ _ _ _ _ _ hx hx' y hy y' hy' n1
  obtain ⟨f1, f2, f3⟩ := hSh s t hp _ _ _ _ _ _ hx hx' w hw w' hw' n2
  have i2 := port_lt (mem_comm.1 hy).2.1
  have eqv : ∀ {c x P m}, Plain c → c.Realized x P m → ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, y.1.2 = w.1.2 → y = w := fun hP hx y hy w hw h =>
    let ⟨p1, _, p3, _⟩ := hP s t hp _ _ _ hx; comm_eq p1 p3 hy hw h
  have zero : (∀ y ∈ Comm c s t x P m, y.2.2 = 0) → pairValue rev y' = pairValue rev w' := fun h0 => by
    have e : y = w := by
      refine eqv hP hx y hy w hw ?_
      unfold pairValue at hv
      rw [h0 y hy, h0 w hw] at hv
      cases rev <;> simp at hv <;> omega
    subst e
    rw [eqv hP' hx' y' hy' w' hw' (end_pos hP' hp hx' hy' (e2.1 (h0 y hy)) fun r l => (n1 r l).symm.trans (n2 r l))]
  rcases hrev with rfl | h
  swap
  · exact zero h
  rcases hL s t hp ⟨y, hy⟩ with h | ⟨hb, hO | ⟨a0, l, Z, A, X, hZ, hA, hF⟩⟩
  · exact zero h
  · have hb' : ∀ a ε, (P866.reqs c')[t.1]? ≠ some (.bridge a ε) := fun a ε h => by
      obtain ⟨r', h1, h2, -⟩ := form_get K.symm.form h
      cases r' <;> first | exact h2.elim | exact hb _ _ h1
    exact off_const (off_mate K hx hx' ((first_or2 K.steady' hp).imp (fun ⟨a, Z, h⟩ => ⟨a, Z, h.1⟩) id) hO hy hy' e3) hp hx' hP' hb' y' hy' w' hw'
  have hb' : ∀ a ε, (P866.reqs c')[t.1]? ≠ some (.bridge a ε) := fun a ε h => by
    obtain ⟨r', h1, h2, -⟩ := form_get K.symm.form h
    cases r' <;> first | exact h2.elim | exact hb _ _ h1
  have sym3 : ∀ {y y'}, SameType2 c x c' x' t y y' → ∀ a a', Mate c c' a a' → a <+: adr c t → (y ∈ rim x a ↔ y' ∈ rim x' a') := fun h a a' h1 h2 => (h a a' h1 h2).1
  obtain ⟨r', hr', -⟩ := form_get K.form (List.getElem?_eq_getElem i2)
  have hm' := consumer_moves hp hx' hy' hr'
  -- the way of the second code
  obtain ⟨a0', Z', F', hZ'⟩ : ∃ a0' Z', First c' s t a0' Z' ∧ (Z' → ∀ x P m, c'.Realized x P m → ∀ y ∈ Comm c' s t x P m, (y.1.2 : ℤ) < rimLen x a0') := by
    refine (first_or2 K.steady' hp).resolve_right fun hO => ?_
    obtain ⟨T, hT⟩ := X.first.read x P m hx
    have hM := mate_prefix K.form (K.adr i2) X.first.pre
    exact hO x' P' m' hx' y' hy' _ ((prefix_iff K.form (K.adr i2) hM).1 X.first.pre) ((sym3 e3 _ _ hM X.first.pre).1 (hT y hy).1)
  obtain ⟨l', hW'⟩ := way_of (F'.under hp hx' hy')
  have hAA : A ↔ firstAt x' P' m' (P865.reqs c') t.1 = 0 := hA.trans
    ⟨zero_mate K hx hx' (List.getElem?_eq_getElem i2) (consumer_moves hp hx hy (List.getElem?_eq_getElem i2)), zero_mate K.symm hx' hx hr' hm'⟩
  have X' : Ctx c' s t a0' l' Z' (firstAt x' P' m' (P865.reqs c') t.1 = 0) := by
    refine ⟨hp, F', hW', fun h => P1886.first_start h, known_of hr' List.prefix_rfl, fun x P m hx => ?_⟩
    exact eat hP' hp hx hr' (fun a ε h => hb' a ε (by rw [← h]; exact hr')) (P1886.same_zero K.steady' hx' hx hr' hm') fun y hy => (way_rims F' hp hx hW' hy List.prefix_rfl).2 List.mem_cons_self
  -- the ways are partners
  have way : ∀ {a a'}, Mate c c' a a' → a <+: adr c t → (a ∈ adr c t :: l ↔ a' ∈ adr c' t :: l') := fun {a a'} hM ha => by
    rw [← way_rims X.first hp hx X.way hy ha, sym3 e3 _ _ hM ha, way_rims F' hp hx' hW' hy' ((prefix_iff K.form (K.adr i2) hM).1 ha)]
  have hM0 : Mate c c' a0 a0' := by
    have hM := mate_prefix K.form (K.adr i2) X.first.pre
    have g1 := (way hM X.first.pre).1 ((X.way.mem _).2 ⟨X.first.pre, le_rfl⟩)
    have hN := mate_symm K.symm.form (mate_prefix K.symm.form (mate_symm K.form (K.adr i2)) F'.pre)
    have hpre := (prefix_iff K.form (K.adr i2) hN).2 F'.pre
    have g2 := (way hN hpre).2 ((hW'.mem _).2 ⟨F'.pre, le_rfl⟩)
    have k1 := ((hW'.mem _).1 g1).2
    have k2 := ((X.way.mem _).1 g2).2
    rw [mate_length K.form hM] at k1
    rw [← mate_length K.form hN] at k2
    have : (adr c' t).take a0.length = a0' := by
      rw [List.prefix_iff_eq_take.1 F'.pre]; congr 1; omega
    rwa [this] at hM
  have pass' : ∀ y1 ∈ Comm c' s t x' P' m', ∀ w1 ∈ Comm c' s t x' P' m', P1801.Near c' s x' P' m' y1.1.2 x' P' m' w1.1.2 → pairValue (P1684.nat s.2.2 t.2.2) y1 = pairValue (P1684.nat s.2.2 t.2.2) w1 := fun y1 h1 w1 h2 h3 =>
    let ⟨k1, k2, k3⟩ := hSh' s t hp _ _ _ _ _ _ hx' hx' y1 h1 w1 h2 h3
    let ⟨g1, g2⟩ := X'.pass K.steady' hx' hx' h1 k1 k2 k3
    X'.value_eq hx' h1 h2 g1 g2
  rcases X.weights hx hF hy hw hv with h | ⟨h1, h2, h3⟩
  · have e : y = w := by
      obtain ⟨p1, p2, p3, -⟩ := hP s t hp _ _ _ hx
      exact comm_eq p1 p3 hy hw (congrArg Prod.snd (once p2 (mem_comm.1 hy).1 (mem_comm.1 hw).1 h))
    subst e
    exact pass' y' hy' w' hw' fun r l => (n1 r l).symm.trans (n2 r l)
  have rimy : ∀ {y}, y ∈ Comm c s t x P m → ∀ a ∈ adr c t :: l, a <+: adr c t ∧ y.1.1 ∈ rim x a := fun hy a ha => X.rims hx hy ha
  have cr : ¬ P1886.Cross c' t (firstAt x' P' m' (P865.reqs c') t.1 = 0) x' y' := fun h => h1 ((cross_mate K hy e3 hAA X.birth (rimy hy _ List.mem_cons_self).2).2 h)
  have cr' : ¬ P1886.Cross c' t (firstAt x' P' m' (P865.reqs c') t.1 = 0) x' w' := fun h => h2 ((cross_mate K hw f3 hAA X.birth (rimy hw _ List.mem_cons_self).2).2 h)
  refine X'.value_eq hx' hy' hw' (fun a' ha' => ?_) (iff_of_false cr cr')
  have ha1 := ((hW'.mem _).1 ha').1
  have hM := mate_symm K.symm.form (mate_prefix K.symm.form (mate_symm K.form (K.adr i2)) ha1)
  have hpre := (prefix_iff K.form (K.adr i2) hM).2 ha1
  have ha := (way hM hpre).2 ha'
  have E := h3 _ ha
  unfold wt at E ⊢
  rw [base_mate K hx hx' hy e2 e3 hAA hM hpre (rimy hy _ ha).2, base_mate K hx hx' hw f2 f3 hAA hM hpre (rimy hw _ ha).2] at E
  simp only [mate_inj K.form hM hM0, e1, f1] at E
  by_cases h0 : a' = a0'
  swap
  · simpa only [h0, false_and, ite_false] using E
  have tz : ∀ {u v u' v'}, u ∈ Comm c s t x P m → v ∈ Comm c s t x P m → u' ∈ Comm c' s t x' P' m' → v' ∈ Comm c' s t x' P' m' → Near2 c x P m c' x' P' m' s u.1.2 u'.1.2 →
      Near2 c x P m c' x' P' m' s v.1.2 v'.1.2 → (u.1.2 = 0 ↔ u'.1.2 = 0) → (v.1.2 = 0 ↔ v'.1.2 = 0) → u'.1.2 = 0 → v'.1.2 ≠ 0 → (Z ↔ Z') := by
    intro u v u' v' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    constructor
    · intro hz; by_contra hz'
      exact turn_mate hp hx hx' X.first hZ F' (hR' _ _ (mate_symm K.form hM0)) g1 g2 g3 g4 g5 g6 (g7.2 g9) g9 (g8.not.2 g10) g10 hz hz'
    · intro hz; by_contra hz'
      exact turn_mate hp hx' hx F' hZ' X.first (hR _ _ hM0) g3 g4 g1 g2 g5.symm g6.symm g9 (g7.2 g9) g10 (g8.not.2 g10) hz hz'
  by_cases h4 : y'.1.2 = 0 <;> by_cases h5 : w'.1.2 = 0
  · simp only [h4, h5] at E ⊢; linarith
  · simpa only [tz hy hw hy' hw' n1 n2 e1 f1 h4 h5] using E
  · simpa only [tz hw hy hw' hy' n2 n1 f1 e1 h5 h4] using E
  · simp only [h4, h5, and_false, ite_false] at E ⊢; exact E

/-- **The perimeters are free from some size on.** After `P1886.fair_ev`. -/
theorem loose_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : P1801.AtStable fun c x P m => Plain c → Loose c x P m := by
  intro Ω _ p hp hm
  filter_upwards [P1801.nice_ae hT hF hp hm] with ω a1
  filter_upwards [a1] with m b1 c hR hN hS
  obtain ⟨G, -⟩ := b1 c hR
  by_cases hP : Plain c
  swap
  · exact .of_forall fun j h => (hP h).elim
  have one : ∀ s t, Ports s t → ∀ᶠ j in atTop, (∃ y, y ∈ Comm c s t (p.finite j ω) (p.scale j) m) → (∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.2.2 = 0) ∨ (∀ a ε, (P865.reqs c)[t.1]? ≠ some (.bridge a ε)) ∧
      (Off c s t ∨ ∃ a0 l Z A, Ctx c s t a0 l Z A ∧ (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, (y.1.2 : ℤ) < rimLen x a0) ∧
        (A ↔ firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) t.1 = 0) ∧ Free c t (adr c t :: l) A (p.finite j ω) (p.scale j) m) := by
    intro s t hp
    by_cases hf : ∃ᶠ j in atTop, ∃ y, y ∈ Comm c s t (p.finite j ω) (p.scale j) m
    swap
    · filter_upwards [not_frequently.1 hf] with j hj h; exact (hj h).elim
    obtain ⟨j0, ⟨y0, hy0⟩, hx0⟩ := (hf.and_eventually hR).exists
    obtain ⟨r, hr, -, ha, hocc, -⟩ := comm_data hp hx0 hy0
    by_cases hb : ∃ a ε, r = .bridge a ε
    · obtain ⟨a, ε, rfl⟩ := hb
      filter_upwards [hR] with j hx _
      refine .inl fun y hy => ?_
      obtain ⟨_, _, _, _, _, _, _, h2, _⟩ := comm_data hp hx hy
      obtain ⟨-, -, -, -, h | ⟨-, h, -⟩⟩ := P1793.consumer_dep hx.1 hr hp.consumer_kind h2 (by simp)
      · exact (h.1 _ _ rfl).elim
      · exact h
    have hb' : ∀ a ε, (P865.reqs c)[t.1]? ≠ some (.bridge a ε) := fun a ε h => hb ⟨a, ε, Option.some.inj (hr.symm.trans h)⟩
    rcases first_or2 hS hp with ⟨a0, Z, F, hZ⟩ | hO
    swap
    · exact .of_forall fun j _ => .inr ⟨hb', .inl hO⟩
    obtain ⟨l, hW⟩ := way_of (F.under hp hx0 hy0)
    have hm := consumer_moves hp hx0 hy0 hr
    have X : Ctx c s t a0 l Z (firstAt (p.finite j0 ω) (p.scale j0) m (P866.reqs c) t.1 = 0) := by
      refine ⟨hp, F, hW, fun h => P1886.first_start h, ⟨r, List.mem_of_getElem? hr, ha ▸ List.prefix_rfl⟩, fun x P m hx => ?_⟩
      exact eat hP hp hx hr (fun a ε h => hb ⟨a, ε, h⟩) (P1886.same_zero hS hx0 hx hr hm) fun y hy => (way_rims F hp hx hW hy List.prefix_rfl).2 List.mem_cons_self
    filter_upwards [hR, P1886.free_ev G hR hN.chains hS X hf] with j hx hF _
    exact .inr ⟨hb', .inr ⟨a0, l, Z, _, X, hZ, P1886.same_zero hS hx0 hx hr hm, hF⟩⟩
  have key : ∀ᶠ j in atTop, ∀ i < (P865.reqs c).length, ∀ k < 2, ∀ i' < (P865.reqs c).length, ∀ k' < 2, (∃ y, y ∈ Comm c (i, true, k) (i', false, k') (p.finite j ω) (p.scale j) m) →
      (∀ y ∈ Comm c (i, true, k) (i', false, k') (p.finite j ω) (p.scale j) m, y.2.2 = 0) ∨ (∀ a ε, (P865.reqs c)[i']? ≠ some (.bridge a ε)) ∧
      (Off c (i, true, k) (i', false, k') ∨ ∃ a0 l Z A, Ctx c (i, true, k) (i', false, k') a0 l Z A ∧
        (Z → ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c (i, true, k) (i', false, k') x P m, (y.1.2 : ℤ) < rimLen x a0) ∧
        (A ↔ firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i' = 0) ∧ Free c (i', false, k') (adr c (i', false, k') :: l) A (p.finite j ω) (p.scale j) m) :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k hk => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' hk' => by
        have hk : k < 2 := hk
        have hk' : k' < 2 := hk'
        exact one (i, true, k) (i', false, k') ⟨rfl, rfl, (show k = 0 ∨ k = 1 by omega), (show k' = 0 ∨ k' = 1 by omega)⟩
  filter_upwards [key] with j hj _
  rintro ⟨i, o, k⟩ ⟨i', o', k'⟩ hp ⟨y, hy⟩
  obtain ⟨h1, h2, h3, h4⟩ := id hp
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  obtain ⟨g1, g2, -⟩ := mem_comm.1 hy
  exact hj i (port_lt g1) k (by omega) i' (port_lt g2) k' (by omega) ⟨y, hy⟩

end CriticalFK.P2070
