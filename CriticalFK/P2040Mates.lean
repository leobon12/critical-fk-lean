import CriticalFK.P2040Pair

/-! P2040, part 4: **reference times** (`exists_ref`): two mates which meet in P run together from the last marker on, or from their sources on; what one sees up to there in O (`key`) is the same for
both, and in one exploration it determines the caller and the way up to there (`key_inj`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)
open P2042 (Two)

/-- All facts on one exploration. -/
structure Sound (w : Full) (V : Visits) : Prop where
  good : Good w V
  loops : LoopFacts w V
  cuts : CutFacts w V
  tame : TameFacts w V
  source : SourceFacts w V
  once : P2058.Once w V
  single : P2058.Single w V

section curve
variable {f : ℝ≥0 → Sph} {L : ℝ≥0∞}

theorem low {v a : ℝ≥0} (h : v ≤ a) (ha : (a : ℝ≥0∞) < L) : (v : ℝ≥0∞) < L := P2042.lt_life h ha

/-- A curve which comes from outside of O₁ into O₁ shows a point of O outside of O₁. -/
theorem leave (hf : ContinuousOn f {u | (u : ℝ≥0∞) < L}) {O₁ O : Window} (h : Inside O₁ O) {c a : ℝ≥0} (hca : c ≤ a) (ha : (a : ℝ≥0∞) < L)
    (hc : f c ∉ onSphere O₁) (haO : f a ∈ onSphere O₁) : ∃ x ∈ Icc c a, f x ∈ onSphere O ∧ f x ∉ onSphere O₁ := by
  by_contra! k
  have hp : IsPreconnected (f '' Icc c a) := isPreconnected_Icc.image _ (hf.mono fun x hx => low hx.2 ha)
  have hn : (f '' Icc c a ∩ onSphere O₁).Nonempty := ⟨f a, mem_image_of_mem f ⟨hca, le_rfl⟩, haO⟩
  have := hp.subset_left_of_subset_union (open_on O₁) isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hh : f x ∈ closure (onSphere O₁)
    · exact Or.inl (k x hx (closure_on h hh))
    · exact Or.inr hh) hn
  exact hc (this (mem_image_of_mem f ⟨le_rfl, hca⟩))

/-- Just before a positive time the curve is in the open window too. -/
theorem before (hf : ContinuousOn f {u | (u : ℝ≥0∞) < L}) {O : Window} {a : ℝ≥0} (h0 : 0 < a) (ha : (a : ℝ≥0∞) < L) (haO : f a ∈ onSphere O) :
    ∃ q < a, ∀ x ∈ Icc q a, f x ∈ onSphere O := by
  have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < L} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 : ∀ᶠ y in 𝓝 a, f y ∈ onSphere O := (hf.continuousAt (ho.mem_nhds ha)).preimage_mem_nhds ((open_on O).mem_nhds haO)
  obtain ⟨q, hq, hs⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, h0⟩
  obtain ⟨q', h2, h3⟩ := exists_between hq
  exact ⟨q', h3, fun x hx => hs ⟨h2.trans_le hx.1, hx.2⟩⟩
end curve

theorem before_iff (D : Data) (n j : ℕ) (x y : Sph) : Before D n j x y ↔ P2042.Bef (life D n j) (track D n j) x y := Iff.rfl

theorem two_of {O : Window} {w w' : Full} {V V' : Visits} (l : Level w V) (l' : Level w' V') {n j m k : ℕ} {r ρ : ℝ≥0} (M : Mates O w.2 V n j r w'.2 V' m k ρ) :
    Two (life w.2 n j) (life w'.2 m k) (track w.2 n j) (track w'.2 m k) (onSphere O) r ρ :=
  ⟨l.inj n M.left j, l'.inj m M.right k, M.alive, M.alive', M.point, M.past⟩

theorem mates_symm {O : Window} {D E : Data} {V V' : Visits} {n j m k : ℕ} {r ρ : ℝ≥0} (M : Mates O D V n j r E V' m k ρ) : Mates O E V' m k ρ D V n j r :=
  ⟨M.right, M.left, look_symm M.look, M.alive', M.alive, M.point.symm, by rw [← M.point]; exact M.inside, by
    rw [← M.point]; exact fun x hx y hy => (M.past x hx y hy).symm⟩

section two
variable {P O₁ O₂ O₃ O X W : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {r ρ : ℝ≥0}

/-- A time not later than u with a point in O has a partner not later than γ. -/
theorem partner {T T' : ℝ≥0 → Sph} {L L' : ℝ≥0∞} {O : Set Sph} (h : Two L L' T T' O r ρ) {v u γ : ℝ≥0} (hv : v ≤ u) (hu : u ≤ r) (hγ : γ ≤ ρ) (e : T u = T' γ) (hO : T u ∈ O) (hvO : T v ∈ O) :
    ∃ v' ≤ γ, T v = T' v' ∧ (v < u → v' < γ) := by
  obtain ⟨s, t, a1, a2, a3, a4⟩ := h.pair hv hu hvO hO
  have : t = γ := h.inj' (low a2 h.alive') (low hγ h.alive') (a4.trans e)
  subst this
  refine ⟨s, a1, a3.symm, fun hl => lt_of_le_of_ne a1 fun k => hl.ne ?_⟩
  subst k
  exact h.inj (low (hv.trans hu) h.alive) (low hu h.alive) (a3.symm.trans a4)

/-- Positive times have positive partners. -/
theorem partner_pos (hf : ContinuousOn (track w.2 n j) {u | (u : ℝ≥0∞) < life w.2 n j})
    (h : Two (life w.2 n j) (life w'.2 m k) (track w.2 n j) (track w'.2 m k) (onSphere O) r ρ) {v v' : ℝ≥0} (h0 : 0 < v) (hv : v ≤ r) (hv' : v' ≤ ρ)
    (e : track w.2 n j v = track w'.2 m k v') (hO : track w.2 n j v ∈ onSphere O) : 0 < v' := by
  obtain ⟨q, q1, q2⟩ := before hf h0 (low hv h.alive) hO
  obtain ⟨q', -, -, b⟩ := partner h q1.le hv hv' e hO (q2 q ⟨le_rfl, q1.le⟩)
  exact zero_le.trans_lt (b q1)

theorem key_eq (l : Level w V) (l' : Level w' V') (M : Mates O w.2 V n j r w'.2 V' m k ρ) {a b : ℝ≥0} (ha : a ≤ r) (hb : b ≤ ρ)
    (e : track w.2 n j a = track w'.2 m k b) (hO : track w.2 n j a ∈ onSphere O) : key O w.2 n j a = key O w'.2 m k b := by
  have half : ∀ {w w' : Full} {V V' : Visits} {n j m k : ℕ} {r ρ : ℝ≥0}, Level w V → Level w' V' → Mates O w.2 V n j r w'.2 V' m k ρ → ∀ {a b : ℝ≥0}, a ≤ r → b ≤ ρ →
      track w.2 n j a = track w'.2 m k b → track w.2 n j a ∈ onSphere O → ∀ x ∈ onSphere O, ∀ y ∈ onSphere O, Before w.2 n j x y → Before w.2 n j y (track w.2 n j a) →
        Before w'.2 m k x y ∧ Before w'.2 m k y (track w'.2 m k b) := by
    intro w w' V V' n j m k r ρ l l' M a b ha hb e hO x hx y hy h1 h2
    have pz : Before w.2 n j (track w.2 n j a) (track w.2 n j r) := ⟨a, r, ha, M.alive, rfl, rfl⟩
    have yz : Before w.2 n j y (track w.2 n j r) := by
      obtain ⟨v, v', a1, a2, a3, a4⟩ := h2
      have : v' = a := l.inj n M.left j a2 (low ha M.alive) a4
      exact ⟨v, r, (this ▸ a1).trans ha, M.alive, a3, rfl⟩
    refine ⟨((M.past x hx y hy).1 ⟨h1, yz⟩).1, ?_⟩
    rw [← e]; exact ((M.past y hy _ hO).1 ⟨h2, pz⟩).1
  unfold key
  refine Prod.ext M.look.1 (Prod.ext ?_ ?_)
  · unfold inner
    by_cases hi : S11.InternalCaller (K13.caller w.2.1 n) (points O)
    · have hs := M.look.2 (Or.inl hi)
      have hi' : S11.InternalCaller (K13.caller w'.2.1 m) (points O) := by unfold S11.InternalCaller; rw [← hs.1]; exact hi
      obtain ⟨h1, h2, h3, h4⟩ := hs
      rw [ite_eq_left hi, ite_eq_left hi', h1, h2, h3, h4]
    · have hi' : ¬S11.InternalCaller (K13.caller w'.2.1 m) (points O) := fun hh => hi (by
        have hs := M.look.2 (Or.inr hh); unfold S11.InternalCaller; rw [hs.1]; exact hh)
      rw [ite_eq_right hi, ite_eq_right hi']
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy, h1, h2⟩
      obtain ⟨h3, h4⟩ := half l l' M ha hb e hO x hx y hy h1 h2
      exact ⟨hx, hy, h3, h4⟩
    · rintro ⟨hx, hy, h1, h2⟩
      obtain ⟨h3, h4⟩ := half l' l (mates_symm M) hb ha e.symm (e ▸ hO) x hx y hy h1 h2
      exact ⟨hx, hy, h3, h4⟩

/-- **The key determines the caller and the way.** -/
theorem key_inj (S : Sound w V) (hn : Visited V n) (hm : Visited V m) {a b : ℝ≥0} (ha : (a : ℝ≥0∞) < life w.2 n j) (hb : (b : ℝ≥0∞) < life w.2 m k)
    (haO : track w.2 n j a ∈ onSphere O) (hbO : track w.2 m k b ∈ onSphere O) (e : key O w.2 n j a = key O w.2 m k b) :
    n = m ∧ a = b ∧ ∀ q ≤ a, track w.2 n j q = track w.2 m k q := by
  have l := S.good.level
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun p => p.2.1) e
  have e3 := Set.ext_iff.1 (congrArg (fun p => p.2.2) e)
  have past : ∀ x ∈ onSphere O, ∀ y ∈ onSphere O, (Before w.2 n j x y ∧ Before w.2 n j y (track w.2 n j a)) ↔ (Before w.2 m k x y ∧ Before w.2 m k y (track w.2 m k b)) := fun x hx y hy => by
    have := e3 (x, y)
    exact ⟨fun h => (this.1 ⟨hx, hy, h⟩).2.2, fun h => (this.2 ⟨hx, hy, h⟩).2.2⟩
  have hL : Look O w.2 n w.2 m := by
    refine ⟨e1, ?_⟩
    simp only [key, inner] at e2
    rintro (hi | hi)
    · rw [ite_eq_left hi] at e2
      split_ifs at e2 with hh
      have := Option.some.inj e2
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    · rw [ite_eq_left hi] at e2
      split_ifs at e2 with hh
      have := Option.some.inj e2
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have refl : ∀ {n j : ℕ} {a : ℝ≥0}, (a : ℝ≥0∞) < life w.2 n j → Before w.2 n j (track w.2 n j a) (track w.2 n j a) := fun h => ⟨_, _, le_rfl, h, rfl, rfl⟩
  have pt : track w.2 n j a = track w.2 m k b := by
    obtain ⟨-, v, v', c1, c2, c3, c4⟩ := (past _ haO _ haO).1 ⟨refl ha, refl ha⟩
    obtain ⟨-, x, x', d1, d2, d3, d4⟩ := (past _ hbO _ hbO).2 ⟨refl hb, refl hb⟩
    obtain rfl := l.inj n hn j d2 ha d4
    obtain rfl := l.inj m hm k c2 hb c4
    -- the point of a is before the point of b in both, and conversely
    obtain ⟨⟨y, y', f1, f2, f3, f4⟩, -⟩ := (past _ hbO _ haO).1 ⟨⟨x, x', d1, d2, d3, rfl⟩, refl ha⟩
    obtain rfl := l.inj m hm k (low f1 f2) hb f3
    obtain rfl := l.inj m hm k f2 (low c1 hb) (f4.trans c3.symm)
    rw [le_antisymm f1 c1] at f3 ⊢; exact f4.symm
  have T : Two (life w.2 n j) (life w.2 m k) (track w.2 n j) (track w.2 m k) (onSphere O) a b :=
    ⟨l.inj n hn j, l.inj m hm k, ha, hb, pt, fun x hx y hy => by have := past x hx y hy; rw [← pt] at this; exact this⟩
  have nm : n = m := by
    rcases eq_or_ne a 0 with h0 | h0
    · have hb0 : b = 0 := by
        by_contra hne
        exact (partner_pos (l.cont m hm k) T.symm (pos_iff_ne_zero.2 hne) le_rfl le_rfl pt.symm hbO).ne' h0
      subst h0; subst hb0
      exact S.source n m hn hm j k pt
    · obtain ⟨q, q1, q2⟩ := before (l.cont n hn j) (pos_iff_ne_zero.2 h0) ha haO
      refine S.single O n m hn hm hL j k q a q1 ha fun x hx => ⟨q2 x hx, ?_⟩
      obtain ⟨x', x1, x2, -⟩ := partner T hx.2 le_rfl le_rfl pt haO (q2 x hx)
      exact ⟨x', low x1 hb, x2.symm⟩
  subst nm
  obtain ⟨h1, h2⟩ := S.once n hn j k a b ha hb pt
  refine ⟨rfl, h1, fun q hq => ?_⟩
  rcases hq.eq_or_lt with h | h
  · rw [h, pt, h1]
  · exact (h2 q h q le_rfl).1

/-- The same way gives the same picture and the same ways to hang together. -/
theorem state_eq {a : ℝ≥0} (h : ∀ q ≤ a, track w.2 n j q = track w.2 n k q) :
    info O₁ O₂ X w.2 n j a = info O₁ O₂ X w.2 n k a ∧ ways O₁ O₂ O₃ O X W w.2 n j a = ways O₁ O₂ O₃ O X W w.2 n k a := by
  have h1 : found w.2 n j a = found w.2 n k a := by
    ext A
    exact ⟨fun ⟨x, v, y, z⟩ => ⟨x, v, y, h v y ▸ z⟩, fun ⟨x, v, y, z⟩ => ⟨x, v, y, (h v y).symm ▸ z⟩⟩
  have h2 : hull w.2 n j a = hull w.2 n k a := by
    unfold hull; rw [h1, image_congr (show ∀ q ∈ Iic a, _ from h)]
  unfold info ways rest free
  rw [h2]
  exact ⟨rfl, rfl⟩

/-- **The reference times.** -/
theorem exists_ref (g : Level w V) (g' : Level w' V') (c : Wins P O₁ O₂ O₃ O X W) {M : Set Sph} (hM : M.Finite) (hM1 : M ⊆ onSphere O₁) (hMP : Disjoint M (onSphere P))
    (q : Marked M P O₁ w V) (H : Mates O w.2 V n j r w'.2 V' m k ρ) {u γ : ℝ≥0} (hu : u < r) (hγ : γ < ρ) (h0 : 0 < u) (h0' : 0 < γ)
    (e : track w.2 n j u = track w'.2 m k γ) (hP : track w.2 n j u ∈ onSphere P) :
    ∃ a b, Arc O₁ O w V n j a u w' V' m k b γ ∧ key O w.2 n j a = key O w'.2 m k b ∧
      ((Ref M P O₁ O w.2 n j a ∧ Ref M P O₁ O w'.2 m k b) ∨ (a = 0 ∧ b = 0 ∧ S11.InternalCaller (K13.caller w.2.1 n) (points O))) := by
  have T := two_of g g' H
  have hP' : track w'.2 m k γ ∈ onSphere P := e ▸ hP
  have huO := c.o0 hP
  have hγO := c.o0 hP'
  have ul := low hu.le H.alive
  have γl := low hγ.le H.alive'
  have ct := g.cont n H.left j
  have ct' := g'.cont m H.right k
  have mk : ∀ {a b : ℝ≥0}, a < u → b < γ → track w.2 n j a = track w'.2 m k b → (∀ v ∈ Icc a u, track w.2 n j v ∈ onSphere O₁) → Arc O₁ O w V n j a u w' V' m k b γ :=
    fun {a b} h1 h2 h3 h4 => ⟨H.left, H.right, H.look, h1, h2, ul, γl, h4, T.forth hu.le hγ.le h3 e h2.le fun x hx => c.o1 (h4 x hx),
      T.back (open_on O) ct ct' h1.le hu.le h2.le hγ.le h3 e fun x hx => c.o1 (h4 x hx), h3, e⟩
  by_cases hout : ∃ a₀ ≤ u, track w.2 n j a₀ ∉ onSphere O₁
  · obtain ⟨a₀, h1, h2⟩ := hout
    let E : Set ℝ≥0 := {v | v < u ∧ track w.2 n j v ∈ M}
    have notu : ∀ {v}, track w.2 n j v ∈ M → v ≠ u := fun hv hh => disjoint_left.1 hMP (hh ▸ hv) hP
    have hE : E.Finite := by
      refine Set.Finite.of_finite_image (f := track w.2 n j) (hM.subset ?_) fun x hx y hy hh => g.inj n H.left j (low hx.1.le ul) (low hy.1.le ul) hh
      rintro _ ⟨v, hv, rfl⟩; exact hv.2
    obtain ⟨v₁, v1, v2, v3⟩ := q n H.left j a₀ u h1 ul h2 hP
    obtain ⟨a, ⟨a1, a2⟩, a3⟩ := Set.exists_max_image E id hE ⟨v₁, lt_of_le_of_ne v2 (notu v3), v3⟩
    have ha0 : a₀ ≤ a := v1.trans (a3 v₁ ⟨lt_of_le_of_ne v2 (notu v3), v3⟩)
    have here : ∀ v ∈ Icc a u, track w.2 n j v ∈ onSphere O₁ := fun v hv => by
      by_contra hh
      obtain ⟨x, x1, x2, x3⟩ := q n H.left j v u hv.2 ul hh hP
      have : v = a := le_antisymm (x1.trans (a3 x ⟨lt_of_le_of_ne x2 (notu x3), x3⟩)) hv.1
      exact hh (this ▸ hM1 a2)
    have haO : track w.2 n j a ∈ onSphere O := c.o1 (hM1 a2)
    obtain ⟨b, b1, b2, b3⟩ := partner T a1.le hu.le hγ.le e huO haO
    have A := mk a1 (b3 a1) b2 here
    obtain ⟨x, x1, x2, x3⟩ := leave ct (c.h2 |> fun h => ⟨h.1, h.2.trans (subset_closure.trans (c.h3.2.trans (subset_closure.trans c.h4.2)))⟩ : Inside O₁ O) ha0 (low a1.le ul) h2 (hM1 a2)
    obtain ⟨x', x4, x5, -⟩ := partner T x1.2 (a1.le.trans hu.le) (b1.trans hγ.le) b2 haO x2
    refine ⟨a, b, A, key_eq g g' H (a1.le.trans hu.le) (b1.trans hγ.le) b2 haO, Or.inl ⟨⟨low a1.le ul, haO, Or.inl ⟨a2, a₀, ha0, u, a1.le, ul, h2, hP⟩⟩,
      ⟨low b1 γl, b2 ▸ haO, Or.inl ⟨b2 ▸ a2, x', x4, γ, b1, γl, x5 ▸ x3, hP'⟩⟩⟩⟩
  · push Not at hout
    have hout' : ∀ v ≤ γ, track w'.2 m k v ∈ onSphere O₁ := fun v hv => by
      by_contra hh
      obtain ⟨x, x1, x2, x3⟩ := leave ct' (c.h2 |> fun h => ⟨h.1, h.2.trans (subset_closure.trans (c.h3.2.trans (subset_closure.trans c.h4.2)))⟩ : Inside O₁ O) hv γl hh (e ▸ hout u le_rfl)
      obtain ⟨x', x4, x5, -⟩ := partner T.symm x1.2 hγ.le hu.le e.symm hγO x2
      exact x3 (x5 ▸ hout x' x4)
    have p0 : track w.2 n j 0 = track w'.2 m k 0 := by
      obtain ⟨b, b1, b2, -⟩ := partner T (zero_le (a := u)) hu.le hγ.le e huO (c.o1 (hout 0 zero_le))
      obtain ⟨a, a1, a2, -⟩ := partner T.symm (zero_le (a := γ)) hγ.le hu.le e.symm hγO (c.o1 (hout' 0 zero_le))
      have := T.mono (zero_le (a := a)) (a1.trans hu.le) (c.o1 (hout 0 zero_le)) (a2 ▸ c.o1 (hout' 0 zero_le)) (b1.trans hγ.le) zero_le b2.symm a2
      rw [b2, le_antisymm this zero_le]
    have A := mk h0 h0' p0 fun v hv => hout v hv.2
    refine ⟨0, 0, A, key_eq g g' H zero_le zero_le p0 (c.o1 (hout 0 zero_le)), ?_⟩
    by_cases hi : S11.InternalCaller (K13.caller w.2.1 n) (points O)
    · exact Or.inr ⟨rfl, rfl, hi⟩
    · have hi' : ¬S11.InternalCaller (K13.caller w'.2.1 m) (points O) := fun hh => hi (by
        have hs := H.look.2 (Or.inr hh); unfold S11.InternalCaller; rw [hs.1]; exact hh)
      exact Or.inl ⟨⟨low h0.le ul, c.o1 (hout 0 zero_le), Or.inr ⟨rfl, hout 0 zero_le, hi⟩⟩, ⟨low h0'.le γl, c.o1 (hout' 0 zero_le), Or.inr ⟨rfl, hout' 0 zero_le, hi'⟩⟩⟩

end two
end CriticalFK.P2040
