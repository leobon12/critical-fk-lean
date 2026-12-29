import CriticalFK.P2042Pair

/-! P2042, part 4: **two good explorations with one real field on U and the same jumps have the same readouts** (`readouts`). Deterministic; both goals follow from it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S05 S07 S11
open K13 (Met Data)
open P1552

/-- Two branches jump alike at the times t and s: same point, side and sign, and the same piece in W. -/
def Alike (W : Window) (D : Data) (n j : ℕ) (t : ℝ≥0) (E : Data) (m k : ℕ) (s : ℝ≥0) : Prop :=
  track D n j t = track E m k s ∧ ∀ σ, (0 < jump D n j σ t ↔ 0 < jump E m k σ s) ∧ (jump D n j σ t < 0 ↔ jump E m k σ s < 0) ∧
    (closure (piece D n j σ t) ⊆ onSphere W ↔ closure (piece E m k σ s) ⊆ onSphere W) ∧ closure (piece D n j σ t) ∩ onSphere W = closure (piece E m k σ s) ∩ onSphere W

theorem Alike.symm {W : Window} {D E : Data} {n j m k : ℕ} {t s : ℝ≥0} (h : Alike W D n j t E m k s) : Alike W E m k s D n j t :=
  ⟨h.1.symm, fun σ => ⟨(h.2 σ).1.symm, (h.2 σ).2.1.symm, (h.2 σ).2.2.1.symm, (h.2 σ).2.2.2.symm⟩⟩

theorem Alike.jump {W : Window} {D E : Data} {n j m k : ℕ} {t s : ℝ≥0} (h : Alike W D n j t E m k s) {σ : S07.Side} (hj : P1552.jump D n j σ t ≠ 0) : P1552.jump E m k σ s ≠ 0 := by
  obtain ⟨a, b, -⟩ := h.2 σ
  rcases lt_or_gt_of_ne hj with k | k
  · exact (b.1 k).ne
  · exact (a.1 k).ne'

/-- The jumps of an arc off the pieces which leave W are shared. -/
theorem shared {W U : Window} {D E : Data} {n j m k : ℕ} {a b c e : ℝ≥0} (C : Caller D n j) (C' : Caller E m k) (S : Soft (K13.branchOf D.1 n j)) (S' : Soft (K13.branchOf E.1 m k))
    (H : ∀ t ∈ Ioc a b, ∃ s ∈ Ioc c e, Alike W D n j t E m k s) (hWU : points W ⊆ points U) (he : (e : ℝ≥0∞) < life E m k) {F G : Finset (ℝ≥0 × S07.Side)}
    (hF : ∀ t ∈ Ioc a b, ∀ σ, IsJump (branchPath (K13.branchOf D.1 n j)) (t,σ) → ¬ closure (piece D n j σ t) ⊆ onSphere W → (t,σ) ∈ F)
    (hG : ∀ x ∈ G, ¬ closure (piece E m k x.2 x.1) ⊆ onSphere W) :
    SharedJumps (K13.branchOf D.1 n j) (K13.branchOf E.1 m k) (K13.quantum D.1 n).embed (K13.quantum E.1 m).embed a b c e U F G := by
  intro t σ ch ht hc hn
  obtain ⟨hj, -, hs⟩ := P229.component_jump C.matched hc
  have hW : closure (piece D n j σ t) ⊆ onSphere W := by by_contra k; exact hn (hF t ht σ hj k)
  obtain ⟨s, hs1, A⟩ := H t ht
  obtain ⟨b1, b2, b3, b4⟩ := A.2 σ
  have hW' := b3.1 hW
  have hj' : IsJump (branchPath (K13.branchOf E.1 m k)) (s,σ) := ⟨zero_le.trans_lt hs1.1, (ENNReal.coe_le_coe.2 hs1.2).trans_lt he, A.jump hj.2.2⟩
  obtain ⟨dh, hd⟩ := P229.component_some C'.matched hj'
  obtain ⟨-, -, hs'⟩ := P229.component_jump C'.matched hd
  obtain ⟨i, i1, -⟩ := P229.component_mem hc
  obtain ⟨i', i1', -⟩ := P229.component_mem hd
  have e1 : piece D n j σ t = piece E m k σ s := by
    have r1 := C.reg S i1
    have r2 := C'.reg S' i1'
    rw [← piece_some hc] at r1; rw [← piece_some hd] at r2
    refine r1.eq r2 ?_
    rwa [inter_eq_left.2 hW, inter_eq_left.2 hW'] at b4
  rw [P104.ball_eq]
  refine ⟨?_, s, hs1, fun k => hG _ k hW', dh, hd, A.1, ?_, ?_⟩
  · rw [← piece_some hc]; exact hW.trans (image_mono hWU)
  · have : ch.positive = true ↔ dh.positive = true := by rw [hs, hs']; exact b1
    exact Bool.eq_iff_iff.2 this
  · rw [← piece_some hc, ← piece_some hd, e1]

/-- **The pair lemma.** Only the second exploration needs shrinking pieces. -/
theorem readouts {U W P O : Window} {w : Full} {V : Visits} {w' : Full} {V' : Visits} (hWU : points W ⊆ points U) (hPW : points P ⊆ points W) (hPO : points P ⊆ points O)
    (C : ∀ n, Visited V n → ∀ j, Caller w.2 n j ∧ Soft (K13.branchOf w.2.1 n j)) (C' : ∀ n, Visited V' n → ∀ j, Caller w'.2 n j ∧ Firm (K13.branchOf w'.2.1 n j))
    (l : Level w V) (l' : Level w' V') (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1) (J : Jumps W P O w V w' V') : Readouts W P O w V w' V' := by
  intro n j r m k ρ M u h γ h' hr hρ e1 e2 hin
  obtain ⟨c, s⟩ := C n M.left j
  obtain ⟨c', f'⟩ := C' m M.right k
  have s' : Soft (K13.branchOf w'.2.1 m k) := f'.toSoft
  have T : Two (life w.2 n j) (life w'.2 m k) (track w.2 n j) (track w'.2 m k) (onSphere O) r ρ :=
    ⟨l.inj n M.left j, l'.inj m M.right k, M.alive, M.alive', M.point, M.past⟩
  have hO : ∀ x ∈ Icc u (u + h), track w.2 n j x ∈ onSphere O := fun x hx => image_mono hPO (hin x hx)
  have hu : u ≤ u + h := le_self_add
  have hγ : γ ≤ γ + h' := le_self_add
  have bk := T.back (P202.isOpen_onSphere O) (l.cont n M.left j) (l'.cont m M.right k) hu hr.le hγ hρ.le e1 e2 hO
  have fo := T.forth hr.le hρ.le e1 e2 hγ hO
  have hb : ((u + h : ℝ≥0) : ℝ≥0∞) < life w.2 n j := lt_life hr.le M.alive
  have he : ((γ + h' : ℝ≥0) : ℝ≥0∞) < life w'.2 m k := lt_life hρ.le M.alive'
  have al : ∀ t ∈ Icc u (u + h), ∀ x ∈ Icc γ (γ + h'), track w.2 n j t = track w'.2 m k x → 0 < t → 0 < x → Alike W w.2 n j t w'.2 m k x := fun t ht x hx e h1 h2 =>
    ⟨e, J n j t r m k x ρ ⟨M, ht.2.trans_lt hr, hx.2.trans_lt hρ, e, hin t ht⟩ h1 h2⟩
  have fo' : ∀ t ∈ Ioc u (u + h), ∃ x ∈ Ioc γ (γ + h'), Alike W w.2 n j t w'.2 m k x := fun t ht => by
    obtain ⟨x, hx, e⟩ := fo t (Ioc_subset_Icc_self ht)
    have hx1 : γ < x := lt_of_le_of_ne hx.1 fun k => ht.1.ne (T.inj (lt_life hu hb) (lt_life ht.2 hb) (by rw [e1, e, k]))
    exact ⟨x, ⟨hx1, hx.2⟩, al t (Ioc_subset_Icc_self ht) x hx e (zero_le.trans_lt ht.1) (zero_le.trans_lt hx1)⟩
  have bk' : ∀ x ∈ Ioc γ (γ + h'), ∃ t ∈ Ioc u (u + h), Alike W w'.2 m k x w.2 n j t := fun x hx => by
    obtain ⟨t, ht, e⟩ := bk x (Ioc_subset_Icc_self hx)
    have ht1 : u < t := lt_of_le_of_ne ht.1 fun k => hx.1.ne (T.inj' (lt_life hγ he) (lt_life hx.2 he) (by rw [← e1, ← e, k]))
    exact ⟨t, ⟨ht1, ht.2⟩, (al t ht x (Ioc_subset_Icc_self hx) e (zero_le.trans_lt ht1) (zero_le.trans_lt hx.1)).symm⟩
  -- the pieces which leave W
  let G₀ : Set (ℝ≥0 × S07.Side) := {x | x.1 ∈ Ioc γ (γ + h') ∧ IsJump (branchPath (K13.branchOf w'.2.1 m k)) x ∧ ¬ closure (piece w'.2 m k x.2 x.1) ⊆ onSphere W}
  let F₀ : Set (ℝ≥0 × S07.Side) := {x | x.1 ∈ Ioc u (u + h) ∧ IsJump (branchPath (K13.branchOf w.2.1 n j)) x ∧ ¬ closure (piece w.2 n j x.2 x.1) ⊆ onSphere W}
  have fG : G₀.Finite := by
    have hc : ContinuousOn (K13.branchOf w'.2.1 m k).exploration.geometry.trunk (Icc γ (γ + h')) := by
      refine (f'.nice.trunk.1.mono fun t ht => ⟨zero_le, ENNReal.le_toNNReal_of_coe_le (le_of_lt (lt_life ht.2 he)) f'.nice.dies.ne⟩).congr fun t ht => ?_
      exact (S07.completedTrunk_before _ t (lt_life ht.2 he)).symm
    refine (few c' f' (K := Icc γ (γ + h')) (isCompact_Icc.image_of_continuousOn hc) (W := W) fun x hx => ?_).subset fun x hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
    obtain ⟨t, ht, e⟩ := bk x hx
    rw [← e]; exact image_mono hPW (hin t ht)
  have fF : F₀.Finite := by
    have key : ∀ x ∈ F₀, ∃ y ∈ Ioc γ (γ + h'), Alike W w.2 n j x.1 w'.2 m k y := fun x hx => fo' x.1 hx.1
    choose! y y1 y2 using key
    refine Set.Finite.of_finite_image (f := fun x => (y x,x.2)) (fG.subset ?_) fun x hx x' hx' e => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨y1 x hx, ⟨zero_le.trans_lt (y1 x hx).1, lt_life (y1 x hx).2 he, (y2 x hx).jump hx.2.1.2.2⟩, fun k => hx.2.2 (((y2 x hx).2 x.2).2.2.1.2 k)⟩
    · have k1 : y x = y x' := congrArg Prod.fst e
      have k2 : x.2 = x'.2 := (Prod.ext_iff.1 e).2
      refine Prod.ext (T.inj (lt_life hx.1.2 hb) (lt_life hx'.1.2 hb) ?_) k2
      rw [(y2 x hx).1, (y2 x' hx').1, k1]
  have sh := shared (F := fF.toFinset) (G := fG.toFinset) c c' s s' fo' hWU he (fun t ht σ h1 h2 => fF.mem_toFinset.2 ⟨ht, h1, h2⟩) fun x hx => (fG.mem_toFinset.1 hx).2.2
  have sh' := shared (F := fG.toFinset) (G := fF.toFinset) c' c s' s bk' hWU hb (fun t ht σ h1 h2 => fG.mem_toFinset.2 ⟨ht, h1, h2⟩) fun x hx => (fF.mem_toFinset.1 hx).2.2
  obtain ⟨g1, g2⟩ := P229.segment_eq c.matched c'.matched s.recovery s'.recovery hu hγ hb he (c.sizes c' hL) (c'.sizes c hL.symm) c.apart c'.apart sh sh'
  rw [P229.elapsedClock_of hu (s.clock.1 _ hb), P229.elapsedClock_of hγ (s'.clock.1 _ he)] at g2
  refine ⟨NNReal.coe_injective (by push_cast at g2; linarith), fun σ hσ => ?_⟩
  have g3 := g1 σ
  unfold localIncrement at g3
  have z1 : ∀ x ∈ fF.toFinset, (if x.2 = σ ∧ x.1 ∈ Ioc u (u + h) then S07.sideJump (branchPath (K13.branchOf w.2.1 n j)) σ x.1 else 0) = 0 := fun x hx => by
    have hx := fF.mem_toFinset.1 hx
    refine ite_eq_right fun k => hx.2.2 ?_
    obtain ⟨t, a⟩ := x
    obtain rfl : a = σ := k.1
    exact hσ t hx.1 hx.2.1.2.2
  have z2 : ∀ x ∈ fG.toFinset, (if x.2 = σ ∧ x.1 ∈ Ioc γ (γ + h') then S07.sideJump (branchPath (K13.branchOf w'.2.1 m k)) σ x.1 else 0) = 0 := fun x hx => by
    have hx := fG.mem_toFinset.1 hx
    refine ite_eq_right fun k => hx.2.2 ?_
    obtain ⟨t, a⟩ := x
    obtain rfl : a = σ := k.1
    obtain ⟨t', ht', A⟩ := bk' t hx.1
    exact (A.2 a).2.2.1.2 (hσ t' ht' (A.jump hx.2.1.2.2))
  rw [Finset.sum_eq_zero z1, Finset.sum_eq_zero z2, sub_zero, sub_zero] at g3
  exact g3

end CriticalFK.P2042
#print axioms CriticalFK.P2042.readouts
