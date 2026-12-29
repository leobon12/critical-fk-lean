import CriticalFK.P2041Count
import CriticalFK.P2006Inner

/-! P2041, part 10: **`Breaks` for two copies** (`breaks_of`), from partners (`Strong`, `P2006.Inner`) and the two facts on one exploration `P2058.Once`, `P2058.Single`: the partner of the caller of
the first mate is the caller of the second (`partner_mate`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data)
open P1552 P1553
open P2006 (SameWay Live Inner)
open P2058 (Single)
open P2072 (Room)
open S11 (InternalCaller restrictCaller)

variable {w w' : Full} {V V' : Visits} {P O O₁ O₂ : Window} {G : Set Sph} {n j m k p k' : ℕ} {u r γ ρ : ℝ≥0}

theorem internal_congr {C C' : S11.UnroutedCaller} (h : S11.SameCaller C C') {U : Set ℂ} (hi : InternalCaller C U) : InternalCaller C' U := by
  unfold InternalCaller at *; rw [← h.1]; exact hi

theorem look_trans {D E F : Data} (h : Look O D n E m) (h' : Look O D n F p) : Look O E m F p := by
  refine ⟨h.1.symm.trans h'.1,fun hh => ?_⟩
  have key : InternalCaller (K13.caller D.1 n) (points O) := by
    rcases hh with hh | hh
    · have := h.2 (.inr hh)
      exact internal_congr ⟨this.1.symm,this.2.1.symm,this.2.2.1.symm,this.2.2.2.symm⟩ hh
    · have := h'.2 (.inr hh)
      exact internal_congr ⟨this.1.symm,this.2.1.symm,this.2.2.1.symm,this.2.2.2.symm⟩ hh
  have a := h.2 (.inl key)
  have b := h'.2 (.inl key)
  exact ⟨a.1.symm.trans b.1,a.2.1.symm.trans b.2.1,a.2.2.1.symm.trans b.2.2.1,a.2.2.2.symm.trans b.2.2.2⟩

/-- **The partner is the caller of the mate.** -/
theorem partner_mate (H : One w V) (H' : One w' V') (hS : Single w' V') (hPO : onSphere P ⊆ onSphere O) (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ)
    (hp : Visited V' p) (hl : Look O w.2 n w'.2 p) (h : SameWay O w.2 n j w'.2 p k') : m = p := by
  have hm := M.mates.right
  have hγ : (γ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast M.lt') M.mates.alive'
  obtain ⟨s,h1,-,h2⟩ := goes_on (H'.good.level.cont m hm k) hγ (M.point ▸ hPO M.inside)
  have g1 : γ < min s ρ := lt_min h1 M.lt'
  refine hS O m p hm hp (look_trans M.mates.look hl) k k' γ (min s ρ) g1 (lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) M.mates.alive') fun x hx => ?_
  have hO := h2 x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  refine ⟨hO,?_⟩
  have hr : track w'.2 m k x ∈ route w.2 n j := by
    rcases hx.1.eq_or_lt with e | e
    · subst e
      rw [← M.point]
      exact self_mem (lt_trans (by exact_mod_cast M.lt) M.mates.alive)
    · obtain ⟨u',-,h4,h5⟩ := later_two H' hPO (meet_symm M) (H.good.level.inj n M.mates.left j) e (hx.2.trans (min_le_right _ _)) hO
      rw [← h5]
      exact self_mem (lt_of_le_of_lt (by exact_mod_cast h4) M.mates.alive)
  exact route_iff.2 ((way_before H H' M.mates.left hp h hO hO).1 (route_iff.1 hr))

/-- A caller inside O₁ and its partner. -/
theorem akin_inner (R : Room (tr w)) (R' : Room (tr w')) (T : Tour w V) (T' : Tour w' V') (hO : points O ⊆ points O₁) (hO₁ : P598.Inside O₁ O₂)
    (hi : Inner O₁ w.2 w'.2) (hK : K13.SameLocal O₁ O₂ w.2 w'.2) (hK' : K13.SameLocal O₁ O₂ w'.2 w.2) (hn : Live w.2 n) (hin : InternalCaller (K13.caller w.2.1 n) (points O₁))
    {G P : Set Sph} : ∃ m, Live w'.2 m ∧ Look O w.2 n w'.2 m ∧ Akin P G O w.2 n w'.2 m := by
  obtain ⟨m,h1,h2,h3⟩ := hi n hn hin
  have hin' : InternalCaller (K13.caller w'.2.1 m) (points O₁) := internal_congr h2.same hin
  have t2 : P1896.Twin (K13.caller w'.2.1 m) (K13.caller w.2.1 n) := ⟨h2.node.symm,h2.kind.symm,h2.side.symm⟩
  have sub : pt '' closure (points O₁) ⊆ onSphere O₂ := image_mono hO₁.2
  refine ⟨m,h1,⟨h2.pattern O,fun _ => h2.same⟩,fun i => ⟨i,fun x _ y _ => (h3 i).2 x y⟩,fun x _ y _ => (h3 0).2 x y,⟨fun h => ?_,fun h => ?_⟩,.inl fun i x _ y _ => (h3 i).2 x y⟩
  · exact red_inner R R' T.1.roots T'.1.roots h1.1 h2 hO₁.1 hin (fun hs => hK.1.2.1 (hs.trans sub)) h
  · exact red_inner R' R T'.1.roots T.1.roots hn.1 t2 hO₁.1 hin' (fun hs => hK'.1.2.1 (hs.trans sub)) h

/-- **`Breaks` for two mates whose callers are akin.** -/
theorem breaks_akin (B : Between P O G) (H : One w V) (H' : One w' V') (M : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (A : Akin (onSphere P) G O w.2 n w'.2 m) {b b' : S12.Address}
    (hb : Covers w.2 V n j u b) (hb' : Covers w'.2 V' m k γ b') : ((V b).start = u ↔ (V' b').start = γ) ∧ (V b).positive = (V' b').positive ∧ (V b).up = (V' b').up := by
  have hPO : onSphere P ⊆ onSphere O := subset_closure.trans (B.left.trans (subset_closure.trans B.right))
  have hn := M.mates.left
  have hm := M.mates.right
  have h0 : u = 0 ↔ γ = 0 := ⟨zero_one H' H hPO M,zero_one H H' hPO (meet_symm M)⟩
  have hf : (V b).start = 0 ↔ (V' b').start = 0 := by
    rw [fresh_iff H hn hb, fresh_iff H' hm hb', beyond_two H H' hPO M A.zero]
  have hB : Break w.2 n j u ↔ Break w'.2 m k γ := A.rest.elim (break_all hPO H H' M) fun ⟨N,C⟩ => break_two B H H' M C
  refine ⟨?_,?_⟩
  · by_cases hu : u = 0
    · rw [h0.1 hu, hu]; exact hf
    · have hγ : γ ≠ 0 := fun h => hu (h0.2 h)
      rw [start_iff H hn hb (pos_iff_ne_zero.2 hu), start_iff H' hm hb' (pos_iff_ne_zero.2 hγ), hB]
  · obtain ⟨a1,a2⟩ := bits H b
    obtain ⟨c1,c2⟩ := bits H' b'
    rw [hb.1] at a2
    rw [hb'.1] at c2
    have hk : (K13.caller w.2.1 n).kind = (K13.caller w'.2.1 m).kind := congrArg S11.CellPattern.kind M.mates.look.1
    have hs : (K13.caller w.2.1 n).interiorSide = (K13.caller w'.2.1 m).interiorSide := congrArg S11.CellPattern.side M.mates.look.1
    by_cases hs0 : (V b).start = 0
    · obtain ⟨p1,p2⟩ := a2 hs0
      obtain ⟨q1,q2⟩ := c2 (hf.1 hs0)
      have hr : decide (n = red w.2) = decide (m = red w'.2) := decide_eq_decide.2 A.red
      exact ⟨by rw [p1, q1, hk],by rw [p2, q2, hk, hs, hr]⟩
    · obtain ⟨p1,p2⟩ := a1 hs0
      obtain ⟨q1,q2⟩ := c1 fun h => hs0 (hf.2 h)
      exact ⟨p1.trans q1.symm,p2.trans q2.symm⟩

/-- **`Breaks` for two copies.** -/
theorem breaks_of (B : Between P O G) (H : One w V) (H' : One w' V') (hS : Single w' V') (R : Room (tr w)) (R' : Room (tr w')) (hO : points O ⊆ points O₁) (hO₁ : P598.Inside O₁ O₂)
    (f : ∀ n, Visited V n ↔ Live w.2 n) (f' : ∀ n, Visited V' n ↔ Live w'.2 n) (hc : Strong (onSphere P) G O O₁ w.2 w'.2) (hi : Inner O₁ w.2 w'.2)
    (hK : K13.SameLocal O₁ O₂ w.2 w'.2) (hK' : K13.SameLocal O₁ O₂ w'.2 w.2) : Breaks P O w V w' V' := by
  have hPO : onSphere P ⊆ onSphere O := subset_closure.trans (B.left.trans (subset_closure.trans B.right))
  intro n j u r m k γ ρ M b b' hb hb'
  have hn := M.mates.left
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast M.lt) M.mates.alive
  obtain ⟨p,hp,hl,A⟩ : ∃ p, Live w'.2 p ∧ Look O w.2 n w'.2 p ∧ Akin (onSphere P) G O w.2 n w'.2 p := by
    by_cases h : InternalCaller (K13.caller w.2.1 n) (points O₁)
    · exact akin_inner R R' H.good.tour H'.good.tour hO hO₁ hi hK hK' ((f n).1 hn) h
    · obtain ⟨p,h1,h2,h3,h4⟩ := hc n ((f n).1 hn) h ⟨j,.inr ⟨_,hPO M.inside,(H.good.level.line n hn j _ _).1 ⟨u,u,le_rfl,hu,rfl,rfl⟩⟩⟩
      exact ⟨p,h1,⟨h3,fun hh => (hh.elim (fun hh => h (hh.trans hO)) fun hh => h2 (hh.trans hO)).elim⟩,h4⟩
  obtain ⟨k',hk'⟩ := A.ways j
  obtain rfl := partner_mate H H' hS hPO M ((f' p).2 hp) hl hk'
  exact breaks_akin B H H' M A hb hb'

end CriticalFK.P2041
#print axioms CriticalFK.P2041.breaks_of
