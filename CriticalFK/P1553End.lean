import CriticalFK.P1553Tail
import CriticalFK.P1553Partner

/-! P1553: **all ends of the first input in W are ends of the second** (`all_ends`), from the statements of the gaps for two copies. No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open P598 (nodeAt signOf sourceOf lifeOf sideOf BornAt SameChild SameEnd kid core rest perimOf)

theorem side_ix (σ : S07.Side) : ∃ k, sideIx k = σ := by
  cases σ
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- What is left of a cell, in words of the branch. -/
theorem rest_eq {w : Full} {V : Visits} (h : Good w V) (a : S12.Address) (s : ℝ≥0) :
    rest .marks w.1.1 a s = remnant w.2 (V a).caller (V a).goal ((V a).start + s) := by
  refine subset_antisymm (closure_minimal (iUnion₂_subset ?_) isClosed_closure) (closure_minimal (iUnion₂_subset ?_) isClosed_closure)
  · rintro i ⟨k,τ,hb,hτ⟩
    have hc := (h.births.born a i k τ).1 hb
    rw [h.births.core _ _ _ _ hc]
    exact piece_in ((add_lt_add_iff_left _).2 hτ) hc.1.1.2.1 hc.1.1.2.2
  · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
    obtain ⟨i,hc⟩ := h.births.all a x σ ⟨⟨zero_le.trans_lt h1,h2,h3⟩,lt_of_le_of_lt le_self_add h1⟩
    obtain ⟨k,rfl⟩ := side_ix σ
    obtain ⟨τ,rfl⟩ := exists_add_of_le (le_self_add.trans h1.le)
    refine subset_closure.trans ((h.births.core _ _ _ _ hc).superset.trans ?_)
    exact subset_closure.trans' (subset_biUnion_of_mem (s := {i | ∃ k τ, BornAt w.1.1 a i k τ ∧ s < τ}) (u := fun i => core .marks w.1.1 (kid a i))
      ⟨k,τ,(h.births.born a i k τ).2 hc,(add_lt_add_iff_left _).1 h1⟩)

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

/-- **A fresh child inside P** is a child of the other copy. -/
theorem fresh_child (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hR : Match W P O w V w' V') (hPO : onSphere P ⊆ onSphere O)
    (hPW : onSphere P ⊆ onSphere W) {a : S12.Address} {i : ℕ} (hc : core .marks w.1.1 (kid a i) ⊆ onSphere P) :
    ∃ b i', SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i') := by
  obtain ⟨⟨u,σ⟩,hcut,-⟩ := h.tour.1.children a i
  have hv : Visited V (V a).caller := ⟨a,rfl⟩
  have h0 : 0 < u := hcut.1.1.1
  have hl : (u : ℝ≥0∞) < life w.2 (V a).caller (V a).goal := hcut.1.1.2.1
  have hj : P1552.jump w.2 (V a).caller (V a).goal σ u ≠ 0 := hcut.1.1.2.2
  have hau : (V a).start < u := hcut.1.2
  rw [h.births.core _ _ _ _ hcut] at hc
  obtain ⟨r,hr,hrl,hrP⟩ := goes_on (h.level.cont _ hv (V a).goal) hl (hc (hF.pinch _ hv _ σ u h0 hl hj))
  have hzP := hrP r ⟨le_of_lt hr,le_rfl⟩
  obtain ⟨m,k,hm,hlook,hz',hpast⟩ := hR.curves _ hv _ _ hzP ((h.level.line _ hv _ _ _).1 ⟨r,r,le_rfl,hrl,rfl,rfl⟩)
  obtain ⟨-,ρ,-,hρ,-,hρz⟩ := (h'.level.line m hm k _ _).2 hz'
  have M : Mates O w.2 V (V a).caller (V a).goal r w'.2 V' m k ρ := ⟨hv,hm,hlook,hrl,hρ,hρz.symm,hPO hzP,fun x hx y hy => by
    simpa only [h.level.line _ hv, h'.level.line m hm k] using hpast x hx y hy⟩
  obtain ⟨γ,hγ⟩ := together h.level h'.level hR.readouts hPO M hr hrP
  obtain ⟨g,e⟩ := hγ 0 (by rwa [add_zero])
  rw [add_zero] at g
  rw [add_zero, add_zero] at e
  obtain ⟨b,hb⟩ := h'.coverings.covered m hm k γ (lt_trans (by exact_mod_cast g) hρ)
  have hme : Meet P O w.2 V (V a).caller (V a).goal u r w'.2 V' m k γ ρ := ⟨M,hr,g,e.symm,hrP u ⟨le_rfl,le_of_lt hr⟩⟩
  have ha := covers_self (V := V) a hau.le hr hrl
  have hbr := (hR.breaks _ _ _ _ _ _ _ _ hme a b ha hb).1
  obtain ⟨c1,c2,R,c3,c4,c5,c6⟩ := id hb
  have hlt : (V' b).start < γ := lt_of_le_of_ne c2 fun e => hau.ne (hbr.2 e)
  have hγ0 : 0 < γ := zero_le.trans_lt hlt
  obtain ⟨j1,j2,-⟩ := hR.jumps _ _ _ _ _ _ _ _ hme h0 hγ0 σ
  have hj' : P1552.jump w'.2 m (V' b).goal σ γ ≠ 0 := by
    rw [(((c6 γ c3.le).2 σ).2 hγ0).1, ne_iff_lt_or_gt, ← j1, ← j2]
    exact lt_or_gt_of_ne hj
  have hl' : (γ : ℝ≥0∞) < life w'.2 m (V' b).goal := lt_trans (by exact_mod_cast c3) c4
  rw [← c1] at hj' hl'
  obtain ⟨i',hi'⟩ := h'.births.all b γ σ ⟨⟨hγ0,hl',hj'⟩,hlt⟩
  exact ⟨b,i',hR.children _ _ _ _ _ _ _ _ hme a b ha hb σ i i' hcut hi' (hc.trans hPW)⟩

/-- **An address with a partner is the same end.** -/
theorem Partner.end (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hM : Rims P O w V w' V') (hQ : Roots P O w V w' V')
    {a b : S12.Address} {s γ : ℝ≥0} (hp : Partner P O w V a ((V a).start + s) w' V' b γ)
    (hs : ∀ p, nodeAt w.1.1 a = some p → s = 0 → sourceOf p ≠ 0 → a = [] ∨ a = [0]) :
    SameEnd .marks w.1.1 a s w'.1.1 b (γ - (V' b).start) := by
  obtain ⟨p,hn,hsh⟩ := node_shows h.tour a
  obtain ⟨q,hn',hsh'⟩ := node_shows h'.tour b
  obtain ⟨s',rfl⟩ := exists_add_of_le hp.start
  rw [add_tsub_cancel_left]
  have hT := hp.both
  have e1 : ∀ x : ℝ≥0, (V a).start + (s + x) = (V a).start + s + x := fun x => (add_assoc _ _ _).symm
  have e2 : ∀ x : ℝ≥0, (V' b).start + (s' + x) = (V' b).start + s' + x := fun x => (add_assoc _ _ _).symm
  have hz : s = 0 ↔ s' = 0 := by
    have := hp.begins
    simpa [eq_comm] using this
  have hlife : ∀ x : ℝ≥0, ((s + x : ℝ≥0) : ℝ≥0∞) < lifeOf p ↔ ((s' + x : ℝ≥0) : ℝ≥0∞) < lifeOf q := fun x => by
    rw [shows_life hsh, shows_life hsh', e1, e2]; exact hT.life x
  have hsg : signOf p = signOf q := hsh.sign.trans ((by rw [hp.positive, hp.up] : ((V a).positive,(V a).up) = ((V' b).positive,(V' b).up)).trans hsh'.sign.symm)
  refine ⟨p,q,hn,hn',hsg,hz,fun e => ?_,hlife,fun k x hx => ?_,fun k => ?_,?_,fun x k hx => ⟨fun i hi => ?_,fun i hi => ?_⟩⟩
  · obtain rfl := hz.1 e
    subst e
    have hzero := hp.zero
    rw [add_zero, add_zero] at hzero hT
    by_cases h0 : sourceOf p = 0
    · rw [h0]
      exact ((h'.births.source b q hn').2 fun e => (h.births.source a p hn).1 h0 (hzero.2 e)).symm
    · have s1 : (V a).start = 0 := by_contra fun e => h0 ((h.births.source a p hn).2 e)
      have s2 := hzero.1 s1
      have := hT
      rw [s1, s2] at this
      exact (hsh.source.trans (hQ a b (hs p hn rfl h0) s2 this)).trans hsh'.source.symm
  · rw [shows_life hsh, e1] at hx
    rw [shows_sides hsh, shows_sides hsh', e1, e2]; exact hT.sides _ x hx
  · rw [kept_eq hsh hF hT.alive, kept_eq hsh' hF' hT.alive']; exact hM _ _ _ _ _ _ hT k
  · rw [rest_eq h, rest_eq h']; exact hT.same
  · have hc := (h.births.born a i k _).1 hi
    rw [e1] at hc
    obtain ⟨i',hc',hs'⟩ := hp.fwd x _ i hx hc
    exact ⟨i',(h'.births.born b i' k _).2 (by rwa [e2]),hs'⟩
  · have hc := (h'.births.born b i k _).1 hi
    rw [e2] at hc
    obtain ⟨i',hc',hs'⟩ := hp.bwd x _ i hx hc
    exact ⟨i',(h.births.born a i' k _).2 (by rwa [e1]),hs'⟩

end Two

/-- All statements about two copies in one part of W. -/
structure Pair (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop where
  base : Match W P O w V w' V'
  arrivals : Arrivals P O w V w' V'
  rims : Rims P O w V w' V'
  roots : Roots P O w V w' V'

/-- **All ends in W**, from the comparison in every part of W. -/
theorem all_ends {N : ℕ} {W : Window} {P O : Fin N → Window} (hW : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)) (hP : ∀ i, P598.Inside (P i) (O i))
    (hO : ∀ i j, i ≠ j → Disjoint (closure (O i : Set ℂ)) (closure (O j : Set ℂ))) {w w' : Full} {V V' : Visits} (h : Good w V) (h' : Good w' V')
    (hF : Finish w V) (hF' : Finish w' V') (hR : ∀ i, Pair W (P i) (O i) w V w' V') : (w.1.1,w'.1.1) ∈ P598.Ends .marks (points W) := by
  intro a s p hp hs _ hT
  obtain ⟨p₀,hp₀,hsh⟩ := node_shows h.tour a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  have hv : Visited V (V a).caller := ⟨a,rfl⟩
  have hl := (shows_life hsh s).1 hs
  change rest .marks w.1.1 a s ⊆ pt '' points W at hT
  rw [rest_eq h] at hT
  -- what is left is connected, so it lies in one part
  have hA := image_preimage_eq_of_subset (f := pt) (hT.trans (image_subset_range _ _))
  have hpc : IsPreconnected (pt ⁻¹' remnant w.2 (V a).caller (V a).goal ((V a).start + s)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (hA.symm ▸ hF.joined _ hv _ _ hl)
  have hne : (remnant w.2 (V a).caller (V a).goal ((V a).start + s)).Nonempty := ⟨_,hF.around _ hv _ _ _ le_rfl hl⟩
  obtain ⟨i,hi⟩ := H24.one_part hW hP hO hpc (by rw [← hA] at hne; exact hne.of_image) fun z hz => by
    obtain ⟨y,hy,hyz⟩ := hT hz
    rwa [← OnePoint.coe_injective hyz]
  have hrem : remnant w.2 (V a).caller (V a).goal ((V a).start + s) ⊆ onSphere (P i) := by rw [← hA]; exact image_mono hi
  have hPO : onSphere (P i) ⊆ onSphere (O i) := image_mono (subset_closure.trans (hP i).2)
  have hPW : onSphere (P i) ⊆ onSphere W := image_mono (by
    change (P i : Set ℂ) ⊆ (W : Set ℂ)
    rw [hW]; exact subset_iUnion (fun i => (P i : Set ℂ)) i)
  by_cases hk : s = 0 ∧ sourceOf p₀ ≠ 0 ∧ ∃ a₀ i₀, a = kid a₀ i₀
  · obtain ⟨rfl,h0,a₀,i₀,rfl⟩ := hk
    rw [add_zero] at hrem
    obtain ⟨b,i',hc⟩ := fresh_child h h' hF (hR i).base hPO hPW ((hF.whole _).trans hrem)
    exact ⟨kid b i',0,SameChild.end hc hp h0⟩
  · obtain ⟨m,k,γ,H,b,hf⟩ := follow h h' hF hF' (hR i).base (hR i).arrivals hPO hPW le_self_add hl hrem
    refine ⟨b,_,(hf.partner h h' hF hF' (hR i).base le_self_add hPW hrem).end h h' hF hF' (hR i).rims (hR i).roots fun p' hp' e h0 => ?_⟩
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    exact (root_or_kid a).resolve_right fun hx => hk ⟨e,h0,hx⟩

end CriticalFK.P1553
#print axioms CriticalFK.P1553.all_ends
