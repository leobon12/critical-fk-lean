import CriticalFK.P2043Plain
import CriticalFK.P2042Moved
import CriticalFK.P1996Move

/-! P2043, part 11: **the moved exploration w** satisfies `Solo` and `Measured`, because r is typical and has the same tree in another unit: a fresh address has corresponding regions in r and w, so
its callers are partners (`partners`). And if w is alike with r', then a fresh caller of w near W has the number and the source of the caller of r' with the same region (`sized_moved`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (nodeAt sourceOf signOf sideOf lifeOf core kid)
open K13 (Met caller Data)
open P1998 (Partner)
open P1993 (Moved Alike)
open P701 (affineSphere)
open P1991 (Known)

/-- Region and kind determine the number. -/
theorem number_of {r : P1832.Tour} (h : Known r) {n m : ℕ} (hn : Met r.2.1 n) (hm : Met r.2.1 m)
    (hR : (K13.quantum r.2.1 n).embed '' IGBlueprint.D = (K13.quantum r.2.1 m).embed '' IGBlueprint.D)
    (hk : (caller r.2.1 n).kind = 0 ↔ (caller r.2.1 m).kind = 0) : n = m := by
  have a := P2056.names_of (D := r.2) h.facts.fair (P1991.centred_of h) h.shown.charts hn
  have b := P2056.names_of (D := r.2) h.facts.fair (P1991.centred_of h) h.shown.charts hm
  have hR' : S11.callerRegion (K13.alone r.2.1) 0 n = S11.callerRegion (K13.alone r.2.1) 0 m := hR
  have hk' : decide ((caller r.2.1 n).kind = 0) = decide ((caller r.2.1 m).kind = 0) := decide_eq_decide.2 hk
  rw [hR', hk'] at a
  exact le_antisymm (not_lt.1 fun k => a.2 _ k b.1) (not_lt.1 fun k => b.2 _ k a.1)

section Moved
variable {t : ℝ} {z a : ℂ} {r w r' : Full} {A B : Visits}

theorem node_moved (M : Moved t z a r w) (b : S12.Address) : nodeAt w.1.1 b = (nodeAt r.1.1 b).map (convertNode t) := by
  rw [M.input, P1996.node_unit]; rfl

theorem core_moved (ha : a ≠ 0) (hd : ST2.DistinctMarks r.1.1.2.1.1.1.2) (M : Moved t z a r w) (b : S12.Address) :
    core .marks w.1.1 b = affineSphere z a ⁻¹' core .marks r.1.1 b := by
  rw [M.input, P1996.core_unit, P1991.core_reframe ha hd]

/-- **Dead.** -/
theorem dead_moved (ht : 0 < t) (M : Moved t z a r w) (h : Dead r) : Dead w := by
  intro b p hp k s hs
  rw [node_moved M] at hp
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [P1996.side_unit ht, h b q hq k _ ?_, mul_zero]
  refine not_lt.1 fun hl => absurd ((P1996.life_unit ht q s).2 hl) (not_lt.2 hs)

variable (ha : a ≠ 0) (hr : Plain r) (gB : Good r B) (h' : P2056.Second z a (r'.1.1,r'.2)) (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) (M : Moved t z a r w) (gA : Good w A)
include ha hr gB h' o M gA

/-- **The callers of one address are partners.** -/
theorem partners : ∀ b, ((A b).start = 0 ↔ (B b).start = 0) ∧ Partner z a r.2 w.2 (B b).caller (A b).caller := by
  have hz : ∀ b, (A b).start = 0 ↔ (B b).start = 0 := fun b => by
    obtain ⟨p,hp,-⟩ := node_shows gB.tour b
    have hq : nodeAt w.1.1 b = some (convertNode t p) := by rw [node_moved M, hp]; rfl
    have e : sourceOf (convertNode t p) = sourceOf p := rfl
    have h1 := gA.births.source b _ hq
    rw [e, gB.births.source b _ hp] at h1
    exact not_iff_not.1 h1.symm
  have fresh : ∀ b, (A b).start = 0 → Partner z a r.2 w.2 (B b).caller (A b).caller := fun b h0 => by
    have mA := P1991.tour_met gA.tour.1 b
    have mB := P1991.tour_met gB.tour.1 b
    obtain ⟨k,hk,hp,e1,e2⟩ := P2042.mate ha hr.whole.able.known h' o M mA
    obtain ⟨-,pA,-,kA⟩ := fresh_data gA.tour.1 b h0
    obtain ⟨-,pB,-,kB⟩ := fresh_data gB.tour.1 b ((hz b).1 h0)
    have ec : caller r'.2.1 (A b).caller = caller w.2.1 (A b).caller := (P1853.caller_over o _).symm
    rw [ec] at e1 e2
    have fw := P1864.fits_of (M.sharp.charts _ mA)
    have fk := P1864.fits_of (hr.whole.able.known.shown.charts k hk)
    have fB := P1864.fits_of (hr.whole.able.known.shown.charts _ mB)
    have eR := P2056.region_moved ha fk (e2 ▸ fw)
    -- the regions in r
    have cA : core .marks w.1.1 b = _ := (gA.tour.2 b).2.1
    have cB : core .marks r.1.1 b = _ := (gB.tour.2 b).2.1
    have hc := core_moved ha hr.marks M b
    rw [cA, cB] at hc
    change closure ((K13.quantum w.2.1 (A b).caller).embed '' (A b).part) = _ ⁻¹' closure ((K13.quantum r.2.1 (B b).caller).embed '' (B b).part) at hc
    rw [pA, pB, ← P104.ball_eq, eR, ← P1991.move_coe ha, ← (P1991.move z a ha).preimage_closure] at hc
    have hc' := (P1991.move z a ha).surjective.preimage_injective hc
    have eB : (K13.quantum r.2.1 k).embed '' IGBlueprint.D = (K13.quantum r.2.1 (B b).caller).embed '' IGBlueprint.D := by
      rw [← P2067.fits_regular fk, ← P2067.fits_regular fB, hc']
    have hpos : (A b).positive = (B b).positive := by
      obtain ⟨p,hp,hs⟩ := node_shows gB.tour b
      obtain ⟨q,hq,hs'⟩ := node_shows gA.tour b
      rw [node_moved M, hp] at hq
      obtain rfl := Option.some.inj hq
      have e : signOf (convertNode t p) = signOf p := rfl
      exact (Prod.ext_iff.1 (hs'.sign.symm.trans (e.trans hs.sign))).1
    have := number_of hr.whole.able.known hk mB eB (by rw [← e1, ← kA, ← kB, hpos])
    rwa [← this]
  refine fun b => ⟨hz b,?_⟩
  revert b
  refine K13.address_cases _ (fresh _ gA.tour.1.blue.start) (fresh _ gA.tour.1.red.start) fun b i ih => ?_
  by_cases h0 : (A (kid b i)).start = 0
  · exact fresh _ h0
  · have e1 := kid_caller gA b i h0
    have e2 := kid_caller gB b i fun k => h0 ((hz _).2 k)
    show Partner z a r.2 w.2 (B (kid b i)).caller (A (kid b i)).caller
    rw [e1, e2]; exact ih

/-- **Solo.** -/
theorem solo_moved (ht : 0 < t) (fB : Finish r B) : Solo w A := by
  have s := hr.solo gB fB
  refine ⟨dead_moved ht M s.dead,fun b i => ?_,whole_of gA M.sharp.ends⟩
  have e := ((M.ends _ _ (P1991.tour_met gB.tour.1 b) (partners ha hr gB h' o M gA b).2).2 i)
  have hl : (A b).label w.2.1 i < 1 ↔ (B b).label r.2.1 i < 1 := by
    obtain ⟨p,hp,hs⟩ := node_shows gB.tour b
    obtain ⟨q,hq,hs'⟩ := node_shows gA.tour b
    rw [node_moved M, hp] at hq
    obtain rfl := Option.some.inj hq
    rw [← offset_some hs, ← offset_some hs']
    unfold P598.offset
    change (match p.2.2.2.2.2.2.2.1 i with | .inl _ => none | .inr y => _ : Option ℝ).isSome = true ↔ _
    cases p.2.2.2.2.2.2.2.1 i with
    | inl _ => rfl
    | inr y => by_cases hy : y < 1 <;> simp [hy]
  rw [hl, s.kept b i, core_moved ha hr.marks M b, mem_preimage, e]

omit gB in
theorem measured_moved (hS : P1991.Sweeps z a (r.1.1,r.2))
    (hw : S10.SameSystem (P1018.mapSystem (P1991.move z a ha).symm (S10.walls false (P1864.signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (P1864.signs (r.1.1,r.2))))) : Measured w A := by
  refine ⟨?_,?_⟩
  · rintro n ⟨b,rfl⟩ j
    exact P2042.soft_moved ha hr.whole.able hS hw hr.whole.firm h' o M (P1991.tour_met gA.tour.1 b) j
  · rintro n ⟨b,rfl⟩
    exact M.sharp.disks _ (P1991.tour_met gA.tour.1 b)
end Moved

/-- **w and r' are alike: sizes.** -/
theorem sized_moved {t : ℝ} {z a : ℂ} {r w r' : Full} {A A' : Visits} {U V W P O : Window} (hr' : Plain r') (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) (M : Moved t z a r w)
    (al : Alike U V W w A r') (gA : Good w A) (gA' : Good r' A') (fA : Finish w A) (fA' : Finish r' A') (mw : Measured w A) (hN : Near W P O w A r' A')
    (hPW : onSphere P ⊆ onSphere W) (hPU : onSphere P ⊆ onSphere U) : Sized P O w A r' A' := by
  refine sized_of gA gA' fA fA' hN hPW hPU mw (hr'.measured gA'.tour) al.real.symm fun c b hc h0 h0' hp eR _ => ?_
  have mA := P1991.tour_met gA.tour.1 c
  have mA' := P1991.tour_met gA'.tour.1 b
  have mo : Met r'.2.1 (A c).caller := (P1853.met_over o _).1 mA
  have ec : caller w.2.1 (A c).caller = caller r'.2.1 (A c).caller := P1853.caller_over o _
  have fw := P1864.fits_of (M.sharp.charts _ mA)
  have fr := P1864.fits_of (hr'.whole.able.known.shown.charts _ mo)
  rw [ec] at fw
  have e1 := P2056.region_fits fw fr
  obtain ⟨-,pA,-,kA⟩ := fresh_data gA.tour.1 c h0
  obtain ⟨-,-,-,kB⟩ := fresh_data gA'.tour.1 b h0'
  have hn : (A c).caller = (A' b).caller := number_of hr'.whole.able.known mo mA' (e1.symm.trans eR) (by rw [← ec, ← kA, ← kB, hp])
  rw [← hn]
  refine (al.source _ ⟨c,rfl⟩ ?_).symm
  have cA : core .marks w.1.1 c = closure ((K13.quantum w.2.1 (A c).caller).embed '' (A c).part) := (gA.tour.2 c).2.1
  rw [pA, ← P104.ball_eq] at cA
  have hne : (P1993.region w.2 (A c).caller).Nonempty := ((Metric.nonempty_ball.2 one_pos : (Metric.ball (0 : ℂ) 1).Nonempty).image _).closure.mono (by
    rw [← P104.ball_eq]; exact Subset.rfl)
  obtain ⟨x,hx⟩ := hne
  exact ⟨x,hx,hPW (hc (cA ▸ hx))⟩

end CriticalFK.P2043
#print axioms CriticalFK.P2043.solo_moved
#print axioms CriticalFK.P2043.sized_moved
