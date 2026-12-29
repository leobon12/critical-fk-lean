import CriticalFK.P1703Set

/-! P1703: the conditions read late stages only; a placement which is not positive is replaced by the uniformization. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1703
open I01 P557 P1641 S08

/-! Late stages. -/

variable {P : ℕ → ℝ} {L : ST2.State × ST3.Loop → ℝ} {e e' : Rec}

theorem obs_same {ν : Measure Rec} {h i j : ℕ} {m : MosaicMarks} (hj : e'.1 j = e.1 j) :
    P1670.obs (copy P ν).primary h i j e' m = P1670.obs (copy P ν).primary h i j e m :=
  congrArg (fun s : Stage => (((finiteMosaicPieces s.1 (P j) h m)[i]?).map (fun q : MosaicPiece s.1 => place s '' q.cell)).getD ∅) hj

theorem tests_tail (hj : ∀ᶠ j in atTop, e'.1 j = e.1 j) (h2 : e'.2 = e.2) (h : Tests P e) : Tests P e' := by
  obtain ⟨S,q⟩ := e
  obtain ⟨S',q'⟩ := e'
  obtain rfl : q' = q := h2
  change ∀ᶠ j in atTop, S' j = S j at hj
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := h
  refine ⟨?_,fun a n => ?_,fun a n => ?_,fun a n => ?_,fun n => ⟨?_,fun a => ?_⟩,fun h => ?_,fun n => ?_,?_,?_,fun side => ?_⟩
  · filter_upwards [t1, hj] with j h1 h2
    rw [h2]; exact h1
  · filter_upwards [t2 a n, hj] with j h1 h2
    rw [finiteCell_eq] at h1 ⊢
    change NearB _ (P591.placesOf (move (cls (S' j).1) (S' j) '' cellAt (callerAt a (S' j).1))) _
    rw [h2]; exact h1
  · obtain ⟨m,hm⟩ := t3 a n
    refine ⟨m,?_⟩
    filter_upwards [hm, hj] with j h1 h2
    rw [h2]; exact h1
  · obtain ⟨t,ht,hm⟩ := t4 a n
    refine ⟨t,ht,fun hv => ?_⟩
    filter_upwards [hm hv, hj] with j h1 h2
    rw [h2]; exact h1
  · obtain ⟨m,hm⟩ := (t5 n).1
    refine ⟨m,?_⟩
    filter_upwards [hm, hj] with j h1 h2
    rw [h2]; exact h1
  · obtain ⟨m,hm⟩ := (t5 n).2 a
    refine ⟨m,?_⟩
    filter_upwards [hm, hj] with j h1 h2
    rw [h2]; exact h1
  · filter_upwards [t6 h] with m hm hv i hi n
    obtain ⟨N,hN⟩ := hm (by
      filter_upwards [hv, hj] with j h1 h2
      change P1653.AllValid (P j) h (S' j).1 m at h1
      rw [h2] at h1; exact h1) i hi n
    obtain ⟨N',hN'⟩ := eventually_atTop.1 hj
    refine ⟨max N N',fun j h3 k h4 => ?_⟩
    have a1 := hN j (le_of_max_le_left h3) k (le_of_max_le_left h4)
    rw [obs_same (e := (S,q')) (e' := (S',q')) (hN' j (le_of_max_le_right h3)),
      obs_same (e := (S,q')) (e' := (S',q')) (hN' k (le_of_max_le_right h4))]
    exact a1
  · filter_upwards [t7 n, hj] with j h1 h2
    rw [h2]; exact h1
  · refine t8.congr' ?_
    filter_upwards [hj] with j h2
    rw [h2]
  · refine t9.congr' ?_
    filter_upwards [hj] with j h2
    rw [h2]
  · refine (t10 side).congr' ?_
    filter_upwards [hj] with j h2
    rw [h2]

theorem good_tail (hj : ∀ᶠ j in atTop, e'.1 j = e.1 j) (hc : ∀ j, (e'.1 j).1 = (e.1 j).1) (h2 : e'.2 = e.2)
    (h : P1672.Good L e) : P1672.Good L e' := by
  obtain ⟨S,q⟩ := e
  obtain ⟨S',q'⟩ := e'
  obtain rfl : q' = q := h2
  refine ⟨fun n => ?_,fun m => ?_⟩
  · have h1 := h.1 n
    have h3 : (S' n).1 = (S n).1 := hc n
    change ∀ i, P1672.Par (cls (S' n).1) i
    rw [h3]; exact h1
  · obtain ⟨N,hN⟩ := h.2 m
    obtain ⟨N',hN'⟩ := eventually_atTop.1 hj
    refine ⟨max N N',fun n hn => ?_⟩
    have h1 := hN n (le_of_max_le_left hn)
    have h3 : S' n = S n := hN' n (le_of_max_le_right hn)
    have h4 (s s' : Stage) (e0 : s' = s) (h5 : P1672.Mat (1 / ((m : ℝ) + 1)) (fun i => P1672.lp (cls s.1) i s) (P1672.bl (cls s.1))
        (P1672.rd (cls s.1)) (P1672.sph (S,q')).1.2 fun x => L ((P1672.sph (S,q')).1.1,x)) :
        P1672.Mat (1 / ((m : ℝ) + 1)) (fun i => P1672.lp (cls s'.1) i s') (P1672.bl (cls s'.1))
        (P1672.rd (cls s'.1)) (P1672.sph (S,q')).1.2 fun x => L ((P1672.sph (S,q')).1.1,x) := by subst e0; exact h5
    exact h4 _ _ h3 h1

/-! Positive placements at every stage. -/

/-- The chart of a stage, replaced by the identity if the placement is not positive. -/
def fixChart (s : Stage) : Charts :=
  if S09.PositivePlacement (P1671.sampleOf s) (place s) then s.2 else pairOf (Homeomorph.refl _)

theorem fixChart_measurable : Measurable fixChart :=
  Measurable.ite (measurableSet_setOfPred.2 P1671.positive_measurable) measurable_snd measurable_const

theorem place_id (z : PalmSample) : place (z,pairOf (Homeomorph.refl _)) = P539.unif z := by
  ext q
  change (homeo (pairOf (Homeomorph.refl _))).symm (P539.unif z q) = _
  rw [homeo_pairOf]; rfl

theorem unif_positive (z : PalmSample) : S09.PositivePlacement (P1671.sampleOf (z,pairOf (Homeomorph.refl _)))
    (place (z,pairOf (Homeomorph.refl _))) := by
  rw [place_id]
  refine ⟨P539.unif z,?_,.refl _⟩
  have h := (P418.uniformization_spec (ST1.representative z.2.1.1.1).1 z.2.1.1.2).1
  have e : (P539.unif z : _ → ST3.Sphere) = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 :=
    funext (P539.unif_eq z)
  rw [← e] at h
  exact h

theorem fix_positive (s : Stage) : S09.PositivePlacement (P1671.sampleOf (s.1,fixChart s)) (place (s.1,fixChart s)) := by
  by_cases h : S09.PositivePlacement (P1671.sampleOf s) (place s)
  · rw [show fixChart s = s.2 from ite_eq_left h]; exact h
  · rw [show fixChart s = pairOf (Homeomorph.refl _) from ite_eq_right h]; exact unif_positive s.1

theorem fix_same {s : Stage} (h : S09.PositivePlacement (P1671.sampleOf s) (place s)) : (s.1,fixChart s) = s := by
  unfold fixChart
  rw [ite_eq_left h]

/-- The repaired charts, as a function of the reading and the charts. -/
def fixSeq (z : Reading × ChartSeq) : ChartSeq := fun j => fixChart (z.1.1.2 j,z.2 j)

theorem fixSeq_measurable : Measurable fixSeq := measurable_pi_iff.2 fun j => fixChart_measurable.comp
  ((stage_measurable j).comp recOf_measurable)

theorem fit_fix {z : Reading × ChartSeq} (h : Fit P L (recOf z)) : Fit P L (recOf (z.1,fixSeq z)) := by
  have h1 : ∀ᶠ j in atTop, (recOf (z.1,fixSeq z)).1 j = (recOf z).1 j := h.1.positive.mono fun j hj =>
    fix_same (s := (z.1.1.2 j,z.2 j)) hj
  exact ⟨tests_tail h1 rfl h.1,good_tail h1 (fun _ => rfl) rfl h.2⟩

theorem fit_positive (z : Reading × ChartSeq) (j : ℕ) :
    S09.PositivePlacement (P1671.sampleOf ((recOf (z.1,fixSeq z)).1 j)) (place ((recOf (z.1,fixSeq z)).1 j)) :=
  fix_positive (z.1.1.2 j,z.2 j)

end CriticalFK.P1703
#print axioms CriticalFK.P1703.fit_fix
#print axioms CriticalFK.P1703.fit_ana
