import CriticalFK.P2194Cut

/-! P2194, part 2: the children of a caller are the disks which its branch cuts off (`child_at`, `born_of`), and the curve of the caller up to its end (`curve_to`). Nothing here is random. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2194
open I01 P2024 P2036
open P598 (nodeAt kid core perimOf sideOf lifeOf BornAt)
open S07 (completedTrunk toBool)
open P1552 (sideIx track)

/-- One surface with an exploration whose branches have the facts. -/
structure Ground (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  toured : P2067.Toured v D V
  facts : TreeFacts v
  sure : ∀ n j, K13.Met D.1 n → Sure (K13.branchOf D.1 n j)

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- The branch, the chart and the curve of the caller a, with its end. -/
def br (D : K13.Data) (V : S12.Address → K13.Visit) (a : S12.Address) : S07.CriticalBranch := (V a).branch D.1
def emb (D : K13.Data) (V : S12.Address → K13.Visit) (a : S12.Address) : ℂ → Sph := (K13.quantum D.1 (V a).caller).embed
def cur (D : K13.Data) (V : S12.Address → K13.Visit) (a : S12.Address) (t : ℝ≥0) : ST1.Sphere := emb D V a (completedTrunk (br D V a) ((V a).start + t))
def dur (D : K13.Data) (V : S12.Address → K13.Visit) (a : S12.Address) : ℝ≥0 := (br D V a).exploration.lifetime.toNNReal - (V a).start

theorem bool_inj {a b : S07.Side} (h : toBool a = toBool b) : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by simp [S07.toBool])

namespace Ground
variable (G : Ground v D V)
include G

theorem ready : Ready v D V := G.toured.ready G.facts
theorem met (a : S12.Address) : K13.Met D.1 (V a).caller := G.ready.tour.met a
theorem good (a : S12.Address) : Sure (br D V a) := G.sure _ _ (G.met a)
theorem run (a : S12.Address) : P1860.NiceRun (br D V a) := G.ready.run a

omit G in
theorem emb_cont (a : S12.Address) : Continuous (emb D V a) := (K13.quantum D.1 (V a).caller).continuous_embed

theorem emb_inj (a : S12.Address) : InjOn (emb D V a) (Metric.closedBall 0 1) := by
  have h := (G.toured.shown.charts _ (G.met a)).2.1
  rwa [show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero] at h

theorem life_coe (a : S12.Address) : ((br D V a).exploration.lifetime.toNNReal : ℝ≥0∞) = (br D V a).exploration.lifetime := ENNReal.coe_toNNReal (G.run a).dies.ne

theorem start_lt (a : S12.Address) : (V a).start < (br D V a).exploration.lifetime.toNNReal := by
  obtain ⟨j, h, -⟩ := G.ready.tour.cut a 0
  refine h.1.2.trans ?_
  rw [← ENNReal.coe_lt_coe, G.life_coe]
  exact h.1.1.2.1

theorem end_eq (a : S12.Address) : (V a).start + dur D V a = (br D V a).exploration.lifetime.toNNReal := add_tsub_cancel_of_le (G.start_lt a).le

theorem dur_pos (a : S12.Address) : 0 < dur D V a := tsub_pos_of_lt (G.start_lt a)

theorem within {a : S12.Address} {t : ℝ≥0} (h : t ≤ dur D V a) : (V a).start + t ≤ (br D V a).exploration.lifetime.toNNReal := by
  rw [← G.end_eq a]; gcongr

theorem within' {a : S12.Address} {t : ℝ≥0} (h : t ≤ dur D V a) : (((V a).start + t : ℝ≥0) : ℝ≥0∞) ≤ (br D V a).exploration.lifetime := by
  rw [← G.life_coe a]; exact ENNReal.coe_le_coe.2 (G.within h)

theorem before_end {a : S12.Address} {t : ℝ≥0} (h : t < dur D V a) : (((V a).start + t : ℝ≥0) : ℝ≥0∞) < (br D V a).exploration.lifetime := by
  rw [← G.life_coe a, ENNReal.coe_lt_coe, ← G.end_eq a]; gcongr

theorem life_eq (a : S12.Address) : lifeOf (nd v a) = dur D V a := by
  have h : lifeOf (nd v a) = (br D V a).exploration.lifetime - (V a).start := (G.ready.shows a).life
  rw [h, ← G.life_coe a, ← ENNReal.coe_sub]; rfl

theorem cur_cont (a : S12.Address) : ContinuousOn (cur D V a) (Icc 0 (dur D V a)) :=
  (emb_cont a).comp_continuousOn ((G.run a).trunk.1.comp (by fun_prop) fun _ ht => ⟨zero_le, G.within ht.2⟩)

theorem cur_inj (a : S12.Address) : InjOn (cur D V a) (Icc 0 (dur D V a)) := fun _ hs _ ht e =>
  add_left_cancel ((G.run a).trunk.2 ⟨zero_le, G.within hs.2⟩ ⟨zero_le, G.within ht.2⟩ (G.emb_inj a ((G.good a).ball _) ((G.good a).ball _) e))

theorem cur_track {a : S12.Address} {t : ℝ≥0} (h : t < dur D V a) : cur D V a t = track D (V a).caller (V a).goal ((V a).start + t) :=
  congrArg (emb D V a) (S07.completedTrunk_before _ _ (G.before_end h))

theorem core_eq (a : S12.Address) : K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) := (G.toured.nodes a).2.1

theorem at_kid (a : S12.Address) (i : ℕ) : nodeAt v (kid a i) = some (nd v (kid a i)) := G.ready.at_nd _

omit G in
theorem core_kid (a : S12.Address) (i : ℕ) : core .marks v (kid a i) = K13.core v (P873.child a i) := by
  rw [show kid a i = P873.child a i from P1860.kid_child a i]; rfl

theorem shut_ball {a : S12.Address} {n : ℕ} {d : S05.PinchDisk S05.D} (h : (br D V a).exploration.offspring n = some d) : shut d ⊆ Metric.closedBall 0 1 :=
  closure_minimal ((G.good a).kid n d h) Metric.isClosed_closedBall

/-- **A child is a disk which the branch cuts off.** -/
theorem child_at {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v a i k τ) : ∃ n d, (br D V a).exploration.offspring n = some d ∧ d.time = (V a).start + τ ∧
    d.side = toBool (sideIx k) ∧ core .marks v (kid a i) = emb D V a '' shut d ∧ (nd v (kid a i)).2.1 = d.positive ∧ (d.positive = true → (nd v (kid a i)).2.2.1 = toBool (sideIx k)) := by
  have hj := (G.ready.born a i k τ).1 h
  obtain ⟨j, h1, c, hc, h2⟩ := G.toured.tour.children a i
  obtain rfl := K13.cut_unique hj h1
  obtain ⟨n, n1, n2, n3⟩ := P229.component_mem hc
  have hpart : (K13.quantum D.1 (V (K13.kid a i)).caller).embed '' (V (K13.kid a i)).part = emb D V a '' (c.chart '' Metric.ball 0 1) := by
    dsimp only at h2
    split_ifs at h2
    · obtain ⟨m, hm, he⟩ := h2
      rw [he.caller, he.part]; exact hm.1.2.2
    · rw [h2]; rfl
    · obtain ⟨m, hm, he⟩ := h2
      rw [he.caller, he.part]; exact hm.1.2.2
  have hs := G.ready.sign hj
  have e : P873.child a i = kid a i := (P1860.kid_child a i).symm
  rw [e] at hs
  obtain ⟨s1, s2⟩ := G.ready.signs (kid a i)
  obtain ⟨b, b1, -, -, b4⟩ := (G.good a).matched.1 n c n1
  obtain rfl : b = sideIx k := bool_inj (b1.trans n3)
  rw [n2] at b4
  refine ⟨n, c, n1, n2, n3, ?_, ?_, fun hp => ?_⟩
  · refine (G.core_eq (K13.kid a i)).trans ?_
    rw [hpart]
    exact (image_closure_of_isCompact ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (G.shut_ball n1)) (emb_cont a).continuousOn).symm
  · refine s1.trans ((congrArg Prod.fst hs).trans ?_)
    split_ifs with h3
    · exact (b4.2 h3).symm
    · exact (by simpa using fun h => h3 (b4.1 h) : c.positive = false).symm
  · exact s2.trans ((congrArg Prod.snd hs).trans (congrArg Prod.snd (ite_eq_left (b4.1 hp))))

theorem same {a : S12.Address} {n m : ℕ} {d d' : S05.PinchDisk S05.D} (h : (br D V a).exploration.offspring n = some d) (h' : (br D V a).exploration.offspring m = some d')
    (ht : d.time = d'.time) (hs : d.side = d'.side) : d = d' := by
  obtain ⟨b, b1, b2, -⟩ := (G.good a).matched.1 n d h
  obtain rfl := ((G.good a).matched.2 _ b2).unique ⟨d, h, rfl, b1.symm⟩ ⟨d', h', ht.symm, hs.symm.trans b1.symm⟩
  exact Option.some.inj (h.symm.trans h')

/-- **A disk which is cut off after the start is a child.** -/
theorem born_of {a : S12.Address} {n : ℕ} {d : S05.PinchDisk S05.D} {k : Fin 2} (h : (br D V a).exploration.offspring n = some d) (hs : d.side = toBool (sideIx k)) (ht : (V a).start < d.time) :
    ∃ i τ, d.time = (V a).start + τ ∧ BornAt v a i k τ ∧ core .marks v (kid a i) = emb D V a '' shut d ∧ (nd v (kid a i)).2.1 = d.positive := by
  obtain ⟨b, b1, b2, -⟩ := (G.good a).matched.1 n d h
  obtain rfl : b = sideIx k := bool_inj (b1.trans hs)
  obtain ⟨i, hi⟩ := G.ready.all (a := a) (j := (d.time, sideIx k)) ⟨b2, ht⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, d.time = (V a).start + τ := ⟨d.time - (V a).start, (add_tsub_cancel_of_le ht.le).symm⟩
  rw [hτ] at hi
  have hb := (G.ready.born a i k τ).2 hi
  obtain ⟨m, d', m1, m2, m3, m4, m5, -⟩ := G.child_at hb
  obtain rfl := G.same h m1 (hτ.trans m2.symm) (hs.trans m3.symm)
  exact ⟨i, τ, hτ, hb, m4, m5⟩

theorem born_lt {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v a i k τ) : τ < dur D V a := by
  obtain ⟨p, -, h1, -, -, -, h2, -⟩ := h
  cases Option.some.inj ((G.ready.at_nd a).symm.trans h1)
  rw [G.life_eq] at h2
  exact_mod_cast h2

theorem touch {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v a i k τ) : cur D V a τ ∈ core .marks v (kid a i) := by
  have h1 : track D (V a).caller (V a).goal ((V a).start + τ) ∈ K13.core v (P873.child a i) :=
    Ready.touch (R := G.ready) (hC := G.core_eq) (a := a) (i := i) (j := ((V a).start + τ, sideIx k)) ((G.ready.born a i k τ).1 h)
  rw [G.cur_track (G.born_lt h), core_kid]
  exact h1

/-- The curve at a point of a child, in the disk of the caller. -/
theorem mem_shut {a : S12.Address} {n : ℕ} {d : S05.PinchDisk S05.D} (h : (br D V a).exploration.offspring n = some d) {u : ℝ≥0} (hu : cur D V a u ∈ emb D V a '' shut d) :
    completedTrunk (br D V a) ((V a).start + u) ∈ shut d := by
  obtain ⟨x, hx, e⟩ := hu
  rwa [← G.emb_inj a (G.shut_ball h hx) ((G.good a).ball _) e]

end Ground
end CriticalFK.P2194
#print axioms CriticalFK.P2194.Ground.born_of
