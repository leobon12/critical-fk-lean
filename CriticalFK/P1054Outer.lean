import CriticalFK.P1054Rim
import CriticalFK.P469Gauge
import CriticalFK.P611Hole
import CriticalFK.P439Outside

/-! P1054, part 5: at even levels the outside of the first loop is a function of the other pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49 ST3 P889

variable {R : Reader} {p p' : MDuo} {s : Side} {σ : List ℕ} {v v' : S44.Node} {L L' : Loop} {hp : p.2 ∈ H} {hp' : p'.2 ∈ H}

theorem fine_root (hS : Sample R p) : FineLengths p.1.1 := by
  intro t
  have hw := (hS.cuts .left [] ⟨0, p.1, id⟩ rfl).2
  have pos : ∀ U ⊆ Ioi (0 : ℝ), IsOpen U → U.Nonempty → 0 < S41.bank 2 p.1.1 t U := fun U hU ho hn => by
    rw [P439.bank_ray _ _ hU ho.measurableSet]
    refine hw.ray_diffuse.2 _ ?_ ?_ (hn.image _)
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_ne_zero (P291.sgn_ne t) (ne_of_gt (hU hx))
    · exact (P291.rf t).isOpenMap _ ho
  refine ⟨?_, ?_, fun x => ?_, pos⟩
  · rw [← P439.bank_Ioi]; exact pos _ Subset.rfl isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩
  · rw [P439.len_ray]; exact hw.total.2 t
  · by_cases hx : 0 < x
    · rw [P439.bank_ray _ _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), Anc.raySet, image_singleton]
      exact hw.ray_diffuse.1 _
    · rw [P439.bank_sub _ _ _ (measurableSet_singleton x), show ({x} : Set ℝ) ∩ Ioi 0 = ∅ from
        eq_empty_of_forall_notMem fun y hy => hx (mem_singleton_iff.1 hy.1 ▸ hy.2), measure_empty]

/-- There is one field on an empty window. -/
theorem fld_empty {U : Window} (hU : ¬ (points U).Nonempty) : Subsingleton (Fld U) := by
  refine ⟨fun a b => DFunLike.ext _ _ fun φ => ?_⟩
  have hφ : φ = 0 := DFunLike.ext _ _ fun z =>
    image_eq_zero_of_notMem_tsupport fun h => hU ⟨z, φ.tsupport_subset h⟩
  rw [hφ, map_zero, map_zero]

/-- Two whole disks with the same lengths. -/
theorem whole_match {x y : Decor} (hs : ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half)
    (hs' : ∀ i : Occurrence y.2, (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half)
    (hl : ∀ t, S41.len 2 t x.1 = S41.len 2 t y.1) : DMatch x y S41.closedH S41.closedH 0 0 id := by
  have he : IGBlueprint.H \ S41.closedH = ∅ := eq_empty_of_forall_notMem fun z hz => hz.2 (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz.1).le)
  have hcl : IsClosed S41.closedH := isClosed_le continuous_const Complex.continuous_im
  have cl : ∀ {Γ : LoopCollection}, (∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half) → Clear Γ S41.closedH :=
    fun h i => Or.inr fun z hz => P439.pt_closed.1 ((h i).2 hz)
  have no : ∀ {Γ : LoopCollection}, (∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half) →
      IsEmpty {i : Occurrence Γ // flat (occurrenceLoop i).trace ⊆ S41.closedH \ S41.closedH} := fun h => ⟨fun i => by
    obtain ⟨z, hz⟩ := P611.flat_nonempty (h i.1).1
    exact (i.2 hz).2 (i.2 hz).1⟩
  have := no hs
  have := no hs'
  refine ⟨⟨⟨hcl, hcl⟩, by simp [BijOn, InjOn, SurjOn], by simp, ⟨id, by simp, by simp [LeftInvOn]⟩,
    by rw [he]; exact ⟨differentiableOn_empty, fun _ h => h.elim⟩, ?_, hl, fun t r _ h => ?_⟩, ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i⟩, ⟨cl hs, cl hs'⟩, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · have := fld_empty (U := win (IGBlueprint.H \ S41.closedH)) (by
      rintro ⟨z, hz⟩
      have h1 := interior_subset (show z ∈ interior (IGBlueprint.H \ S41.closedH) from hz)
      rw [he] at h1; exact h1)
    exact Subsingleton.elim _ _
  · exact absurd (show (0 : ℝ) ≤ (((t.sign * r : ℝ) : ℂ)).im by rw [Complex.ofReal_im]) h
  · rw [sdiff_self]; simp

theorem First.unique {M : Loop} {O : Rim} {I : Core} (hS : Sample R p) (F : First R p s σ v L hp)
    (h : P615.Hole 0 (P719.view R p) M (P615.incl s σ p 1) O I) : M = L := by
  have hy := (P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2).1
  obtain ⟨i, hi⟩ := h.1
  obtain ⟨j, hj⟩ := F.occ
  have h1 := h.mem
  by_contra hne
  have hij : i ≠ j := fun e => hne (by rw [← hi, ← hj, e])
  have h3 := hy.2 _ _ hij
  replace h3 : Disjoint M.trace L.trace := hi ▸ hj ▸ h3
  refine disjoint_left.1 h3 h1 ?_
  have h2 := mem_image_of_mem (cellIncl s σ p) (show (1 : ℂ) ∈ S04.boundaryCircle from by show ‖(1 : ℂ)‖ = 1; simp)
  rw [F.chart.edge, ← F.root.2.2.1] at h2
  exact h2

theorem cell_simple (hS : Sample R p) (hv : S44.cell s p.1 σ = some v) (i : Occurrence (R.cell s σ.length v.duo)) :
    (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half := by
  obtain ⟨b, hb⟩ := cell_loops hS.cuts hS.splits (fun i => ⟨hS.good.2.1.1 i, (hS.good.2.2 i).trans subset_closure⟩) hv
  exact ⟨(hb i).1, (hb i).2.1⟩

/-- The off paths of one word are the same up to the dilation 1. -/
theorem same_off (u : Option (ℝ × Option S44.Duo)) : SameOff u u := by
  rcases u with _ | ⟨l, z⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨l, z, z, rfl, rfl, ?_⟩
    rcases z with _ | y
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨y, y, rfl, rfl, 1, one_pos, ((P469.dilDuo_eq 1 y).symm.trans (P469.dilDuo_one y)).symm⟩

/-- **Second half of `EvenStep`.** -/
theorem outside_eq (tree : E2_tree) (ring : E2_ring) (hR : Reads R) {𝒞 : Set (Set ℂ)} (h𝒞 : S41.RemClass 𝒞) (hS : Sample R p) (hS' : Sample R p')
    (hσ : σ ≠ []) (he : Even σ.length) (hAt : p ∈ At s σ) (hAt' : p' ∈ At s σ) (F : First R p s σ v L hp) (F' : First R p' s σ v' L' hp')
    (g : GoodPath R 𝒞 s σ p.1) (g' : GoodPath R 𝒞 s σ p'.1)
    (fin : ∀ t, S41.len 2 t v.duo.1 ≠ ⊤) (fin' : ∀ t, S41.len 2 t v'.duo.1 ≠ ⊤) (hd : P615.dat s σ p.1 = P615.dat s σ p'.1)
    {M M' : Loop} {O O' : Rim} {I I' : Core} (h : P615.Hole 0 (P719.view R p) M (P615.incl s σ p 1) O I)
    (h' : P615.Hole 0 (P719.view R p') M' (P615.incl s σ p' 1) O' I') : O = O' := by
  obtain rfl := F.unique hS h
  obtain rfl := F'.unique hS' h'
  have hoff : offPath s σ p.1 = offPath s σ p'.1 := congrArg (fun q : P615.Dat => q.2.1) hd
  have hlen : S41.sideLens 2 v.duo.1 = S41.sideLens 2 v'.duo.1 := by
    have h1 : (S44.cell s p.1 σ).elim 0 (fun v => S41.sideLens 2 v.duo.1) = (S44.cell s p'.1 σ).elim 0 (fun v => S41.sideLens 2 v.duo.1) :=
      congrArg (fun q : P615.Dat => q.2.2) hd
    rw [F.hv, F'.hv] at h1
    exact h1
  have hl : ∀ t, S41.len 2 t v.duo.1 = S41.len 2 t v'.duo.1 := fun t => by
    cases t
    · exact (ENNReal.toReal_eq_toReal_iff' (fin _) (fin' _)).1 (congrArg Prod.fst hlen)
    · exact (ENNReal.toReal_eq_toReal_iff' (fin _) (fin' _)).1 (congrArg Prod.snd hlen)
  obtain ⟨φ, hφ⟩ := tree R hR 𝒞 h𝒞 p.1 p'.1 s σ hσ g g' (fun i => hoff ▸ same_off _)
    v v' F.hv F'.hv S41.closedH S41.closedH 0 0 id (Or.inl ⟨he, rfl, rfl, rfl, rfl⟩) (whole_match (cell_simple hS F.hv) (cell_simple hS' F'.hv) hl)
  obtain ⟨c1, c2, c3, c4⟩ := F.hole_geometry hAt
  obtain ⟨d1, d2, d3, d4⟩ := F'.hole_geometry hAt'
  exact ring (p.1.1, R.disk p.1) (p'.1.1, R.disk p'.1) (inNode v S41.closedH) (inNode v' S41.closedH) (localCoord v.chart 0) (localCoord v'.chart 0) p.2 p'.2 φ (fine_root hS) (fine_root hS') hS.good.2.1 hS'.good.2.1 hS.good.2.2 hS'.good.2.2 c1 c2 d1 d2 c3 d3 hφ
    _ _ _ _ O O' I I' c4 d4 F.root.2.2.2 F'.root.2.2.2 h.2.2 h'.2.2

end CriticalFK.P1054
#print axioms CriticalFK.P1054.outside_eq
