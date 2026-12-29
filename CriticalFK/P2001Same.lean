import CriticalFK.P1761Cores

/-! P2001: two callers with the same core and the same area are the same caller. If one lies below the other, a sibling takes a positive area away;
if not, the finite flags of one lie outside of the other (`P1761.comparable`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2001
open I01 S48 P1160 P1587 P1761

variable {Ω : Type} [MeasurableSpace Ω]

/-- A descendant and a sibling of its ancestor have together at most the size of the caller. -/
theorem size_below (x : PalmSample) (s : Bool) (l : List ℕ) (i : ℕ) (r : List ℕ) :
    P594.diskSize (sideAddress s (l ++ i :: r)) x + P594.diskSize (sideAddress s (l ++ [i+1])) x ≤ P594.diskSize (sideAddress s l) x := by
  have h1 := flags_take x s (l ++ i :: r) l.length
  have h2 := flags_take x s (l ++ [i+1]) l.length
  have h3 := flags_take x s (l ++ i :: r) (l.length+1)
  rw [List.take_left] at h1 h2
  rw [show (l ++ i :: r).take (l.length+1) = l ++ [i] by simp [List.take_append]] at h3
  have h4 : Disjoint (flags x (sideAddress s (l ++ [i]))) (flags x (sideAddress s (l ++ [i+1]))) :=
    P1702.flags_apart x (by simp) (by simp)
  have h5 := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint (h4.mono_left h3), flags_card, flags_card, flags_card] at h5
  omega

/-- **A descendant has a smaller area.** -/
theorem area_lt {p : PrimaryData Ω} {ω : Ω} (g : P1374.Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (s : Bool) (l : List ℕ) (i : ℕ)
    (r : List ℕ) : area (p.limit ω) (sideAddress s (l ++ i :: r)) < area (p.limit ω) (sideAddress s l) := by
  have h1 : area (p.limit ω) (sideAddress s (l ++ i :: r)) + area (p.limit ω) (sideAddress s (l ++ [i+1])) ≤ area (p.limit ω) (sideAddress s l) := by
    refine le_of_tendsto_of_tendsto ((area_tendsto g hG _).add (area_tendsto g hG _)) (area_tendsto g hG _) (.of_forall fun j => ?_)
    have h0 := P594.pairAreaUnit_nonneg (p.scale j)
    dsimp only
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h0)
    exact_mod_cast size_below (p.finite j ω) s l i r
  exact (ENNReal.lt_add_right (hG _).area_top (hG _).area_pos.ne').trans_le h1

theorem prefix_side {s s' : Bool} {l m : List ℕ} (h0 : sideAddress s l ≠ []) (h : sideAddress s l <+: sideAddress s' m) : s = s' ∧ l <+: m := by
  cases s <;> cases s' <;> cases l <;> cases m <;> simp_all [sideAddress, List.cons_prefix_cons]

/-- **One sample: equal cores and equal areas, equal callers.** -/
theorem same_caller {x : RawSurfaceData Ω} {ω : Ω} (H : Fine x.primary ω)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A ∧ (∃ v, (x.primary.limit ω).tree a = .inr v) →
      ∀ y ∈ (x.primary.limit ω).cell a, ∀ u ∈ (x.primary.limit ω).cell a, dist y u < ε)
    (hcell : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε)
    {a a' : S12.Address} (ha : a ≠ []) (hi : (interior (rawCore (surfaceInput x ω) a)).Nonempty)
    (hout : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a))
    (hc : rawCore (surfaceInput x ω) a = rawCore (surfaceInput x ω) a')
    (hA : area (x.primary.limit ω) a = area (x.primary.limit ω) a') : a = a' := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨A,hA'⟩ := hm (ε/4) (by positivity)
  have hfin : {e : S12.Address | P598.below' a' e ∈ A ∪ a.inits.toFinset}.Finite :=
    (Finset.finite_toSet _).preimage (below_injective a').injOn
  obtain ⟨n,hn⟩ := (hfin.image (Encodable.encode (α := S12.Address))).bddAbove
  have hz' := interior_subset hz
  rw [hc] at hz'
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz' (n+1)) (ε/4) (by positivity)
  obtain ⟨e,⟨he,-⟩,hwe⟩ := mem_iUnion₂.1 hw
  rw [placed_closure] at hwe
  have hnot : P598.below' a' e ∉ A ∪ a.inits.toFinset := fun h => by
    have := hn (mem_image_of_mem _ (show e ∈ {e : S12.Address | P598.below' a' e ∈ A ∪ a.inits.toFinset} from h))
    omega
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_inits, not_or] at hnot
  obtain ⟨v,hv⟩ := present_all H.good (P598.below' a' e)
  obtain ⟨va,hva⟩ := present_all H.good a
  obtain ⟨y,hy,hwy⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
  have hsub : closure ((x.primary.limit ω).cell (P598.below' a' e)) ⊆ interior (rawCore (surfaceInput x ω) a) := by
    intro u hu
    obtain ⟨q,hq,huq⟩ := Metric.mem_closure_iff.1 hu (ε/4) (by positivity)
    refine hball ?_
    have h1 := hA' _ ⟨hnot.1,v,hv⟩ q hq y hy
    have h2 := dist_triangle4 u q y w
    have h3 := dist_triangle u w z
    rw [Metric.mem_ball]
    rw [dist_comm w y] at hwy
    rw [dist_comm z w] at hzw
    linarith
  have hc0 : P598.below' a' e ≠ [] := fun h => hnot.2 (h ▸ List.nil_prefix)
  have h1 := (comparable ha hc0 hva hv (node_good H.good hv).area_pos H.base.node (hcell _) hout hsub).resolve_right hnot.2
  obtain ⟨s,l,rfl⟩ := side_address a
  obtain ⟨s',l',rfl⟩ := side_address a'
  rw [side_below] at h1
  obtain ⟨hs,h2⟩ := prefix_side ha h1
  subst hs
  rcases List.prefix_or_prefix_of_prefix h2 (List.prefix_append l' e) with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · cases t with
    | nil => rw [List.append_nil]
    | cons i r => exact absurd hA (area_lt H.base H.good s l i r).ne'
  · cases t with
    | nil => rw [List.append_nil]
    | cons i r => exact absurd hA (area_lt H.base H.good s l' i r).ne

end CriticalFK.P2001
#print axioms CriticalFK.P2001.same_caller
