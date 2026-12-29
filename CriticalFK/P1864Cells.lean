import CriticalFK.P1864Plate

/-! P1864: the plate of a live return of the sweep (`plate_live`) and of a finished cell (`plate_end`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 P202 P209 P214 P223 P231

theorem lyr_full (J : AuxiliaryField) (W : Wall) (s : Side) :
    lyr J W s = fullLayer (sideWindow W s) (baseMean W s) (baseField J W s) := by
  show twoValued _ (W.datum s) _ _ _ = twoValued _ (W.datum s / heightGap * heightGap) _ _ _
  rw [div_mul_cancel₀ _ heightGap_pos.ne']; rfl

section
variable {J : AuxiliaryField} (hF : Fair J) {W : Wall} (hW : Occurs (walls false J) W) {s : Side}
include hF hW

/-- The mean of a live node. -/
theorem live_mean : ∀ a, Live (swp J W s a) → (Even a.length → (swp J W s a).mean = baseMean W s) ∧
    (¬Even a.length → (swp J W s a).mean = baseMean W s - 1 ∨ (swp J W s a).mean = baseMean W s + 1) := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun _ => ⟨fun _ => rfl, fun h => absurd ⟨0, rfl⟩ h⟩
  | append_singleton b i ih =>
    intro hl
    have h0 := heightGap_pos
    rw [swp_append] at hl
    obtain ⟨hb, hi⟩ := fold_child hl.1
    obtain ⟨i1, i2⟩ := ih hb
    have h2 := of_decide_eq_true hl.2
    obtain ⟨-, n1, n2⟩ := h2
    have e : (swp J W s (b ++ [i])).mean = (lay (swp J W s b)).label i / heightGap := by rw [swp_append]; rfl
    change (lay (swp J W s b)).label i / heightGap ≠ _ at n1
    change (lay (swp J W s b)).label i / heightGap ≠ _ at n2
    have h3 : (lay (swp J W s b)).label i / heightGap = (swp J W s b).mean - 1 ∨ (lay (swp J W s b)).label i / heightGap = (swp J W s b).mean + 1 := by
      rcases ((fine_facts hF hW s).2.1 b hb).2.2 i hi with h | h <;> rw [h]
      · left; field_simp
      · right; field_simp
    rw [e, List.length_append, List.length_singleton]
    by_cases hbe : Even b.length
    · rw [i1 hbe] at h3
      exact ⟨fun h => absurd h (by rw [Nat.not_even_iff_odd]; exact hbe.add_one), fun _ => h3⟩
    · refine ⟨fun _ => ?_, fun h => absurd (Nat.not_even_iff_odd.1 hbe).add_one h⟩
      rcases i2 hbe with h | h <;> rw [h] at h3 <;> rcases h3 with h3 | h3
      · exact absurd (by rw [h3]; ring) n1
      · rw [h3]; ring
      · rw [h3]; ring
      · exact absurd (by rw [h3]; ring) n2

omit hF hW in
theorem swp_node {a : List ℕ} (hl : Live (swp J W s a)) (b : List ℕ) :
    swp J W s (a ++ b) = from' (baseMean W s) (swp J W s a).domain (swp J W s a).mean (swp J W s a).field b := by
  rw [swp_append]
  obtain ⟨h1, h2⟩ := hl
  unfold from'
  congr 1
  generalize swp J W s a = N at h1 h2
  cases N
  simp only at h1 h2
  rw [h1, h2]

/-- The rim of a cell of the sweep lies in the full layer of the side. -/
theorem rim_full {a : List ℕ} (ha : a ≠ []) (hp : (swp J W s a).present = true) :
    frontier (points (swp J W s a).domain) ⊆ (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace := by
  obtain ⟨b, j, rfl⟩ : ∃ b j, a = b ++ [j] := by
    rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
    · exact absurd h0 ha
    · exact ⟨b, i, by simpa using h0⟩
  rw [swp_append] at hp ⊢
  obtain ⟨hbl, hj⟩ := fold_child hp
  refine (P211.frontier_cell ((fine_facts hF hW s).2.1 b hbl).1 j).trans ?_
  refine (sub_closed_iff (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).closed.isClosed).2 fun k hk => ?_
  exact (ok_facts hF.good hW s).1 b.length k ⟨b, rfl, hbl, hk⟩

/-- **In a live return the full layer of the node is that of the side.** -/
theorem full_live {a : List ℕ} (hl : Live (swp J W s a)) (he : Even a.length)
    (hG : GoodW (swp J W s a).domain ((swp J W s a).mean * heightGap) (swp J W s a).field)
    (hS : SideFine (swp J W s a).domain ((swp J W s a).mean * heightGap) (swp J W s a).field) :
    ∀ z ∈ points (swp J W s a).domain, z ∈ (fullLayer (swp J W s a).domain (swp J W s a).mean (swp J W s a).field).trace ↔
      z ∈ (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace := by
  obtain ⟨c, hc⟩ := P211.mean_int W s
  have hm := (live_mean hF hW a hl).1 he
  have hN := swp_node hl
  have hle := swp_le J W s a
  have hin := (ok_facts hF.good hW s).1
  have hout := (fine_facts hF hW s).1
  rw [hm] at hG hS hN ⊢
  rw [hc] at hG hS
  have hI := (hG c rfl).1
  have hO := (hS c rfl).1
  rw [← hc] at hI hO
  intro z hz
  constructor
  · intro h
    by_contra hn
    obtain ⟨k, hk, hs⟩ := P201.exists_bl ((swp J W s a).domain.isOpen.inter
      (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).closed.isClosed.isOpen_compl) ⟨hz, hn⟩
    obtain ⟨n, b, -, hb, hx⟩ := hO k (fun w hw => (hs hw).1) ⟨z, h, hk⟩
    rw [← hN b] at hb hx
    obtain ⟨w, h1, h2⟩ := hin (a ++ b).length k ⟨a ++ b, rfl, hb, hx⟩
    exact (hs h2).2 h1
  · intro h
    by_contra hn
    obtain ⟨k, hk, hs⟩ := P201.exists_bl ((swp J W s a).domain.isOpen.inter
      (fullLayer (swp J W s a).domain (baseMean W s) (swp J W s a).field).closed.isClosed.isOpen_compl) ⟨hz, hn⟩
    obtain ⟨n, b, -, hb, x, hx, hxk⟩ := hout k (fun w hw => hle (hs hw).1) ⟨z, h, hk⟩
    have hb : Live (swp J W s b) := hb
    have hx : x ∈ (lay (swp J W s b)).trace := hx
    have hxM : x ∈ points (swp J W s a).domain := (hs hxk).1
    have hcl := ((fine_facts hF hW s).2.1 b hb).2.1 hx
    obtain ⟨y, hya, hyb⟩ := _root_.mem_closure_iff.1 hcl _ (swp J W s a).domain.isOpen hxM
    have hbelow : ∀ r, b = a ++ r → False := by
      rintro r rfl
      rw [hN r] at hb hx
      obtain ⟨w, h1, h2⟩ := hI r.length k ⟨r, rfl, hb, x, hx, hxk⟩
      exact (hs h2).2 h1
    rcases fold_prefix a b _ hl.1 hb.1 y hya hyb with h | h
    · obtain ⟨r, rfl⟩ := h; exact hbelow r rfl
    · obtain ⟨r, hr⟩ := h
      cases r with
      | nil => rw [List.append_nil] at hr; exact hbelow [] (by rw [hr, List.append_nil])
      | cons j r =>
        subst hr
        have h2 : x ∈ points (cell (swp J W s b).domain (lay (swp J W s b)) j) := by
          rw [swp_append] at hxM
          exact fold_domain_le r (nextHalf (baseMean W s) (swp J W s b) j) hxM
        have h3 := P202.cell_le _ _ _ h2
        change x ∈ points (P202.offL _ _) at h3
        rw [P202.points_offL] at h3
        exact h3.2 hx

variable (hJ : Nice J)
include hJ

/-- **The plate of a live return**, also of the side itself. -/
theorem plate_live (hB : BothM (sideWindow W s) (lyr J W s) (W.datum s)) {a : List ℕ} (hl : Live (swp J W s a)) (he : Even a.length)
    (hN : NodeFacts (swp J W s a).domain (swp J W s a).mean (liftAtWall J W))
    (hf : (swp J W s a).field = restrictField (swp J W s a).domain (liftAtWall J W)) :
    Plate J (swp J W s a).domain (swp J W s a).mean (fullLayer (swp J W s a).domain (swp J W s a).mean (swp J W s a).field) := by
  obtain ⟨n1, n2, n3, -⟩ := hN
  have hm := (live_mean hF hW a hl).1 he
  have hle := swp_le J W s a
  rw [← hf] at n1 n2
  have hfull := full_live hF hW hl he n1 n2
  rw [hf] at hfull ⊢
  refine plate_core hJ hW hB (κ := 0) n3 (fun φ => by ring) (by rw [hm]; unfold baseMean; rw [div_mul_cancel₀ _ heightGap_pos.ne']; ring) hle
    (fun z hz => ?_) (fun X v hX z hz hzX => ?_) fun V u hV => ?_
  · rw [hfull z hz, ← lyr_full, mem_trace hJ hW]
    have hzW : z ∈ points (sideWindow W s) := hle hz
    rw [points_sideWindow (valid_of (hJ.valid false) hW)] at hzW
    exact ⟨fun h => h.2, fun h => ⟨subset_closure hzW, h⟩⟩
  · by_cases ha : a = []
    · subst ha; exact (inD_iff hJ hW).2 hX.1
    refine ⟨hX.1.1, ?_, fun h => active_not_wall hF hW ha hl hX.1.1 h⟩
    have hXv := valid_of (hJ.valid false) hX.1.1
    have hconn : IsPreconnected (points (sideWindow X v)) := by
      rcases P220.sideWindow_dirichlet hXv (hJ.noPole false X hX.1.1) v with h | h
      · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
      · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
    intro y hy
    by_contra hyD
    have hz2 : z ∈ points (sideWindow X v) := by rw [points_sideWindow hXv]; exact hzX
    obtain ⟨x, hx, hxf⟩ := ball_frontier hconn ⟨z, hz2, hz⟩ ⟨y, hy, hyD⟩
    have h1 := rim_full hF hW ha hl.1 hxf
    rw [← lyr_full, mem_trace hJ hW] at h1
    rw [points_sideWindow hXv] at hx
    exact h1.2 ⟨X, v, hX.1, hx⟩
  · have h1 : points (sideWindow V u) ⊆ points (sideWindow W s) := hV.2.1.trans hle
    refine (inD_iff hJ hW).1 ⟨hV.1, h1, fun h => hV.2.2 (Subset.antisymm hV.2.1 ?_)⟩
    rw [h]; exact hle

/-- **The plate of a finished cell.** -/
theorem plate_end (hM : P357.More false J) {a : List ℕ} (hp : (swp J W s a).present = true) (hn : ¬Live (swp J W s a))
    (hB : ∀ X t, Occurs (walls false J) X → X.side t ⊆ W.side s → BothM (sideWindow X t) (lyr J X t) (X.datum t))
    (hN : NodeFacts (swp J W s a).domain (swp J W s a).mean (liftAtWall J W))
    (hf : (swp J W s a).field = restrictField (swp J W s a).domain (liftAtWall J W)) :
    Plate J (swp J W s a).domain (swp J W s a).mean (fullLayer (swp J W s a).domain (swp J W s a).mean (swp J W s a).field) := by
  obtain ⟨X, t, hX, hs, hXD⟩ := terminal_wall hF hW hp hn
  obtain ⟨-, -, n3, n4⟩ := hN
  rw [hf]
  have hD : (swp J W s a).domain = sideWindow X t := TopologicalSpace.Opens.ext hXD.symm
  generalize (swp J W s a).mean = m at n3 n4 ⊢
  rw [hD] at n3 n4 ⊢
  have hsX := hJ.side false X hX t
  obtain ⟨⟨j, hj⟩, hg⟩ := gap_spec hJ hW hX
  have hm : m * heightGap = X.datum t + P209.gap J W X :=
    reads_unique (n4 hsX.tame) (reads_shift hsX.tame (fun φ _ => hg φ) hsX.self)
  refine plate_core hJ hX (hB X t hX hs) n3 hg hm Subset.rfl (fun z hz => ?_) (fun Y v hY z _ _ => (inD_iff hJ hX).2 hY.1)
    fun V u hV => (inD_iff hJ hX).1 hV
  have h1 := (hM.shift X hX t j).1
  rw [P357.first_eq, P357.first_eq, ← hj, ← hm] at h1
  have e : shift (liftAtWall J X) (P209.gap J W X) = liftAtWall J W := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [Lib.N21_2.shift_apply, hg φ]
  rw [e] at h1
  change (fullLayer (sideWindow X t) m (restrictField (sideWindow X t) (liftAtWall J W))).trace = (lyr J X t).trace at h1
  rw [h1, mem_trace hJ hX]
  rw [points_sideWindow (valid_of (hJ.valid false) hX)] at hz
  exact ⟨fun h => h.2, fun h => ⟨subset_closure hz, h⟩⟩
end

end CriticalFK.P1864
