import CriticalFK.P1494Cut
import CriticalFK.P580Component

/-! P1494: reading a valid candidate on the flag sphere: the curve, its side and its list of sites; and the lists of
sides along the tip, where equal entries at the two ends do not count. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486 P579

section Read
variable {p : ℕ} {D : S03.Disk p} {red : Bool} (J : JoinedDisk p D)

theorem place_eq : J.place = ⇑(plH J.sample) := (funext (plH_eq J.sample)).symm
theorem place_cont : Continuous J.place := by rw [place_eq]; exact (plH J.sample).continuous
theorem place_inj : Injective J.place := by rw [place_eq]; exact (plH J.sample).injective

theorem joined_exact {J : JoinedDisk p D} (hJ : Coloured.joinedAt red D = some J) : Coloured.ExactAt red J := by
  unfold Coloured.joinedAt at hJ
  split_ifs at hJ with hx
  · exact Option.some.inj hJ ▸ hx.choose_spec

theorem isSCC_place {A : Set ST1.Sphere} (hA : IsSCC A) : IsSCC (J.place ⁻¹' A) := by
  have h1 := isSCC_image (plH J.sample).symm.continuous.continuousOn (plH J.sample).symm.injective.injOn (subset_univ A) hA
  rwa [Homeomorph.image_symm, ← place_eq] at h1

/-- The sites of a valid candidate, all with their half edges on the drawn part. -/
theorem read_sites {coins : ℕ → Bool} {w : S19.SeparatorData ST1.Sphere ℕ}
    (hv : S19.ValidSeparator (Coloured.geometryOf J red 1 coins) w)
    (hr : w.realTrace = candidateRealTrace J.sample w.vertices) :
    ∃ L : List (Site (ST4.size J.index)), 2 ≤ L.length ∧ L.length ≤ w.vertices.length ∧ L.IsChain (Adj (mp J)) ∧
      (if w.circuit then L.dropLast.Nodup ∧ L.head? = L.getLast? else L.Nodup) ∧
      Tc (mp J) L = J.place ⁻¹' w.realTrace ∧ ∀ u ∈ L, half (mp J) u.1 ⊆ J.place ⁻¹' w.realTrace := by
  obtain ⟨h2, hc, hn, -⟩ := hv
  have hc : w.vertices.IsChain (siteAdjacent J.sample) := hc
  obtain ⟨hlt, hch⟩ := chain_code J.sample h2 hc
  have hT : Tc (mp J) (w.vertices.map (ofCode J.index)) = J.place ⁻¹' w.realTrace := by
    rw [hr, real_code]; exact (preimage_image_eq _ (place_inj J)).symm
  have hinj : ∀ l : List ℕ, (∀ i ∈ l, i < 4*(J.index+1)) → l.Nodup → (l.map (ofCode J.index)).Nodup := fun l hl hn =>
    hn.map_on fun a ha b hb e => ofCode_inj (hl a ha) (hl b hb) e
  by_cases hcirc : w.circuit = true
  · rw [ite_eq_left hcirc] at hn
    have hh : (w.vertices.map (ofCode J.index)).head? = (w.vertices.map (ofCode J.index)).getLast? := by
      rw [List.head?_map, List.getLast?_map, hn.2]
    refine ⟨_, by simpa using h2, by simp, hch, ?_, hT, ?_⟩
    · rw [ite_eq_left hcirc]
      refine ⟨?_, hh⟩
      rw [← List.map_dropLast]
      exact hinj _ (fun i hi => hlt i (List.mem_of_mem_dropLast hi)) hn.1
    · rw [← hT]; exact circuit_cover (mp J) (by simpa using h2) hh
  · rw [ite_eq_right hcirc] at hn
    obtain ⟨L, a1, a2, a3, a4, a5, a6⟩ := repair (mp J) (by simpa using h2) hch (hinj _ hlt hn)
    exact ⟨L, a1, by simpa using a2, a3, by rwa [ite_eq_right hcirc], a5.trans hT, fun u hu => hT ▸ a6 u hu⟩

/-- **A protected separator** on the flag sphere. -/
theorem read_sep {coins : ℕ → Bool} {w : S19.SeparatorData ST1.Sphere ℕ} {near far : Set (FlagSphere (mp J).1.val)}
    (hv : S19.ValidSeparator (Coloured.geometryOf J red 1 coins) w) (h1 : J.place '' near ⊆ w.side)
    (h2 : Disjoint (J.place '' far) (closure w.side))
    (h3 : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (J.place ⁻¹' w.realTrace)) (near ∪ far)) :
    Sep red J near far (J.place ⁻¹' range w.boundary) (J.place ⁻¹' w.realTrace) (J.place ⁻¹' w.side) := by
  obtain ⟨-, -, -, -, v1, v2, v3, v4, v5, -, v6, -, v7⟩ := hv
  have hcl : closure w.side = w.side ∪ range w.boundary := by rw [closure_eq_self_union_frontier, v7]
  refine ⟨v6.preimage (place_cont J), isSCC_place J (scc_of_curve w.boundary v2 v3), ?_, ?_, ?_, ?_, ?_, h3, ?_, ?_⟩
  · rw [← preimage_union, ← hcl, place_eq]; exact ((plH J.sample).preimage_closure _).symm
  · refine Disjoint.preimage _ ?_
    rw [← v7, v6.frontier_eq]; exact disjoint_sdiff_right
  · intro z hz
    obtain ⟨y, hy, he⟩ := v1 hz
    exact place_inj J he ▸ hy
  · rintro z ⟨hz, hK⟩
    have hz : J.place z ∈ w.realTrace ∪ w.capTrace := v4 ▸ hz
    by_contra hn
    have : J.place z ∈ (w.capTrace \ w.realTrace) ∩ (Coloured.geometryOf J red 1 coins).physical :=
      ⟨⟨hz.resolve_left hn, hn⟩, ⟨z, hK, rfl⟩⟩
    rw [v5] at this; exact this
  · exact preimage_mono (v4 ▸ subset_union_left)
  · exact image_subset_iff.1 h1
  · rw [disjoint_left]; intro z hz hz'
    refine disjoint_left.1 h2 ⟨z, hz, rfl⟩ ?_
    rw [hcl]; exact hz'

end Read

section Lists

theorem destutter_front (a : Bool) (l : List Bool) : ∀ n, (List.replicate n a ++ (a :: l)).destutter (· ≠ ·) = (a :: l).destutter (· ≠ ·)
  | 0 => rfl
  | n+1 => by
    have ih := destutter_front a l n
    rw [← ih]
    cases n with
    | zero =>
      simp only [List.replicate, List.cons_append, List.nil_append]
      rw [List.destutter_cons_cons, ite_eq_right (by simp), List.destutter_cons']
    | succ n =>
      simp only [List.replicate, List.cons_append]
      rw [List.destutter_cons_cons, ite_eq_right (by simp), List.destutter_cons']

theorem destutter'_back (a : Bool) : ∀ (l : List Bool) (c : Bool),
    (l ++ [a, a]).destutter' (· ≠ ·) c = (l ++ [a]).destutter' (· ≠ ·) c
  | [], c => by by_cases h : c = a <;> simp [List.destutter', h]
  | b :: l, c => by
    simp only [List.cons_append, List.destutter']
    rw [destutter'_back a l b, destutter'_back a l c]

theorem destutter_two (a : Bool) (l : List Bool) : (l ++ [a, a]).destutter (· ≠ ·) = (l ++ [a]).destutter (· ≠ ·) := by
  cases l with
  | nil => simp
  | cons b l => simp only [List.cons_append, List.destutter_cons']; exact destutter'_back a l b

theorem destutter_back (a : Bool) (l : List Bool) : ∀ n, ((l ++ [a]) ++ List.replicate n a).destutter (· ≠ ·) = (l ++ [a]).destutter (· ≠ ·)
  | 0 => by simp
  | n+1 => by
    rw [← destutter_back a l n]
    have e : (l ++ [a]) ++ List.replicate (n+1) a = (l ++ List.replicate n a) ++ [a, a] := by
      rw [List.append_assoc, List.append_assoc]; congr 1
      change List.replicate 1 a ++ List.replicate (n+1) a = List.replicate n a ++ List.replicate 2 a
      rw [List.replicate_append_replicate, List.replicate_append_replicate]; congr 1; omega
    have e' : (l ++ [a]) ++ List.replicate n a = (l ++ List.replicate n a) ++ [a] := by
      rw [List.append_assoc, List.append_assoc]; congr 1
      change List.replicate 1 a ++ List.replicate n a = List.replicate n a ++ List.replicate 1 a
      rw [List.replicate_append_replicate, List.replicate_append_replicate]; congr 1; omega
    rw [e, e', destutter_two]

/-- The list of an early block: false before it. -/
theorem early_list {f g : ℕ → Bool} {B o : ℕ} (h1 : ∀ u < B, f u = false) (h2 : ∀ i ≤ o, f (B + i) = g (o - i)) (h3 : g o = false) :
    ((List.range (B + o + 1)).map f).destutter (· ≠ ·) = ((List.range (o+1)).map fun i => g (o - i)).destutter (· ≠ ·) := by
  have e1 : (List.range (B + o + 1)).map f = List.replicate B false ++ (List.range (o+1)).map fun i => g (o - i) := by
    rw [show B + o + 1 = B + (o+1) by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    · rw [List.eq_replicate_iff]; simp only [List.length_map, List.length_range, true_and, List.mem_map, List.mem_range]
      rintro _ ⟨u, hu, rfl⟩; exact h1 u hu
    · refine List.map_congr_left fun i hi => ?_
      exact h2 i (by have := List.mem_range.1 hi; omega)
  rw [e1, List.range_succ_eq_map, List.map_cons, Nat.sub_zero, h3]
  exact destutter_front _ _ _

/-- The list of a late block: false after it. -/
theorem late_list {f g : ℕ → Bool} {b o L : ℕ} (hL : b + o < L) (h1 : ∀ u ≤ L, b + o ≤ u → f u = false) (h2 : ∀ i ≤ o, f (b + i) = g i) :
    (((List.range (L + 1)).drop b).map f).destutter (· ≠ ·) = ((List.range (o+1)).map g).destutter (· ≠ ·) := by
  obtain ⟨M, rfl⟩ : ∃ M, L = b + o + M := ⟨L - (b+o), by omega⟩
  have h3 : g o = false := by rw [← h2 o le_rfl]; exact h1 _ (by omega) le_rfl
  have e1 : ((List.range (b + o + M + 1)).drop b).map f = (List.range (o+1)).map g ++ List.replicate M false := by
    rw [show b + o + M + 1 = b + ((o+1) + M) by omega, List.range_add, List.drop_left' (by simp), List.map_map, List.range_add,
      List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      exact h2 i (by have := List.mem_range.1 hi; omega)
    · rw [List.eq_replicate_iff]; simp only [List.length_map, List.length_range, true_and, List.mem_map, List.mem_range]
      rintro _ ⟨u, hu, rfl⟩
      exact h1 (b + (o + 1 + u)) (by omega) (by omega)
  rw [e1, List.range_succ, List.map_append, List.map_singleton, h3]
  exact destutter_back _ _ _

/-- An odd number of changes. -/
theorem odd_of {l : List Bool} {a b : Bool} (h1 : l.head? = some a) (h2 : l.getLast? = some b) (hab : a ≠ b) :
    Odd (S20.sideSwitches (l.destutter (· ≠ ·))) := by
  cases l with
  | nil => simp at h1
  | cons c l =>
    obtain rfl : c = a := by simpa using h1
    obtain ⟨h3, h4⟩ := P580.destutter_ends c l
    cases hx : (c :: l).destutter (· ≠ ·) with
    | nil => rw [hx] at h3; simp at h3
    | cons x xs =>
      rw [hx] at h3 h4
      obtain rfl : x = c := by simpa using h3
      rw [P580.odd_iff, h4, h2]
      exact fun e => hab (Option.some.inj e).symm

end Lists
end CriticalFK.P1494
