import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1
-- Credit: @EtienneLefranc

/-!
Elementary structural Ramsey proof of universal containment for the 7-vertex template
(mask `8757838336`, complement equal to the 6-vertex tree `1-2-3(-6)-4-5` plus isolated `0`)
inside the complement of every triangle-free graph `C` on `Fin 13`.
Case analysis on the independence number `α(C)`:
- `α(C) ≥ 7`: direct embedding into an independent 7-set;
- `α(C) = 6`: vertex of degree ≤ 3 into `I`, or complement `R` is independent of size 7;
- `α(C) = 5`: degree-1/degree-2 embeddings, intersection-1 pair embedding, or twin-`R₂` swap;
- `α(C) ≤ 4`: `C` is 4-regular; double-counting on `B = (N[u₀])ᶜ` isolates a 6-vertex induced
  subgraph `S ⊆ B` with degree sum 8 and `α(C[S]) ≤ 3`, forcing degree sequence `(2,2,1,1,1,1)`
  with adjacent degree-2 vertices, which embeds directly with `u₀`.
-/

namespace Erdos1182R2H2R1H1R1H1

open SimpleGraph

private abbrev G7 : SimpleGraph (Fin 7) :=
  { Adj := fun i j => i ≠ j ∧ (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false
    symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
    loopless := ⟨by simp⟩ }

private abbrev allowedPair (i j : Fin 7) : Prop :=
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)

private lemma not_allowedPair_of_bit_false :
    ∀ i j : Fin 7,
      (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false →
      ¬ allowedPair i j := by
  decide

private lemma embed_of_fun {C : SimpleGraph (Fin 13)} (f : Fin 7 → Fin 13)
    (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin 7, C.Adj (f i) (f j) → allowedPair i j) :
    G7 ⊑ Cᶜ := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  refine ⟨fun heq => hij.1 (hinj heq), fun hC => ?_⟩
  exact not_allowedPair_of_bit_false i j hij.2 (hadj i j hC)

private def vec7 (v0 v1 v2 v3 v4 v5 v6 : Fin 13) : Fin 7 → Fin 13
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6

private lemma vec7_injective_of_card {v0 v1 v2 v3 v4 v5 v6 : Fin 13}
    (hcard : ({v0, v1, v2, v3, v4, v5, v6} : Finset (Fin 13)).card = 7) :
    Function.Injective (vec7 v0 v1 v2 v3 v4 v5 v6) := by
  have himg : Finset.univ.image (vec7 v0 v1 v2 v3 v4 v5 v6) = {v0, v1, v2, v3, v4, v5, v6} := by
    ext x
    simp [vec7, Fin.exists_fin_succ, eq_comm]
  have hinj := Finset.card_image_iff.mp (by rw [himg, hcard]; decide)
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

open scoped Classical

private lemma exists_superset_card_eq {α : Type*} [DecidableEq α] {A I : Finset α} {k : ℕ}
    (hAI : A ⊆ I) (hAk : A.card ≤ k) (hkI : k ≤ I.card) :
    ∃ A', A ⊆ A' ∧ A' ⊆ I ∧ A'.card = k := by
  have hdiff : k - A.card ≤ (I \ A).card := by
    rw [Finset.card_sdiff_of_subset hAI]
    omega
  obtain ⟨B, hBI, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ B, Finset.subset_union_left,
    Finset.union_subset hAI (hBI.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hBI disjoint_sdiff_self_right),
    hBcard]
  omega

private def Indep (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ C.Adj u v

private lemma Indep.subset {C : SimpleGraph (Fin 13)} {S T : Finset (Fin 13)}
    (hTS : T ⊆ S) (hS : Indep C S) : Indep C T :=
  fun u hu v hv => hS u (hTS hu) v (hTS hv)

private lemma Indep.insert {C : SimpleGraph (Fin 13)} {S : Finset (Fin 13)} {x : Fin 13}
    (hS : Indep C S) (hx : ∀ u ∈ S, ¬ C.Adj x u) : Indep C (insert x S) := by
  intro u hu v hv
  rcases Finset.mem_insert.mp hu with rfl | huS
  · rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact C.irrefl
    · exact hx v hvS
  · rcases Finset.mem_insert.mp hv with rfl | hvS
    · intro h
      exact hx u huS h.symm
    · exact hS u huS v hvS

private lemma no_triangle {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {a b c : Fin 13} (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c) : False :=
  hcf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private noncomputable def nbrsIn (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) (v : Fin 13) :
    Finset (Fin 13) :=
  S.filter (C.Adj v)

private noncomputable def degIn (C : SimpleGraph (Fin 13)) (S : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  (nbrsIn C S v).card

private lemma mem_nbrsIn {C : SimpleGraph (Fin 13)} {S : Finset (Fin 13)} {v w : Fin 13} :
    w ∈ nbrsIn C S v ↔ w ∈ S ∧ C.Adj v w := by
  simp [nbrsIn]

private lemma nbrsIn_subset {C : SimpleGraph (Fin 13)} (S : Finset (Fin 13)) (v : Fin 13) :
    nbrsIn C S v ⊆ S := by
  intro w hw
  exact (mem_nbrsIn.mp hw).1

private lemma indep_nbrsIn {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    (S : Finset (Fin 13)) (v : Fin 13) : Indep C (nbrsIn C S v) := by
  intro a ha b hb hab
  exact no_triangle hcf (mem_nbrsIn.mp ha).2 (mem_nbrsIn.mp hb).2 hab

private lemma disjoint_nbrsIn_of_adj {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    (S : Finset (Fin 13)) {u v : Fin 13} (huv : C.Adj u v) :
    Disjoint (nbrsIn C S u) (nbrsIn C S v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact no_triangle hcf huv (mem_nbrsIn.mp hwu).2 (mem_nbrsIn.mp hwv).2

private lemma card_nonNbrsIn {C : SimpleGraph (Fin 13)} {S : Finset (Fin 13)} {u : Fin 13}
    (hu : u ∈ S) :
    ((S.erase u) \ nbrsIn C S u).card = S.card - 1 - degIn C S u := by
  have hsub : nbrsIn C S u ⊆ S.erase u := by
    intro w hw
    rcases mem_nbrsIn.mp hw with ⟨hwS, huw⟩
    exact Finset.mem_erase.mpr ⟨huw.ne.symm, hwS⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hu]
  rfl

private lemma sum_degIn_comm (C : SimpleGraph (Fin 13)) (X Y : Finset (Fin 13)) :
    ∑ x ∈ X, degIn C Y x = ∑ y ∈ Y, degIn C X y := by
  have h1 : ∀ x, degIn C Y x = ∑ y ∈ Y, if C.Adj x y then 1 else 0 := by
    intro x
    simp only [degIn, nbrsIn, Finset.card_filter]
  have h2 : ∀ y, degIn C X y = ∑ x ∈ X, if C.Adj y x then 1 else 0 := by
    intro y
    simp only [degIn, nbrsIn, Finset.card_filter]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [C.adj_comm]

private lemma degIn_insert_of_notMem (C : SimpleGraph (Fin 13)) {S : Finset (Fin 13)} {a v : Fin 13}
    (ha : a ∉ S) :
    degIn C (insert a S) v = degIn C S v + if C.Adj v a then 1 else 0 := by
  simp only [degIn, nbrsIn, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hmem
    exact ha (Finset.mem_filter.mp hmem).1
  · omega

private lemma even_sum_degIn (C : SimpleGraph (Fin 13)) (W : Finset (Fin 13)) :
    Even (∑ u ∈ W, degIn C W u) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_deg : degIn C (insert a s) a = degIn C s a := by
      rw [degIn_insert_of_notMem C ha, if_neg C.irrefl, add_zero]
    have hs_sum : ∑ u ∈ s, degIn C (insert a s) u =
        (∑ u ∈ s, degIn C s u) + degIn C s a := by
      have hterm : ∀ u ∈ s, degIn C (insert a s) u =
          degIn C s u + if C.Adj u a then 1 else 0 :=
        fun u _ => degIn_insert_of_notMem C ha
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      simp only [degIn, nbrsIn, Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [C.adj_comm]
    rw [ha_deg, hs_sum]
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + degIn C s a, ?_⟩
    omega

/- ### Helper 0: Elementary Ramsey Bounds -/

private lemma exists_indep_two {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {U : Finset (Fin 13)} (hU : 3 ≤ U.card) :
    ∃ J ⊆ U, Indep C J ∧ J.card = 2 := by
  by_cases h : ∃ u ∈ U, 2 ≤ degIn C U u
  · obtain ⟨u, _, hdu⟩ := h
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdu
    exact ⟨J, hJsub.trans (nbrsIn_subset U u), (indep_nbrsIn hcf U u).subset hJsub, hJcard⟩
  · push Not at h
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hdu : degIn C U u ≤ 1 := Nat.lt_succ_iff.mp (h u hu)
    have hrem : 1 ≤ ((U.erase u) \ nbrsIn C U u).card := by
      rw [card_nonNbrsIn hu]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_nbrsIn] at hv
    refine ⟨{u, v}, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]
        exact hv.1.2
    · refine (Indep.insert (S := {v}) (fun a ha b hb => ?_) (fun a ha => ?_))
      · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact C.irrefl
      · rw [Finset.mem_singleton.mp ha]
        intro huv
        exact hv.2 ⟨hv.1.2, huv⟩
    · rw [Finset.card_pair hv.1.1.symm]

private lemma exists_indep_three {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {U : Finset (Fin 13)} (hU : 6 ≤ U.card) :
    ∃ J ⊆ U, Indep C J ∧ J.card = 3 := by
  by_cases h : ∃ u ∈ U, 3 ≤ degIn C U u
  · obtain ⟨u, _, hdu⟩ := h
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdu
    exact ⟨J, hJsub.trans (nbrsIn_subset U u), (indep_nbrsIn hcf U u).subset hJsub, hJcard⟩
  · push Not at h
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hdu : degIn C U u ≤ 2 := Nat.lt_succ_iff.mp (h u hu)
    have hrem : 3 ≤ ((U.erase u) \ nbrsIn C U u).card := by
      rw [card_nonNbrsIn hu]
      omega
    obtain ⟨J, hJsub, hJind, hJcard⟩ := exists_indep_two hcf hrem
    have huJ : u ∉ J := fun huin => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub huin)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hu (hJsub.trans (Finset.sdiff_subset.trans (Finset.erase_subset u U)))
    · refine hJind.insert fun w hw huw => ?_
      have hw' := Finset.mem_sdiff.mp (hJsub hw)
      exact hw'.2 (mem_nbrsIn.mpr ⟨(Finset.mem_erase.mp hw'.1).2, huw⟩)
    · rw [Finset.card_insert_of_notMem huJ, hJcard]

private lemma exists_indep_four {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {U : Finset (Fin 13)} (hU : 9 ≤ U.card) :
    ∃ J ⊆ U, Indep C J ∧ J.card = 4 := by
  obtain ⟨W, hWU, hWcard⟩ := Finset.exists_subset_card_eq hU
  by_cases h : ∃ u ∈ W, 4 ≤ degIn C W u
  · obtain ⟨u, _, hdu⟩ := h
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdu
    exact ⟨J, (hJsub.trans (nbrsIn_subset W u)).trans hWU,
      (indep_nbrsIn hcf W u).subset hJsub, hJcard⟩
  · push Not at h
    have hex : ∃ u ∈ W, degIn C W u ≤ 2 := by
      by_contra hall
      push Not at hall
      have h3 : ∀ u ∈ W, degIn C W u = 3 := by
        intro u hu
        have hlt := h u hu
        have hgt := hall u hu
        omega
      have hsum : ∑ u ∈ W, degIn C W u = 27 := by
        rw [Finset.sum_congr rfl h3, Finset.sum_const, hWcard]
        rfl
      obtain ⟨k, hk⟩ := even_sum_degIn C W
      omega
    obtain ⟨u, huW, hdu⟩ := hex
    have hrem : 6 ≤ ((W.erase u) \ nbrsIn C W u).card := by
      rw [card_nonNbrsIn huW, hWcard]
      omega
    obtain ⟨J, hJsub, hJind, hJcard⟩ := exists_indep_three hcf hrem
    have huJ : u ∉ J := fun huin => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub huin)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · exact (Finset.insert_subset huW
        (hJsub.trans (Finset.sdiff_subset.trans (Finset.erase_subset u W)))).trans hWU
    · refine hJind.insert fun w hw huw => ?_
      have hw' := Finset.mem_sdiff.mp (hJsub hw)
      exact hw'.2 (mem_nbrsIn.mpr ⟨(Finset.mem_erase.mp hw'.1).2, huw⟩)
    · rw [Finset.card_insert_of_notMem huJ, hJcard]

/- ### Case 1: Independent Set of Size ≥ 7 -/

private lemma embed_of_indep_seven {C : SimpleGraph (Fin 13)} {I : Finset (Fin 13)}
    (hI : Indep C I) (hcard : 7 ≤ I.card) : G7 ⊑ Cᶜ := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hcard
  let e := J.orderEmbOfFin hJcard
  refine embed_of_fun e e.injective fun i j hij => ?_
  exfalso
  exact hI (e i) (hJI (J.orderEmbOfFin_mem hJcard i))
    (e j) (hJI (J.orderEmbOfFin_mem hJcard j)) hij

/- ### Case 2: Independent Set of Size 6 -/

private lemma embed_of_indep_six {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {I : Finset (Fin 13)} (hI : Indep C I) (hcard : I.card = 6) : G7 ⊑ Cᶜ := by
  let R := Finset.univ \ I
  have hRcard : R.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hcard]
  by_cases hsub : ∃ y ∈ R, degIn C I y ≤ 3
  · obtain ⟨y, hyR, hdy⟩ := hsub
    have hyI : y ∉ I := (Finset.mem_sdiff.mp hyR).2
    obtain ⟨A', hNA, hA'I, hA'card⟩ :=
      exists_superset_card_eq (nbrsIn_subset I y) hdy (by omega)
    let D := I \ A'
    have hDcard : D.card = 3 := by
      rw [Finset.card_sdiff_of_subset hA'I, hcard, hA'card]
    obtain ⟨a0, a1, a2, _, _, _, hA'eq⟩ := Finset.card_eq_three.mp hA'card
    obtain ⟨d0, d1, d2, _, _, _, hDeq⟩ := Finset.card_eq_three.mp hDcard
    have hset : ({d0, d1, a0, y, a1, d2, a2} : Finset (Fin 13)) = insert y I := by
      have hU : A' ∪ D = I := Finset.union_sdiff_of_subset hA'I
      rw [← hU, hA'eq, hDeq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have h7card : ({d0, d1, a0, y, a1, d2, a2} : Finset (Fin 13)).card = 7 := by
      rw [hset, Finset.card_insert_of_notMem hyI, hcard]
    have ha0 : a0 ∈ I := hA'I (by rw [hA'eq]; simp)
    have ha1 : a1 ∈ I := hA'I (by rw [hA'eq]; simp)
    have ha2 : a2 ∈ I := hA'I (by rw [hA'eq]; simp)
    have hd0D : d0 ∈ D := by rw [hDeq]; simp
    have hd1D : d1 ∈ D := by rw [hDeq]; simp
    have hd2D : d2 ∈ D := by rw [hDeq]; simp
    have hnoD : ∀ d ∈ D, ¬ C.Adj y d := by
      intro d hd hC
      have hdI : d ∈ I := (Finset.mem_sdiff.mp hd).1
      have hdA : d ∉ A' := (Finset.mem_sdiff.mp hd).2
      exact hdA (hNA (mem_nbrsIn.mpr ⟨hdI, hC⟩))
    have hd0 : d0 ∈ I := (Finset.mem_sdiff.mp hd0D).1
    have hd1 : d1 ∈ I := (Finset.mem_sdiff.mp hd1D).1
    have hd2 : d2 ∈ I := (Finset.mem_sdiff.mp hd2D).1
    refine embed_of_fun (vec7 d0 d1 a0 y a1 d2 a2) (vec7_injective_of_card h7card) ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [vec7] at hij <;> first
      | exact absurd hij (hI _ (by assumption) _ (by assumption))
      | exact absurd hij (hnoD _ (by assumption))
      | exact absurd hij.symm (hnoD _ (by assumption))
      | exact absurd hij C.irrefl
      | decide
  · push Not at hsub
    have hRind : Indep C R := by
      intro x hx y hy hxy
      have hdisj := disjoint_nbrsIn_of_adj hcf I hxy
      have hle : (nbrsIn C I x ∪ nbrsIn C I y).card ≤ I.card :=
        Finset.card_le_card (Finset.union_subset (nbrsIn_subset I x) (nbrsIn_subset I y))
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have hx4 : 4 ≤ degIn C I x := hsub x hx
      have hy4 : 4 ≤ degIn C I y := hsub y hy
      unfold degIn at hx4 hy4
      omega
    exact embed_of_indep_seven hRind (by omega)

/- ### Case 3: Independent Set of Size 5 -/

private lemma embed_5_deg1_deg2 {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {I : Finset (Fin 13)} (hI : Indep C I) (hIcard : I.card = 5)
    {x y : Fin 13} (hxI : x ∉ I) (hyI : y ∉ I) (hxy : x ≠ y)
    (hdx : degIn C I x ≤ 2) (hdy : degIn C I y ≤ 1) : G7 ⊑ Cᶜ := by
  by_cases hadjxy : C.Adj x y
  · have hdisj : Disjoint (nbrsIn C I x) (nbrsIn C I y) := disjoint_nbrsIn_of_adj hcf I hadjxy
    have hNy_sub : nbrsIn C I y ⊆ I \ nbrsIn C I x :=
      Finset.subset_sdiff.mpr ⟨nbrsIn_subset I y, hdisj.symm⟩
    have hcard1 : 1 ≤ (I \ nbrsIn C I x).card := by
      rw [Finset.card_sdiff_of_subset (nbrsIn_subset I x), hIcard]
      unfold degIn at hdx
      omega
    obtain ⟨B, hNyB, hBIx, hBcard⟩ := exists_superset_card_eq hNy_sub hdy hcard1
    have hBI : B ⊆ I := hBIx.trans Finset.sdiff_subset
    have hNx_sub : nbrsIn C I x ⊆ I \ B := by
      refine Finset.subset_sdiff.mpr ⟨nbrsIn_subset I x, ?_⟩
      exact Finset.disjoint_of_subset_right hBIx disjoint_sdiff_self_right
    have hIBcard : (I \ B).card = 4 := by
      rw [Finset.card_sdiff_of_subset hBI, hIcard, hBcard]
    obtain ⟨A, hNxA, hAIB, hAcard⟩ := exists_superset_card_eq hNx_sub hdx (by omega)
    let D := (I \ B) \ A
    have hDcard : D.card = 2 := by
      rw [Finset.card_sdiff_of_subset hAIB, hIBcard, hAcard]
    obtain ⟨b0, hBeq⟩ := Finset.card_eq_one.mp hBcard
    obtain ⟨a0, a1, _, hAeq⟩ := Finset.card_eq_two.mp hAcard
    obtain ⟨d0, d1, _, hDeq⟩ := Finset.card_eq_two.mp hDcard
    have hset : ({d0, b0, y, x, a0, d1, a1} : Finset (Fin 13)) = insert x (insert y I) := by
      have hU1 : A ∪ D = I \ B := Finset.union_sdiff_of_subset hAIB
      have hU2 : B ∪ (I \ B) = I := Finset.union_sdiff_of_subset hBI
      rw [← hU2, ← hU1, hBeq, hAeq, hDeq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have h7card : ({d0, b0, y, x, a0, d1, a1} : Finset (Fin 13)).card = 7 := by
      rw [hset, Finset.card_insert_of_notMem (by simp [hxy, hxI]),
        Finset.card_insert_of_notMem hyI, hIcard]
    have hb0 : b0 ∈ I := hBI (by rw [hBeq]; simp)
    have ha0 : a0 ∈ I := (hAIB.trans Finset.sdiff_subset) (by rw [hAeq]; simp)
    have ha1 : a1 ∈ I := (hAIB.trans Finset.sdiff_subset) (by rw [hAeq]; simp)
    have hd0 : d0 ∈ I := ((Finset.sdiff_subset.trans Finset.sdiff_subset) (by rw [hDeq]; simp : d0 ∈ D))
    have hd1 : d1 ∈ I := ((Finset.sdiff_subset.trans Finset.sdiff_subset) (by rw [hDeq]; simp : d1 ∈ D))
    have hnoxB : ¬ C.Adj x b0 := by
      intro hC
      have hb0_in : b0 ∈ nbrsIn C I x := mem_nbrsIn.mpr ⟨hb0, hC⟩
      have hb0_not : b0 ∉ B := (Finset.mem_sdiff.mp (hNx_sub hb0_in)).2
      exact hb0_not (by rw [hBeq]; simp)
    have hnoxD : ∀ d ∈ D, ¬ C.Adj x d := by
      intro d hd hC
      have hdI : d ∈ I := Finset.sdiff_subset (Finset.sdiff_subset hd)
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      exact hdA (hNxA (mem_nbrsIn.mpr ⟨hdI, hC⟩))
    have hnoyIB : ∀ v ∈ I \ B, ¬ C.Adj y v := by
      intro v hv hC
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      exact hvB (hNyB (mem_nbrsIn.mpr ⟨hvI, hC⟩))
    have ha0IB : a0 ∈ I \ B := hAIB (by rw [hAeq]; simp)
    have ha1IB : a1 ∈ I \ B := hAIB (by rw [hAeq]; simp)
    have hd0D : d0 ∈ D := by rw [hDeq]; simp
    have hd1D : d1 ∈ D := by rw [hDeq]; simp
    have hd0IB : d0 ∈ I \ B := Finset.sdiff_subset hd0D
    have hd1IB : d1 ∈ I \ B := Finset.sdiff_subset hd1D
    refine embed_of_fun (vec7 d0 b0 y x a0 d1 a1) (vec7_injective_of_card h7card) ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [vec7] at hij <;> first
      | exact absurd hij (hI _ (by assumption) _ (by assumption))
      | exact absurd hij hnoxB
      | exact absurd hij.symm hnoxB
      | exact absurd hij (hnoxD _ (by assumption))
      | exact absurd hij.symm (hnoxD _ (by assumption))
      | exact absurd hij (hnoyIB _ (by assumption))
      | exact absurd hij.symm (hnoyIB _ (by assumption))
      | exact absurd hij C.irrefl
      | decide
  · obtain ⟨B, hNyB, hBI, hBcard⟩ :=
      exists_superset_card_eq (nbrsIn_subset I y) hdy (by omega)
    have hIBcard : (I \ B).card = 4 := by
      rw [Finset.card_sdiff_of_subset hBI, hIcard, hBcard]
    have hNx_card : (nbrsIn C I x \ B).card ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans hdx
    have hNx_sub : nbrsIn C I x \ B ⊆ I \ B :=
      Finset.sdiff_subset_sdiff (nbrsIn_subset I x) Finset.Subset.rfl
    obtain ⟨A, hNxA, hAIB, hAcard⟩ := exists_superset_card_eq hNx_sub hNx_card (by omega)
    let D := (I \ B) \ A
    have hDcard : D.card = 2 := by
      rw [Finset.card_sdiff_of_subset hAIB, hIBcard, hAcard]
    obtain ⟨b0, hBeq⟩ := Finset.card_eq_one.mp hBcard
    obtain ⟨a0, a1, _, hAeq⟩ := Finset.card_eq_two.mp hAcard
    obtain ⟨d0, d1, _, hDeq⟩ := Finset.card_eq_two.mp hDcard
    have hset : ({d0, y, b0, x, a0, d1, a1} : Finset (Fin 13)) = insert x (insert y I) := by
      have hU1 : A ∪ D = I \ B := Finset.union_sdiff_of_subset hAIB
      have hU2 : B ∪ (I \ B) = I := Finset.union_sdiff_of_subset hBI
      rw [← hU2, ← hU1, hBeq, hAeq, hDeq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have h7card : ({d0, y, b0, x, a0, d1, a1} : Finset (Fin 13)).card = 7 := by
      rw [hset, Finset.card_insert_of_notMem (by simp [hxy, hxI]),
        Finset.card_insert_of_notMem hyI, hIcard]
    have hb0 : b0 ∈ I := hBI (by rw [hBeq]; simp)
    have ha0 : a0 ∈ I := (hAIB.trans Finset.sdiff_subset) (by rw [hAeq]; simp)
    have ha1 : a1 ∈ I := (hAIB.trans Finset.sdiff_subset) (by rw [hAeq]; simp)
    have hd0D : d0 ∈ D := by rw [hDeq]; simp
    have hd1D : d1 ∈ D := by rw [hDeq]; simp
    have hd0IB : d0 ∈ I \ B := Finset.sdiff_subset hd0D
    have hd1IB : d1 ∈ I \ B := Finset.sdiff_subset hd1D
    have hd0 : d0 ∈ I := (Finset.mem_sdiff.mp hd0IB).1
    have hd1 : d1 ∈ I := (Finset.mem_sdiff.mp hd1IB).1
    have ha0IB : a0 ∈ I \ B := hAIB (by rw [hAeq]; simp)
    have ha1IB : a1 ∈ I \ B := hAIB (by rw [hAeq]; simp)
    have hnoxD : ∀ d ∈ D, ¬ C.Adj x d := by
      intro d hd hC
      have hdIB : d ∈ I \ B := Finset.sdiff_subset hd
      have hdI : d ∈ I := (Finset.mem_sdiff.mp hdIB).1
      have hdB : d ∉ B := (Finset.mem_sdiff.mp hdIB).2
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      exact hdA (hNxA (Finset.mem_sdiff.mpr ⟨mem_nbrsIn.mpr ⟨hdI, hC⟩, hdB⟩))
    have hnoyIB : ∀ v ∈ I \ B, ¬ C.Adj y v := by
      intro v hv hC
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
      exact hvB (hNyB (mem_nbrsIn.mpr ⟨hvI, hC⟩))
    refine embed_of_fun (vec7 d0 y b0 x a0 d1 a1) (vec7_injective_of_card h7card) ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [vec7] at hij <;> first
      | exact absurd hij (hI _ (by assumption) _ (by assumption))
      | exact absurd hij hadjxy
      | exact absurd hij.symm hadjxy
      | exact absurd hij (hnoxD _ (by assumption))
      | exact absurd hij.symm (hnoxD _ (by assumption))
      | exact absurd hij (hnoyIB _ (by assumption))
      | exact absurd hij.symm (hnoyIB _ (by assumption))
      | exact absurd hij C.irrefl
      | decide

private lemma embed_5_pair_inter1 {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {I : Finset (Fin 13)} (hI : Indep C I) (hIcard : I.card = 5)
    {x y : Fin 13} (hxI : x ∉ I) (hyI : y ∉ I)
    (hdx : degIn C I x = 2) (hdy : degIn C I y = 2)
    (hinter : (nbrsIn C I x ∩ nbrsIn C I y).card = 1) : G7 ⊑ Cᶜ := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [Finset.inter_self] at hinter
    unfold degIn at hdx
    omega
  obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hinter
  have hw_mem : w ∈ nbrsIn C I x ∩ nbrsIn C I y := by rw [hweq]; simp
  have hwx : w ∈ nbrsIn C I x := (Finset.mem_inter.mp hw_mem).1
  have hwy : w ∈ nbrsIn C I y := (Finset.mem_inter.mp hw_mem).2
  have hxw_adj : C.Adj x w := (mem_nbrsIn.mp hwx).2
  have hyw_adj : C.Adj y w := (mem_nbrsIn.mp hwy).2
  have hnoxy : ¬ C.Adj x y := fun hxy_adj => no_triangle hcf hxy_adj hxw_adj hyw_adj
  have hx_er : ((nbrsIn C I x).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hwx]
    unfold degIn at hdx
    omega
  have hy_er : ((nbrsIn C I y).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hwy]
    unfold degIn at hdy
    omega
  obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hx_er
  obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hy_er
  have ha_er : a ∈ (nbrsIn C I x).erase w := by rw [haeq]; simp
  have hb_er : b ∈ (nbrsIn C I y).erase w := by rw [hbeq]; simp
  have haw : a ≠ w := (Finset.mem_erase.mp ha_er).1
  have hbw : b ≠ w := (Finset.mem_erase.mp hb_er).1
  have hax : a ∈ nbrsIn C I x := (Finset.mem_erase.mp ha_er).2
  have hby : b ∈ nbrsIn C I y := (Finset.mem_erase.mp hb_er).2
  have hab : a ≠ b := by
    rintro rfl
    have ha_in : a ∈ nbrsIn C I x ∩ nbrsIn C I y := Finset.mem_inter.mpr ⟨hax, hby⟩
    rw [hweq, Finset.mem_singleton] at ha_in
    exact haw ha_in
  have hNx_eq : nbrsIn C I x = {w, a} := by
    rw [← Finset.insert_erase hwx, haeq]
  have hNy_eq : nbrsIn C I y = {w, b} := by
    rw [← Finset.insert_erase hwy, hbeq]
  have hwI : w ∈ I := (mem_nbrsIn.mp hwx).1
  have haI : a ∈ I := (mem_nbrsIn.mp hax).1
  have hbI : b ∈ I := (mem_nbrsIn.mp hby).1
  have h3sub : ({w, a, b} : Finset (Fin 13)) ⊆ I := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3card : ({w, a, b} : Finset (Fin 13)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [haw.symm, hbw.symm]), Finset.card_pair hab]
  let D := I \ {w, a, b}
  have hDcard : D.card = 2 := by
    rw [Finset.card_sdiff_of_subset h3sub, hIcard, h3card]
  obtain ⟨r0, r1, _, hDeq⟩ := Finset.card_eq_two.mp hDcard
  have hset : ({r0, a, x, w, y, b, r1} : Finset (Fin 13)) = insert x (insert y I) := by
    have hU : ({w, a, b} : Finset (Fin 13)) ∪ D = I := Finset.union_sdiff_of_subset h3sub
    rw [← hU, hDeq]
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have h7card : ({r0, a, x, w, y, b, r1} : Finset (Fin 13)).card = 7 := by
    rw [hset, Finset.card_insert_of_notMem (by simp [hxy, hxI]),
      Finset.card_insert_of_notMem hyI, hIcard]
  have hr0D : r0 ∈ D := by rw [hDeq]; simp
  have hr1D : r1 ∈ D := by rw [hDeq]; simp
  have hr0I : r0 ∈ I := (Finset.mem_sdiff.mp hr0D).1
  have hr1I : r1 ∈ I := (Finset.mem_sdiff.mp hr1D).1
  have hnox : ∀ v ∈ I, v ≠ w → v ≠ a → ¬ C.Adj x v := by
    intro v hv hvw hva hC
    have hvN : v ∈ nbrsIn C I x := mem_nbrsIn.mpr ⟨hv, hC⟩
    rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hvN
    rcases hvN with rfl | rfl <;> contradiction
  have hnoy : ∀ v ∈ I, v ≠ w → v ≠ b → ¬ C.Adj y v := by
    intro v hv hvw hvb hC
    have hvN : v ∈ nbrsIn C I y := mem_nbrsIn.mpr ⟨hv, hC⟩
    rw [hNy_eq, Finset.mem_insert, Finset.mem_singleton] at hvN
    rcases hvN with rfl | rfl <;> contradiction
  have hr0_not : r0 ∉ ({w, a, b} : Finset (Fin 13)) := (Finset.mem_sdiff.mp hr0D).2
  have hr1_not : r1 ∉ ({w, a, b} : Finset (Fin 13)) := (Finset.mem_sdiff.mp hr1D).2
  have hr0w : r0 ≠ w := fun h => hr0_not (by simp [h])
  have hr0a : r0 ≠ a := fun h => hr0_not (by simp [h])
  have hr0b : r0 ≠ b := fun h => hr0_not (by simp [h])
  have hr1w : r1 ≠ w := fun h => hr1_not (by simp [h])
  have hr1a : r1 ≠ a := fun h => hr1_not (by simp [h])
  have hr1b : r1 ≠ b := fun h => hr1_not (by simp [h])
  have hxb : ¬ C.Adj x b := hnox b hbI hbw hab.symm
  have hya : ¬ C.Adj y a := hnoy a haI haw hab
  have hxr0 : ¬ C.Adj x r0 := hnox r0 hr0I hr0w hr0a
  have hxr1 : ¬ C.Adj x r1 := hnox r1 hr1I hr1w hr1a
  have hyr0 : ¬ C.Adj y r0 := hnoy r0 hr0I hr0w hr0b
  have hyr1 : ¬ C.Adj y r1 := hnoy r1 hr1I hr1w hr1b
  refine embed_of_fun (vec7 r0 a x w y b r1) (vec7_injective_of_card h7card) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij <;> first
    | exact absurd hij (hI _ (by assumption) _ (by assumption))
    | exact absurd hij hnoxy
    | exact absurd hij.symm hnoxy
    | exact absurd hij hxb
    | exact absurd hij.symm hxb
    | exact absurd hij hya
    | exact absurd hij.symm hya
    | exact absurd hij hxr0
    | exact absurd hij.symm hxr0
    | exact absurd hij hxr1
    | exact absurd hij.symm hxr1
    | exact absurd hij hyr0
    | exact absurd hij.symm hyr0
    | exact absurd hij hyr1
    | exact absurd hij.symm hyr1
    | exact absurd hij C.irrefl
    | decide

private lemma embed_of_indep_five_no_six {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    (hno6 : ∀ S : Finset (Fin 13), Indep C S → S.card ≤ 5)
    {I : Finset (Fin 13)} (hI : Indep C I) (hIcard : I.card = 5) : G7 ⊑ Cᶜ := by
  classical
  let R := Finset.univ \ I
  have hRcard : R.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIcard]
  have hdeg_pos : ∀ v ∈ R, 1 ≤ degIn C I v := by
    intro v hv
    by_contra h0
    have hd0 : degIn C I v = 0 := by omega
    have hno : ∀ u ∈ I, ¬ C.Adj v u := by
      intro u hu hvu
      have hmem : u ∈ nbrsIn C I v := mem_nbrsIn.mpr ⟨hu, hvu⟩
      have hpos : 0 < (nbrsIn C I v).card := Finset.card_pos.mpr ⟨u, hmem⟩
      unfold degIn at hd0
      omega
    have hle := hno6 (insert v I) (hI.insert hno)
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hIcard] at hle
    omega
  let R1 := R.filter (fun v => degIn C I v = 1)
  let R2 := R.filter (fun v => degIn C I v = 2)
  let R3 := R.filter (fun v => 3 ≤ degIn C I v)
  have hR_part : R1 ∪ R2 ∪ R3 = R := by
    ext v
    simp only [R1, R2, R3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hv
      have h1 := hdeg_pos v hv
      by_cases h1' : degIn C I v = 1
      · left; left; exact ⟨hv, h1'⟩
      · by_cases h2' : degIn C I v = 2
        · left; right; exact ⟨hv, h2'⟩
        · right; exact ⟨hv, by omega⟩
  have hd12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hd123 : Disjoint (R1 ∪ R2) R3 := by
    rw [Finset.disjoint_left]
    intro v h12 h3
    have e3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have e1 := (Finset.mem_filter.mp h1).2; omega
    · have e2 := (Finset.mem_filter.mp h2).2; omega
  have hsum_card : R1.card + R2.card + R3.card = 8 := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hR_part, hRcard]
  have hR3_ind : Indep C R3 := by
    intro u hu v hv huv
    have hdisj := disjoint_nbrsIn_of_adj hcf I huv
    have hle : (nbrsIn C I u ∪ nbrsIn C I v).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (nbrsIn_subset I u) (nbrsIn_subset I v))
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hu3 : 3 ≤ degIn C I u := (Finset.mem_filter.mp hu).2
    have hv3 : 3 ≤ degIn C I v := (Finset.mem_filter.mp hv).2
    unfold degIn at hu3 hv3
    omega
  have hR3_le : R3.card ≤ 5 := hno6 R3 hR3_ind
  have hR12_ge : 3 ≤ R1.card + R2.card := by omega
  by_cases hR1 : R1.Nonempty
  · obtain ⟨y, hyR1⟩ := hR1
    have hy_in : y ∈ R1 ∪ R2 := Finset.mem_union_left R2 hyR1
    have hcard_er : 2 ≤ ((R1 ∪ R2).erase y).card := by
      rw [Finset.card_erase_of_mem hy_in, Finset.card_union_of_disjoint hd12]
      omega
    obtain ⟨x, hx_er⟩ := Finset.card_pos.mp (by omega : 0 < ((R1 ∪ R2).erase y).card)
    have hxy : x ≠ y := (Finset.mem_erase.mp hx_er).1
    have hx12 : x ∈ R1 ∪ R2 := (Finset.mem_erase.mp hx_er).2
    have hyR : y ∈ R := (Finset.mem_filter.mp hyR1).1
    have hdy : degIn C I y = 1 := (Finset.mem_filter.mp hyR1).2
    have hxR : x ∈ R := by
      rcases Finset.mem_union.mp hx12 with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    have hdx : degIn C I x ≤ 2 := by
      rcases Finset.mem_union.mp hx12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    exact embed_5_deg1_deg2 hcf hI hIcard (Finset.mem_sdiff.mp hxR).2
      (Finset.mem_sdiff.mp hyR).2 hxy hdx (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hR1
    have hR1_card : R1.card = 0 := by simp [hR1]
    have hR2_ge : 3 ≤ R2.card := by omega
    by_cases hinter : ∃ x ∈ R2, ∃ y ∈ R2, (nbrsIn C I x ∩ nbrsIn C I y).card = 1
    · obtain ⟨x, hxR2, y, hyR2, h1⟩ := hinter
      exact embed_5_pair_inter1 hcf hI hIcard
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR2).1).2
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyR2).1).2
        (Finset.mem_filter.mp hxR2).2 (Finset.mem_filter.mp hyR2).2 h1
    · push Not at hinter
      have htwin_or_disj : ∀ x ∈ R2, ∀ y ∈ R2,
          nbrsIn C I x = nbrsIn C I y ∨ Disjoint (nbrsIn C I x) (nbrsIn C I y) := by
        intro x hx y hy
        have hne1 := hinter x hx y hy
        have hle2 : (nbrsIn C I x ∩ nbrsIn C I y).card ≤ 2 := by
          calc (nbrsIn C I x ∩ nbrsIn C I y).card
              ≤ (nbrsIn C I x).card := Finset.card_le_card Finset.inter_subset_left
            _ = 2 := (Finset.mem_filter.mp hx).2
        by_cases h0 : (nbrsIn C I x ∩ nbrsIn C I y).card = 0
        · right
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
        · left
          have h2 : (nbrsIn C I x ∩ nbrsIn C I y).card = 2 := by omega
          have heq1 : nbrsIn C I x ∩ nbrsIn C I y = nbrsIn C I x :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [h2]; exact ((Finset.mem_filter.mp hx).2).le)
          have heq2 : nbrsIn C I x ∩ nbrsIn C I y = nbrsIn C I y :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [h2]; exact ((Finset.mem_filter.mp hy).2).le)
          exact heq1.symm.trans heq2
      obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hR2_ge
      obtain ⟨u1, u2, u3, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3card
      have hu1 : u1 ∈ R2 := hT3sub (by rw [hT3eq]; simp)
      have hu2 : u2 ∈ R2 := hT3sub (by rw [hT3eq]; simp)
      have hu3 : u3 ∈ R2 := hT3sub (by rw [hT3eq]; simp)
      have hex_pair : ∃ u ∈ R2, ∃ v ∈ R2, u ≠ v ∧ nbrsIn C I u = nbrsIn C I v := by
        rcases htwin_or_disj u1 hu1 u2 hu2 with heq | hd12'
        · exact ⟨u1, hu1, u2, hu2, h12, heq⟩
        · rcases htwin_or_disj u1 hu1 u3 hu3 with heq | hd13'
          · exact ⟨u1, hu1, u3, hu3, h13, heq⟩
          · rcases htwin_or_disj u2 hu2 u3 hu3 with heq | hd23'
            · exact ⟨u2, hu2, u3, hu3, h23, heq⟩
            · exfalso
              have hdisj3 : Disjoint (nbrsIn C I u1 ∪ nbrsIn C I u2) (nbrsIn C I u3) :=
                Finset.disjoint_union_left.mpr ⟨hd13', hd23'⟩
              have hle : (nbrsIn C I u1 ∪ nbrsIn C I u2 ∪ nbrsIn C I u3).card ≤ I.card :=
                Finset.card_le_card (Finset.union_subset
                  (Finset.union_subset (nbrsIn_subset I u1) (nbrsIn_subset I u2))
                  (nbrsIn_subset I u3))
              rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hd12'] at hle
              have c1 : (nbrsIn C I u1).card = 2 := (Finset.mem_filter.mp hu1).2
              have c2 : (nbrsIn C I u2).card = 2 := (Finset.mem_filter.mp hu2).2
              have c3 : (nbrsIn C I u3).card = 2 := (Finset.mem_filter.mp hu3).2
              omega
      obtain ⟨u, huR2, v, hvR2, huv, huv_eq⟩ := hex_pair
      let A := nbrsIn C I u
      have hAI : A ⊆ I := nbrsIn_subset I u
      have hAcard : A.card = 2 := (Finset.mem_filter.mp huR2).2
      have huR : u ∈ R := (Finset.mem_filter.mp huR2).1
      have hvR : v ∈ R := (Finset.mem_filter.mp hvR2).1
      have huI : u ∉ I := (Finset.mem_sdiff.mp huR).2
      have hvI : v ∉ I := (Finset.mem_sdiff.mp hvR).2
      obtain ⟨a0, ha0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hua0 : C.Adj u a0 := (mem_nbrsIn.mp ha0A).2
      have ha0v : a0 ∈ nbrsIn C I v := by rw [← huv_eq]; exact ha0A
      have hva0 : C.Adj v a0 := (mem_nbrsIn.mp ha0v).2
      have hnouv : ¬ C.Adj u v := fun h => no_triangle hcf h hua0 hva0
      let Q := R2 \ {u, v}
      have huv_sub : ({u, v} : Finset (Fin 13)) ⊆ R2 := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact huR2
        · rw [Finset.mem_singleton.mp hz]; exact hvR2
      have hQcard : Q.card = R2.card - 2 := by
        rw [Finset.card_sdiff_of_subset huv_sub, Finset.card_pair huv]
      have hQ_neA : ∀ t ∈ Q, nbrsIn C I t ≠ A := by
        intro t htQ hteq
        have htR2 : t ∈ R2 := (Finset.mem_sdiff.mp htQ).1
        have htuv : t ∉ ({u, v} : Finset (Fin 13)) := (Finset.mem_sdiff.mp htQ).2
        have htu : t ≠ u := fun h => htuv (by simp [h])
        have htv : t ≠ v := fun h => htuv (by simp [h])
        have htI : t ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp htR2).1).2
        have hta0 : C.Adj t a0 := (mem_nbrsIn.mp (hteq.symm ▸ ha0A)).2
        have hnotu : ¬ C.Adj t u := fun h => no_triangle hcf h hta0 hua0
        have hnotv : ¬ C.Adj t v := fun h => no_triangle hcf h hta0 hva0
        have hno_IA : ∀ z ∈ ({u, v, t} : Finset (Fin 13)), ∀ w ∈ I \ A, ¬ C.Adj z w := by
          intro z hz w hw hzw
          have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
          have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hwA (mem_nbrsIn.mpr ⟨hwI, hzw⟩)
          · exact hwA (by change w ∈ nbrsIn C I u; rw [huv_eq]; exact mem_nbrsIn.mpr ⟨hwI, hzw⟩)
          · exact hwA (hteq ▸ mem_nbrsIn.mpr ⟨hwI, hzw⟩)
        have hS6_ind : Indep C ((I \ A) ∪ {u, v, t}) := by
          intro x hx y hy hxy_adj
          rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact hI x (Finset.sdiff_subset hx1) y (Finset.sdiff_subset hy1) hxy_adj
          · exact hno_IA y hy2 x hx1 hxy_adj.symm
          · exact hno_IA x hx2 y hy1 hxy_adj
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hy2
            rcases hx2 with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl
            · exact C.irrefl hxy_adj
            · exact hnouv hxy_adj
            · exact hnotu hxy_adj.symm
            · exact hnouv hxy_adj.symm
            · exact C.irrefl hxy_adj
            · exact hnotv hxy_adj.symm
            · exact hnotu hxy_adj
            · exact hnotv hxy_adj
            · exact C.irrefl hxy_adj
        have hdisj6 : Disjoint (I \ A) {u, v, t} := by
          rw [Finset.disjoint_right]
          intro z hz hzin
          have hzI : z ∈ I := Finset.sdiff_subset hzin
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> contradiction
        have hcard3 : ({u, v, t} : Finset (Fin 13)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, htu.symm]), Finset.card_pair htv.symm]
        have hle := hno6 ((I \ A) ∪ {u, v, t}) hS6_ind
        rw [Finset.card_union_of_disjoint hdisj6, Finset.card_sdiff_of_subset hAI, hIcard,
          hAcard, hcard3] at hle
        omega
      obtain ⟨q0, hq0Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      let B := nbrsIn C I q0
      have hq0R2 : q0 ∈ R2 := (Finset.mem_sdiff.mp hq0Q).1
      have hBcard : B.card = 2 := (Finset.mem_filter.mp hq0R2).2
      have hBA_disj : Disjoint B A :=
        (htwin_or_disj q0 hq0R2 u huR2).resolve_left (hQ_neA q0 hq0Q)
      have hB_sub : B ⊆ I \ A := Finset.subset_sdiff.mpr ⟨nbrsIn_subset I q0, hBA_disj⟩
      have hQ_eqB : ∀ q ∈ Q, nbrsIn C I q = B := by
        intro q hqQ
        have hqR2 : q ∈ R2 := (Finset.mem_sdiff.mp hqQ).1
        have hqA_disj : Disjoint (nbrsIn C I q) A :=
          (htwin_or_disj q hqR2 u huR2).resolve_left (hQ_neA q hqQ)
        have hq_sub : nbrsIn C I q ⊆ I \ A :=
          Finset.subset_sdiff.mpr ⟨nbrsIn_subset I q, hqA_disj⟩
        rcases htwin_or_disj q hqR2 q0 hq0R2 with heq | hdisj
        · exact heq
        · exfalso
          have hle : (nbrsIn C I q ∪ B).card ≤ (I \ A).card :=
            Finset.card_le_card (Finset.union_subset hq_sub hB_sub)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAI,
            hIcard, hAcard, hBcard] at hle
          have hqc : (nbrsIn C I q).card = 2 := (Finset.mem_filter.mp hqR2).2
          omega
      obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hQ_ind : Indep C Q := by
        intro q1 hq1 q2 hq2 h12_adj
        have h1b : C.Adj q1 b0 := (mem_nbrsIn.mp (hQ_eqB q1 hq1 ▸ hb0B)).2
        have h2b : C.Adj q2 b0 := (mem_nbrsIn.mp (hQ_eqB q2 hq2 ▸ hb0B)).2
        exact no_triangle hcf h12_adj h1b h2b
      have hQR3_disj : Disjoint Q R3 := by
        refine Finset.disjoint_of_subset_left Finset.sdiff_subset ?_
        exact Finset.disjoint_of_subset_left Finset.subset_union_right hd123
      have hQR3_card : (Q ∪ R3).card = 6 := by
        rw [Finset.card_union_of_disjoint hQR3_disj, hQcard]
        omega
      have hex_qw : ∃ q ∈ Q, ∃ w ∈ R3, C.Adj q w := by
        by_contra hno_edge
        push Not at hno_edge
        have hQR3_ind : Indep C (Q ∪ R3) := by
          intro x hx y hy hxy_adj
          rcases Finset.mem_union.mp hx with hxQ | hx3 <;>
          rcases Finset.mem_union.mp hy with hyQ | hy3
          · exact hQ_ind x hxQ y hyQ hxy_adj
          · exact hno_edge x hxQ y hy3 hxy_adj
          · exact hno_edge y hyQ x hx3 hxy_adj.symm
          · exact hR3_ind x hx3 y hy3 hxy_adj
        have hle := hno6 (Q ∪ R3) hQR3_ind
        omega
      obtain ⟨q, hqQ, w, hwR3, hqw_adj⟩ := hex_qw
      have hwB_disj : Disjoint (nbrsIn C I w) B := by
        rw [← hQ_eqB q hqQ]
        exact (disjoint_nbrsIn_of_adj hcf I hqw_adj).symm
      have hBI : B ⊆ I := nbrsIn_subset I q0
      have hw_sub : nbrsIn C I w ⊆ I \ B := Finset.subset_sdiff.mpr ⟨nbrsIn_subset I w, hwB_disj⟩
      have hw_eq : nbrsIn C I w = I \ B := by
        refine Finset.eq_of_subset_of_card_le hw_sub ?_
        rw [Finset.card_sdiff_of_subset hBI, hIcard, hBcard]
        exact (Finset.mem_filter.mp hwR3).2
      have hwa0 : C.Adj w a0 := by
        have ha0_in : a0 ∈ I \ B :=
          Finset.mem_sdiff.mpr ⟨hAI ha0A, Finset.disjoint_right.mp hBA_disj ha0A⟩
        exact (mem_nbrsIn.mp (hw_eq.symm ▸ ha0_in)).2
      let I' := (I \ A) ∪ {u, v}
      have hI'_disj : Disjoint (I \ A) {u, v} := by
        rw [Finset.disjoint_right]
        intro z hz hzin
        have hzI : z ∈ I := Finset.sdiff_subset hzin
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact huI hzI
        · rw [Finset.mem_singleton.mp hz] at hzI; exact hvI hzI
      have hI'_card : I'.card = 5 := by
        rw [Finset.card_union_of_disjoint hI'_disj, Finset.card_sdiff_of_subset hAI,
          hIcard, hAcard, Finset.card_pair huv]
      have hI'_ind : Indep C I' := by
        intro x hx y hy hxy_adj
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact hI x (Finset.sdiff_subset hx1) y (Finset.sdiff_subset hy1) hxy_adj
        · have hxI : x ∈ I := (Finset.mem_sdiff.mp hx1).1
          have hxA : x ∉ A := (Finset.mem_sdiff.mp hx1).2
          rcases Finset.mem_insert.mp hy2 with rfl | hy2
          · exact hxA (mem_nbrsIn.mpr ⟨hxI, hxy_adj.symm⟩)
          · rw [Finset.mem_singleton.mp hy2] at hxy_adj
            exact hxA (by change x ∈ nbrsIn C I u; rw [huv_eq]; exact mem_nbrsIn.mpr ⟨hxI, hxy_adj.symm⟩)
        · have hyI : y ∈ I := (Finset.mem_sdiff.mp hy1).1
          have hyA : y ∉ A := (Finset.mem_sdiff.mp hy1).2
          rcases Finset.mem_insert.mp hx2 with rfl | hx2
          · exact hyA (mem_nbrsIn.mpr ⟨hyI, hxy_adj⟩)
          · rw [Finset.mem_singleton.mp hx2] at hxy_adj
            exact hyA (by change y ∈ nbrsIn C I u; rw [huv_eq]; exact mem_nbrsIn.mpr ⟨hyI, hxy_adj⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hy2
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact C.irrefl hxy_adj
          · exact hnouv hxy_adj
          · exact hnouv hxy_adj.symm
          · exact C.irrefl hxy_adj
      have ha0I : a0 ∈ I := hAI ha0A
      have ha0_not : a0 ∉ I' := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 ha0A
        · rcases Finset.mem_insert.mp h2 with rfl | h2
          · exact huI ha0I
          · rw [Finset.mem_singleton.mp h2] at ha0I; exact hvI ha0I
      have hwR : w ∈ R := (Finset.mem_filter.mp hwR3).1
      have hwI : w ∉ I := (Finset.mem_sdiff.mp hwR).2
      have hw_not_R2 : w ∉ R2 :=
        Finset.disjoint_right.mp (Finset.disjoint_of_subset_left Finset.subset_union_right hd123) hwR3
      have hw_not : w ∉ I' := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hwI (Finset.sdiff_subset h1)
        · rcases Finset.mem_insert.mp h2 with rfl | h2
          · exact hw_not_R2 huR2
          · rw [Finset.mem_singleton.mp h2] at hw_not_R2; exact hw_not_R2 hvR2
      have ha0w_ne : a0 ≠ w := fun h => hwI (h ▸ ha0I)
      have hda0 : degIn C I' a0 ≤ 2 := by
        have hsub : nbrsIn C I' a0 ⊆ {u, v} := by
          intro z hz
          rcases mem_nbrsIn.mp hz with ⟨hzI', ha0z⟩
          rcases Finset.mem_union.mp hzI' with h1 | h2
          · exact absurd ha0z (hI a0 ha0I z (Finset.sdiff_subset h1))
          · exact h2
        calc (nbrsIn C I' a0).card ≤ ({u, v} : Finset (Fin 13)).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair huv
      have hdw : degIn C I' w ≤ 1 := by
        have hsub : nbrsIn C I' w ⊆ (I \ A) \ B := by
          intro z hz
          rcases mem_nbrsIn.mp hz with ⟨hzI', hwz⟩
          rcases Finset.mem_union.mp hzI' with h1 | h2
          · refine Finset.mem_sdiff.mpr ⟨h1, fun hzB => ?_⟩
            have hzI : z ∈ I := Finset.sdiff_subset h1
            exact Finset.disjoint_left.mp hwB_disj (mem_nbrsIn.mpr ⟨hzI, hwz⟩) hzB
          · rcases Finset.mem_insert.mp h2 with rfl | h2
            · exact absurd hwz (fun h => no_triangle hcf h hwa0 hua0)
            · rw [Finset.mem_singleton.mp h2] at hwz
              exact absurd hwz (fun h => no_triangle hcf h hwa0 hva0)
        calc (nbrsIn C I' w).card ≤ ((I \ A) \ B).card := Finset.card_le_card hsub
          _ = 1 := by
            rw [Finset.card_sdiff_of_subset hB_sub, Finset.card_sdiff_of_subset hAI,
              hIcard, hAcard, hBcard]
      exact embed_5_deg1_deg2 hcf hI'_ind hI'_card ha0_not hw_not ha0w_ne hda0 hdw

/- ### Case 4: No Independent Set of Size 5 (α(C) = 4) -/

private lemma set6_perm {x y a b c d : Fin 13} :
    ({x, y} : Finset (Fin 13)) ∪ ({a, b} ∪ {c, d}) = {a, x, y, c, d, b} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

private lemma exists_six_deg_sum_eight {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    (hno5 : ∀ S : Finset (Fin 13), Indep C S → S.card ≤ 4) :
    ∃ (S : Finset (Fin 13)) (u0 : Fin 13),
      S.card = 6 ∧ (∑ v ∈ S, degIn C S v = 8) ∧ u0 ∉ S ∧
      (∀ v ∈ S, ¬ C.Adj u0 v) ∧ (∀ T ⊆ S, Indep C T → T.card ≤ 3) := by
  have hdeg4 : ∀ v : Fin 13, degIn C Finset.univ v = 4 := by
    intro v
    have hle4 : degIn C Finset.univ v ≤ 4 := hno5 _ (indep_nbrsIn hcf Finset.univ v)
    by_contra hne
    have hle3 : degIn C Finset.univ v ≤ 3 := by omega
    have hrem : 9 ≤ ((Finset.univ.erase v) \ nbrsIn C Finset.univ v).card := by
      rw [card_nonNbrsIn (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨J, hJsub, hJind, hJcard⟩ := exists_indep_four hcf hrem
    have hvJ : v ∉ J := fun hv => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub hv)).1).1 rfl
    have h5ind : Indep C (insert v J) := hJind.insert fun w hw hvw =>
      (Finset.mem_sdiff.mp (hJsub hw)).2 (mem_nbrsIn.mpr ⟨Finset.mem_univ w, hvw⟩)
    have hle := hno5 (insert v J) h5ind
    rw [Finset.card_insert_of_notMem hvJ, hJcard] at hle
    omega
  let u0 : Fin 13 := 0
  let A := nbrsIn C Finset.univ u0
  let B := (Finset.univ.erase u0) \ A
  have hAcard : A.card = 4 := hdeg4 u0
  have hAind : Indep C A := indep_nbrsIn hcf Finset.univ u0
  have hu0A : u0 ∉ A := fun h => C.irrefl (mem_nbrsIn.mp h).2
  have hA_er : A ⊆ Finset.univ.erase u0 := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hu0A (h ▸ hx), Finset.mem_univ x⟩
  have hBcard : B.card = 8 := by
    rw [Finset.card_sdiff_of_subset hA_er, Finset.card_erase_of_mem (Finset.mem_univ u0),
      Finset.card_univ, Fintype.card_fin, hAcard]
  have hu0B : u0 ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hno_u0B : ∀ b ∈ B, ¬ C.Adj u0 b := fun b hb h =>
    (Finset.mem_sdiff.mp hb).2 (mem_nbrsIn.mpr ⟨Finset.mem_univ b, h⟩)
  have hAB_part : insert u0 (A ∪ B) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx0 : x = u0
    · left; exact hx0
    · right
      by_cases hxA : x ∈ A
      · left; exact hxA
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hxA⟩
  have hB_no4 : ∀ T ⊆ B, Indep C T → T.card ≤ 3 := by
    intro T hTB hTind
    have hu0T : u0 ∉ T := fun h => hu0B (hTB h)
    have h5 := hno5 (insert u0 T) (hTind.insert fun b hb => hno_u0B b (hTB hb))
    rw [Finset.card_insert_of_notMem hu0T] at h5
    omega
  have hB_deg_sum : ∀ b ∈ B, degIn C A b + degIn C B b = 4 := by
    intro b hb
    have hunion : nbrsIn C Finset.univ b = nbrsIn C A b ∪ nbrsIn C B b := by
      ext x
      simp only [mem_nbrsIn, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro hbx
        have hmem : x ∈ insert u0 (A ∪ B) := by rw [hAB_part]; exact Finset.mem_univ x
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · exact absurd hbx.symm (hno_u0B b hb)
        · rcases Finset.mem_union.mp hmem with hxA | hxB
          · left; exact ⟨hxA, hbx⟩
          · right; exact ⟨hxB, hbx⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint (nbrsIn C A b) (nbrsIn C B b) :=
      hAB_disj.mono (nbrsIn_subset A b) (nbrsIn_subset B b)
    have h4 := hdeg4 b
    unfold degIn at h4 ⊢
    rw [hunion, Finset.card_union_of_disjoint hdisj] at h4
    exact h4
  have hB_degA_pos : ∀ b ∈ B, 1 ≤ degIn C A b := by
    intro b hb
    by_contra h0
    have hd0 : degIn C A b = 0 := by omega
    have hno : ∀ a ∈ A, ¬ C.Adj b a := by
      intro a ha hba
      have hpos : 0 < (nbrsIn C A b).card := Finset.card_pos.mpr ⟨a, mem_nbrsIn.mpr ⟨ha, hba⟩⟩
      unfold degIn at hd0
      omega
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hle := hno5 (insert b A) (hAind.insert hno)
    rw [Finset.card_insert_of_notMem hbA, hAcard] at hle
    omega
  have hB_degB_ge2 : ∀ b ∈ B, 2 ≤ degIn C B b := by
    intro b hb
    by_contra hlt
    have hle1 : degIn C B b ≤ 1 := by omega
    have hrem : 6 ≤ ((B.erase b) \ nbrsIn C B b).card := by
      rw [card_nonNbrsIn hb, hBcard]
      omega
    obtain ⟨J, hJsub, hJind, hJcard⟩ := exists_indep_three hcf hrem
    have hbJ : b ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub h)).1).1 rfl
    have hsubB : insert b J ⊆ B :=
      Finset.insert_subset hb (hJsub.trans (Finset.sdiff_subset.trans (Finset.erase_subset b B)))
    have h4ind : Indep C (insert b J) := hJind.insert fun w hw hbw =>
      (Finset.mem_sdiff.mp (hJsub hw)).2 (mem_nbrsIn.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub hw)).1).2, hbw⟩)
    have hle := hB_no4 (insert b J) hsubB h4ind
    rw [Finset.card_insert_of_notMem hbJ, hJcard] at hle
    omega
  have hA_degB : ∀ a ∈ A, degIn C B a = 3 := by
    intro a ha
    have hunion : nbrsIn C Finset.univ a = insert u0 (nbrsIn C B a) := by
      ext x
      simp only [mem_nbrsIn, Finset.mem_insert, Finset.mem_univ, true_and]
      constructor
      · intro hax
        have hmem : x ∈ insert u0 (A ∪ B) := by rw [hAB_part]; exact Finset.mem_univ x
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · left; rfl
        · rcases Finset.mem_union.mp hmem with hxA | hxB
          · exact absurd hax (hAind a ha x hxA)
          · right; exact ⟨hxB, hax⟩
      · rintro (rfl | ⟨_, hax⟩)
        · exact (mem_nbrsIn.mp ha).2.symm
        · exact hax
    have hu0_not : u0 ∉ nbrsIn C B a := fun h => hu0B (mem_nbrsIn.mp h).1
    have h4 := hdeg4 a
    unfold degIn at h4 ⊢
    rw [hunion, Finset.card_insert_of_notMem hu0_not] at h4
    omega
  have hsum_BA : ∑ b ∈ B, degIn C A b = 12 := by
    rw [sum_degIn_comm, Finset.sum_congr rfl hA_degB, Finset.sum_const, hAcard]
    rfl
  have hsum_BB : ∑ b ∈ B, degIn C B b = 20 := by
    have htot : (∑ b ∈ B, degIn C A b) + (∑ b ∈ B, degIn C B b) = 32 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hB_deg_sum, Finset.sum_const, hBcard]
      rfl
    omega
  let B3 := B.filter (fun b => degIn C B b = 3)
  have hB3_card : B3.card = 4 := by
    have hterm : ∀ b ∈ B, degIn C B b = 2 + if degIn C B b = 3 then 1 else 0 := by
      intro b hb
      have h1 := hB_degA_pos b hb
      have h2 := hB_degB_ge2 b hb
      have hs := hB_deg_sum b hb
      split_ifs <;> omega
    have h20 := hsum_BB
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hBcard,
      ← Finset.card_filter, smul_eq_mul] at h20
    change 8 * 2 + B3.card = 20 at h20
    omega
  obtain ⟨P, hPB3, hPind, hPcard⟩ := exists_indep_two hcf (by omega : 3 ≤ B3.card)
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hPcard
  have hpB3 : p ∈ B3 := hPB3 (by rw [hPeq]; simp)
  have hqB3 : q ∈ B3 := hPB3 (by rw [hPeq]; simp)
  have hpB : p ∈ B := (Finset.mem_filter.mp hpB3).1
  have hqB : q ∈ B := (Finset.mem_filter.mp hqB3).1
  have hdp : degIn C B p = 3 := (Finset.mem_filter.mp hpB3).2
  have hdq : degIn C B q = 3 := (Finset.mem_filter.mp hqB3).2
  have hnopq : ¬ C.Adj p q := hPind p (by rw [hPeq]; simp) q (by rw [hPeq]; simp)
  have hPB : P ⊆ B := hPB3.trans (Finset.filter_subset _ _)
  let S := B \ P
  have hScard : S.card = 6 := by
    rw [Finset.card_sdiff_of_subset hPB, hBcard, hPcard]
  have hSP_disj : Disjoint S P := disjoint_sdiff_self_left
  have hSP_union : S ∪ P = B := Finset.sdiff_union_of_subset hPB
  have hdeg_split : ∀ v : Fin 13, degIn C B v = degIn C S v + degIn C P v := by
    intro v
    have hU : nbrsIn C B v = nbrsIn C S v ∪ nbrsIn C P v := by
      ext x
      simp only [mem_nbrsIn, Finset.mem_union]
      rw [← hSP_union, Finset.mem_union]
      tauto
    have hD : Disjoint (nbrsIn C S v) (nbrsIn C P v) :=
      hSP_disj.mono (nbrsIn_subset S v) (nbrsIn_subset P v)
    unfold degIn
    rw [hU, Finset.card_union_of_disjoint hD]
  have hdegPp : degIn C P p = 0 := by
    rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases mem_nbrsIn.mp hw with ⟨hwP, hpw⟩
    exact hPind p (by rw [hPeq]; simp) w hwP hpw
  have hdegPq : degIn C P q = 0 := by
    rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases mem_nbrsIn.mp hw with ⟨hwP, hqw⟩
    exact hPind q (by rw [hPeq]; simp) w hwP hqw
  have hdegSp : degIn C S p = 3 := by have := hdeg_split p; omega
  have hdegSq : degIn C S q = 3 := by have := hdeg_split q; omega
  have hsum_SS : ∑ v ∈ S, degIn C S v = 8 := by
    have h1 : ∑ v ∈ B, degIn C B v = (∑ v ∈ S, degIn C B v) + ∑ v ∈ P, degIn C B v := by
      rw [← hSP_union, Finset.sum_union hSP_disj]
    have h2 : ∑ v ∈ P, degIn C B v = 6 := by
      rw [hPeq, Finset.sum_pair hpq, hdp, hdq]
    have h3 : ∑ v ∈ S, degIn C B v = (∑ v ∈ S, degIn C S v) + ∑ v ∈ S, degIn C P v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hdeg_split v
    have h4 : ∑ v ∈ S, degIn C P v = 6 := by
      rw [sum_degIn_comm, hPeq, Finset.sum_pair hpq, hdegSp, hdegSq]
    omega
  exact ⟨S, u0, hScard, hsum_SS, fun h => hu0B (Finset.sdiff_subset h),
    fun v hv => hno_u0B v (Finset.sdiff_subset hv),
    fun T hTS => hB_no4 T (hTS.trans Finset.sdiff_subset)⟩

private lemma embed_of_six_deg_sum_eight {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    {S : Finset (Fin 13)} {u0 : Fin 13}
    (hScard : S.card = 6) (hsum_SS : ∑ v ∈ S, degIn C S v = 8)
    (hu0S : u0 ∉ S) (hno_u0 : ∀ v ∈ S, ¬ C.Adj u0 v)
    (hS_no4 : ∀ T ⊆ S, Indep C T → T.card ≤ 3) : G7 ⊑ Cᶜ := by
  have hS_deg_pos : ∀ v ∈ S, 1 ≤ degIn C S v := by
    intro v hv
    by_contra h0
    have hdv0 : degIn C S v = 0 := by omega
    let S' := S.erase v
    have hS'card : S'.card = 5 := by rw [Finset.card_erase_of_mem hv, hScard]
    have hno_v : ∀ w ∈ S, ¬ C.Adj v w := by
      intro w hw hvw
      have hpos : 0 < (nbrsIn C S v).card := Finset.card_pos.mpr ⟨w, mem_nbrsIn.mpr ⟨hw, hvw⟩⟩
      unfold degIn at hdv0
      omega
    have hdeg_S' : ∀ w ∈ S', degIn C S' w = degIn C S w := by
      intro w hw
      have hU : S = insert v S' := (Finset.insert_erase hv).symm
      have hvS' : v ∉ S' := Finset.notMem_erase v S
      have hvw : ¬ C.Adj w v := fun h => hno_v w (Finset.erase_subset v S hw) h.symm
      rw [hU, degIn_insert_of_notMem C hvS', if_neg hvw, add_zero]
    have hsum_S' : ∑ w ∈ S', degIn C S' w = 8 := by
      rw [Finset.sum_congr rfl hdeg_S']
      have htot := hsum_SS
      rw [← Finset.add_sum_erase S (degIn C S) hv, hdv0, zero_add] at htot
      exact htot
    have hex_y : ∃ y ∈ S', degIn C S' y ≤ 1 := by
      by_contra hall
      push Not at hall
      have hge : 10 ≤ ∑ w ∈ S', degIn C S' w := by
        calc 10 = ∑ _w ∈ S', 2 := by rw [Finset.sum_const, hS'card]; rfl
          _ ≤ ∑ w ∈ S', degIn C S' w := Finset.sum_le_sum fun w hw => hall w hw
      omega
    obtain ⟨y, hyS', hdy⟩ := hex_y
    have hrem : 3 ≤ ((S'.erase y) \ nbrsIn C S' y).card := by
      rw [card_nonNbrsIn hyS', hS'card]
      omega
    obtain ⟨J, hJsub, hJind, hJcard⟩ := exists_indep_two hcf hrem
    have hyJ : y ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJsub h)).1).1 rfl
    have hJS' : J ⊆ S' := hJsub.trans (Finset.sdiff_subset.trans (Finset.erase_subset y S'))
    have hyJ_sub : insert y J ⊆ S' := Finset.insert_subset hyS' hJS'
    have hv_not : v ∉ insert y J := fun h => Finset.notMem_erase v S (hyJ_sub h)
    have h3ind : Indep C (insert y J) := hJind.insert fun w hw hyw =>
      (Finset.mem_sdiff.mp (hJsub hw)).2 (mem_nbrsIn.mpr ⟨hJS' hw, hyw⟩)
    have h4ind : Indep C (insert v (insert y J)) :=
      h3ind.insert fun w hw => hno_v w (Finset.erase_subset v S (hyJ_sub hw))
    have h4sub : insert v (insert y J) ⊆ S :=
      Finset.insert_subset hv (hyJ_sub.trans (Finset.erase_subset v S))
    have hle := hS_no4 _ h4sub h4ind
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hyJ, hJcard] at hle
    omega
  have hsum_excess : ∑ v ∈ S, (degIn C S v - 1) = 2 := by
    have hadd : (∑ v ∈ S, (degIn C S v - 1)) + ∑ _v ∈ S, 1 = ∑ v ∈ S, degIn C S v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hS_deg_pos v hv
      omega
    rw [Finset.sum_const, hScard, hsum_SS, smul_eq_mul] at hadd
    omega
  have hS_deg_le2 : ∀ v ∈ S, degIn C S v ≤ 2 := by
    intro v hv
    by_contra hgt
    have hge3 : 3 ≤ degIn C S v := by omega
    have hsplit := hsum_excess
    rw [← Finset.add_sum_erase S (fun w => degIn C S w - 1) hv] at hsplit
    have hdv3 : degIn C S v = 3 := by omega
    have hrest0 : ∑ w ∈ S.erase v, (degIn C S w - 1) = 0 := by omega
    have hrest1 : ∀ w ∈ S.erase v, degIn C S w = 1 := by
      intro w hw
      have h0 : degIn C S w - 1 = 0 := (Finset.sum_eq_zero_iff.mp hrest0) w hw
      have hpos := hS_deg_pos w (Finset.erase_subset v S hw)
      omega
    let Nv := nbrsIn C S v
    have hNv_card : Nv.card = 3 := hdv3
    have hNv_ind : Indep C Nv := indep_nbrsIn hcf S v
    have hvNv : v ∉ Nv := fun h => C.irrefl (mem_nbrsIn.mp h).2
    have hsubS : insert v Nv ⊆ S := Finset.insert_subset hv (nbrsIn_subset S v)
    have hrem : (S \ insert v Nv).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsubS, hScard, Finset.card_insert_of_notMem hvNv, hNv_card]
    obtain ⟨w, hwrem⟩ := Finset.card_pos.mp (by omega : 0 < (S \ insert v Nv).card)
    have hwS : w ∈ S := (Finset.mem_sdiff.mp hwrem).1
    have hwnot : w ∉ insert v Nv := (Finset.mem_sdiff.mp hwrem).2
    have hwv : w ≠ v := fun h => hwnot (by rw [h]; exact Finset.mem_insert_self v Nv)
    have hwNv : w ∉ Nv := fun h => hwnot (Finset.mem_insert_of_mem h)
    have hno_wNv : ∀ z ∈ Nv, ¬ C.Adj w z := by
      intro z hz hwz
      have hzS : z ∈ S := (mem_nbrsIn.mp hz).1
      have hvz : C.Adj v z := (mem_nbrsIn.mp hz).2
      have hzv : z ≠ v := hvz.ne.symm
      have hdz1 : degIn C S z = 1 := hrest1 z (Finset.mem_erase.mpr ⟨hzv, hzS⟩)
      have hv_in : v ∈ nbrsIn C S z := mem_nbrsIn.mpr ⟨hv, hvz.symm⟩
      have hw_in : w ∈ nbrsIn C S z := mem_nbrsIn.mpr ⟨hwS, hwz.symm⟩
      have h2le : 2 ≤ (nbrsIn C S z).card := by
        calc 2 = ({v, w} : Finset (Fin 13)).card := (Finset.card_pair hwv.symm).symm
          _ ≤ (nbrsIn C S z).card := Finset.card_le_card (by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hv_in
            · rw [Finset.mem_singleton.mp ht]; exact hw_in)
      unfold degIn at hdz1
      omega
    have h4ind : Indep C (insert w Nv) := hNv_ind.insert hno_wNv
    have h4sub : insert w Nv ⊆ S := Finset.insert_subset hwS (nbrsIn_subset S v)
    have hle := hS_no4 _ h4sub h4ind
    rw [Finset.card_insert_of_notMem hwNv, hNv_card] at hle
    omega
  let H := S.filter (fun v => degIn C S v = 2)
  have hHcard : H.card = 2 := by
    have hterm : ∀ v ∈ S, degIn C S v - 1 = if degIn C S v = 2 then 1 else 0 := by
      intro v hv
      have h1 := hS_deg_pos v hv
      have h2 := hS_deg_le2 v hv
      split_ifs <;> omega
    have h2 := hsum_excess
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter] at h2
    exact h2
  obtain ⟨x, y, hxy, hHeq⟩ := Finset.card_eq_two.mp hHcard
  have hxH : x ∈ H := by rw [hHeq]; simp
  have hyH : y ∈ H := by rw [hHeq]; simp
  have hxS : x ∈ S := (Finset.mem_filter.mp hxH).1
  have hyS : y ∈ S := (Finset.mem_filter.mp hyH).1
  have hdx : degIn C S x = 2 := (Finset.mem_filter.mp hxH).2
  have hdy : degIn C S y = 2 := (Finset.mem_filter.mp hyH).2
  let L := S \ H
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hLcard : L.card = 4 := by rw [Finset.card_sdiff_of_subset hHS, hScard, hHcard]
  have hL_deg1 : ∀ z ∈ L, degIn C S z = 1 := by
    intro z hz
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have hzH : z ∉ H := (Finset.mem_sdiff.mp hz).2
    have hne2 : degIn C S z ≠ 2 := fun h => hzH (Finset.mem_filter.mpr ⟨hzS, h⟩)
    have h1 := hS_deg_pos z hzS
    have h2 := hS_deg_le2 z hzS
    omega
  have hadjxy : C.Adj x y := by
    by_contra hnoxy
    have hNxL : nbrsIn C S x ⊆ L := by
      intro z hz
      rcases mem_nbrsIn.mp hz with ⟨hzS, hxz⟩
      refine Finset.mem_sdiff.mpr ⟨hzS, fun hzH => ?_⟩
      rw [hHeq, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with rfl | rfl
      · exact C.irrefl hxz
      · exact hnoxy hxz
    have hNyL : nbrsIn C S y ⊆ L := by
      intro z hz
      rcases mem_nbrsIn.mp hz with ⟨hzS, hyz⟩
      refine Finset.mem_sdiff.mpr ⟨hzS, fun hzH => ?_⟩
      rw [hHeq, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with rfl | rfl
      · exact hnoxy hyz.symm
      · exact C.irrefl hyz
    have hdisj : Disjoint (nbrsIn C S x) (nbrsIn C S y) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      have hzL : z ∈ L := hNxL hzx
      have hdz1 : degIn C S z = 1 := hL_deg1 z hzL
      have hx_in : x ∈ nbrsIn C S z := mem_nbrsIn.mpr ⟨hxS, (mem_nbrsIn.mp hzx).2.symm⟩
      have hy_in : y ∈ nbrsIn C S z := mem_nbrsIn.mpr ⟨hyS, (mem_nbrsIn.mp hzy).2.symm⟩
      have h2le : 2 ≤ (nbrsIn C S z).card := by
        calc 2 = ({x, y} : Finset (Fin 13)).card := (Finset.card_pair hxy).symm
          _ ≤ (nbrsIn C S z).card := Finset.card_le_card (by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hx_in
            · rw [Finset.mem_singleton.mp ht]; exact hy_in)
      unfold degIn at hdz1
      omega
    have hLeq : nbrsIn C S x ∪ nbrsIn C S y = L := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset hNxL hNyL) ?_
      rw [Finset.card_union_of_disjoint hdisj, hLcard]
      unfold degIn at hdx hdy
      omega
    have hLind : Indep C L := by
      intro z1 hz1 z2 hz2 h12
      have hz1S : z1 ∈ S := (Finset.mem_sdiff.mp hz1).1
      have hz2S : z2 ∈ S := (Finset.mem_sdiff.mp hz2).1
      have hdz1 : degIn C S z1 = 1 := hL_deg1 z1 hz1
      have hz2_in : z2 ∈ nbrsIn C S z1 := mem_nbrsIn.mpr ⟨hz2S, h12⟩
      have hz1_in : z1 ∈ nbrsIn C S x ∪ nbrsIn C S y := hLeq.symm ▸ hz1
      rcases Finset.mem_union.mp hz1_in with hzx | hzy
      · have hx_in : x ∈ nbrsIn C S z1 := mem_nbrsIn.mpr ⟨hxS, (mem_nbrsIn.mp hzx).2.symm⟩
        have hxz2 : x ≠ z2 := fun h => (Finset.mem_sdiff.mp hz2).2 (h ▸ hxH)
        have h2le : 2 ≤ (nbrsIn C S z1).card := by
          calc 2 = ({x, z2} : Finset (Fin 13)).card := (Finset.card_pair hxz2).symm
            _ ≤ (nbrsIn C S z1).card := Finset.card_le_card (by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht
              · exact hx_in
              · rw [Finset.mem_singleton.mp ht]; exact hz2_in)
        unfold degIn at hdz1
        omega
      · have hy_in : y ∈ nbrsIn C S z1 := mem_nbrsIn.mpr ⟨hyS, (mem_nbrsIn.mp hzy).2.symm⟩
        have hyz2 : y ≠ z2 := fun h => (Finset.mem_sdiff.mp hz2).2 (h ▸ hyH)
        have h2le : 2 ≤ (nbrsIn C S z1).card := by
          calc 2 = ({y, z2} : Finset (Fin 13)).card := (Finset.card_pair hyz2).symm
            _ ≤ (nbrsIn C S z1).card := Finset.card_le_card (by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht
              · exact hy_in
              · rw [Finset.mem_singleton.mp ht]; exact hz2_in)
        unfold degIn at hdz1
        omega
    have hle := hS_no4 L Finset.sdiff_subset hLind
    omega
  have hy_in_Nx : y ∈ nbrsIn C S x := mem_nbrsIn.mpr ⟨hyS, hadjxy⟩
  have hx_in_Ny : x ∈ nbrsIn C S y := mem_nbrsIn.mpr ⟨hxS, hadjxy.symm⟩
  have hx_er : ((nbrsIn C S x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy_in_Nx]; unfold degIn at hdx; omega
  have hy_er : ((nbrsIn C S y).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx_in_Ny]; unfold degIn at hdy; omega
  obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hx_er
  obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hy_er
  have ha_er : a ∈ (nbrsIn C S x).erase y := by rw [haeq]; simp
  have hb_er : b ∈ (nbrsIn C S y).erase x := by rw [hbeq]; simp
  have hay : a ≠ y := (Finset.mem_erase.mp ha_er).1
  have hbx : b ≠ x := (Finset.mem_erase.mp hb_er).1
  have haNx : a ∈ nbrsIn C S x := (Finset.mem_erase.mp ha_er).2
  have hbNy : b ∈ nbrsIn C S y := (Finset.mem_erase.mp hb_er).2
  have haS : a ∈ S := (mem_nbrsIn.mp haNx).1
  have hxa : C.Adj x a := (mem_nbrsIn.mp haNx).2
  have hbS : b ∈ S := (mem_nbrsIn.mp hbNy).1
  have hyb : C.Adj y b := (mem_nbrsIn.mp hbNy).2
  have hax : a ≠ x := hxa.ne.symm
  have hby : b ≠ y := hyb.ne.symm
  have hab : a ≠ b := fun h => no_triangle hcf hadjxy hxa (h ▸ hyb)
  have haL : a ∈ L := Finset.mem_sdiff.mpr ⟨haS, by rw [hHeq]; simp [hax, hay]⟩
  have hbL : b ∈ L := Finset.mem_sdiff.mpr ⟨hbS, by rw [hHeq]; simp [hbx, hby]⟩
  have hNx_eq : nbrsIn C S x = {y, a} := by rw [← Finset.insert_erase hy_in_Nx, haeq]
  have hNy_eq : nbrsIn C S y = {x, b} := by rw [← Finset.insert_erase hx_in_Ny, hbeq]
  have hab_sub : ({a, b} : Finset (Fin 13)) ⊆ L := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact haL
    · rw [Finset.mem_singleton.mp hz]; exact hbL
  let L' := L \ {a, b}
  have hL'card : L'.card = 2 := by
    rw [Finset.card_sdiff_of_subset hab_sub, hLcard, Finset.card_pair hab]
  obtain ⟨c, d, _, hL'eq⟩ := Finset.card_eq_two.mp hL'card
  have hcL' : c ∈ L' := by rw [hL'eq]; simp
  have hdL' : d ∈ L' := by rw [hL'eq]; simp
  have hcL : c ∈ L := (Finset.mem_sdiff.mp hcL').1
  have hdL : d ∈ L := (Finset.mem_sdiff.mp hdL').1
  have hcS : c ∈ S := (Finset.mem_sdiff.mp hcL).1
  have hdS : d ∈ S := (Finset.mem_sdiff.mp hdL).1
  have hset : ({u0, a, x, y, c, d, b} : Finset (Fin 13)) = insert u0 S := by
    have hU1 : ({a, b} : Finset (Fin 13)) ∪ L' = L := Finset.union_sdiff_of_subset hab_sub
    have hU2 : H ∪ L = S := Finset.union_sdiff_of_subset hHS
    rw [← hU2, ← hU1, hHeq, hL'eq, set6_perm]
  have h7card : ({u0, a, x, y, c, d, b} : Finset (Fin 13)).card = 7 := by
    rw [hset, Finset.card_insert_of_notMem hu0S, hScard]
  have ha_only : ∀ v ∈ S, v ≠ x → ¬ C.Adj a v := by
    intro v hv hvx hav
    have hda1 : degIn C S a = 1 := hL_deg1 a haL
    have hx_in : x ∈ nbrsIn C S a := mem_nbrsIn.mpr ⟨hxS, hxa.symm⟩
    have hv_in : v ∈ nbrsIn C S a := mem_nbrsIn.mpr ⟨hv, hav⟩
    have h2le : 2 ≤ (nbrsIn C S a).card := by
      calc 2 = ({x, v} : Finset (Fin 13)).card := (Finset.card_pair hvx.symm).symm
        _ ≤ (nbrsIn C S a).card := Finset.card_le_card (by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hx_in
          · rw [Finset.mem_singleton.mp ht]; exact hv_in)
    unfold degIn at hda1
    omega
  have hb_only : ∀ v ∈ S, v ≠ y → ¬ C.Adj b v := by
    intro v hv hvy hbv
    have hdb1 : degIn C S b = 1 := hL_deg1 b hbL
    have hy_in : y ∈ nbrsIn C S b := mem_nbrsIn.mpr ⟨hyS, hyb.symm⟩
    have hv_in : v ∈ nbrsIn C S b := mem_nbrsIn.mpr ⟨hv, hbv⟩
    have h2le : 2 ≤ (nbrsIn C S b).card := by
      calc 2 = ({y, v} : Finset (Fin 13)).card := (Finset.card_pair hvy.symm).symm
        _ ≤ (nbrsIn C S b).card := Finset.card_le_card (by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hy_in
          · rw [Finset.mem_singleton.mp ht]; exact hv_in)
    unfold degIn at hdb1
    omega
  have hcx : c ≠ x := fun h => (Finset.mem_sdiff.mp hcL).2 (h ▸ hxH)
  have hdx_ne : d ≠ x := fun h => (Finset.mem_sdiff.mp hdL).2 (h ▸ hxH)
  have hcy : c ≠ y := fun h => (Finset.mem_sdiff.mp hcL).2 (h ▸ hyH)
  have hdy_ne : d ≠ y := fun h => (Finset.mem_sdiff.mp hdL).2 (h ▸ hyH)
  have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hcL').2 (by simp [h])
  have hda_ne : d ≠ a := fun h => (Finset.mem_sdiff.mp hdL').2 (by simp [h])
  have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hcL').2 (by simp [h])
  have hdb_ne : d ≠ b := fun h => (Finset.mem_sdiff.mp hdL').2 (by simp [h])
  have hnox_c : ¬ C.Adj x c := fun h => by
    have hc_in : c ∈ nbrsIn C S x := mem_nbrsIn.mpr ⟨hcS, h⟩
    rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hc_in
    rcases hc_in with h1 | h2
    · exact hcy h1
    · exact hca h2
  have hnox_d : ¬ C.Adj x d := fun h => by
    have hd_in : d ∈ nbrsIn C S x := mem_nbrsIn.mpr ⟨hdS, h⟩
    rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact hdy_ne h1
    · exact hda_ne h2
  have hnoy_c : ¬ C.Adj y c := fun h => by
    have hc_in : c ∈ nbrsIn C S y := mem_nbrsIn.mpr ⟨hcS, h⟩
    rw [hNy_eq, Finset.mem_insert, Finset.mem_singleton] at hc_in
    rcases hc_in with h1 | h2
    · exact hcx h1
    · exact hcb h2
  have hnoy_d : ¬ C.Adj y d := fun h => by
    have hd_in : d ∈ nbrsIn C S y := mem_nbrsIn.mpr ⟨hdS, h⟩
    rw [hNy_eq, Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact hdx_ne h1
    · exact hdb_ne h2
  have hno_ay : ¬ C.Adj a y := ha_only y hyS hxy.symm
  have hno_ac : ¬ C.Adj a c := ha_only c hcS hcx
  have hno_ad : ¬ C.Adj a d := ha_only d hdS hdx_ne
  have hno_ab : ¬ C.Adj a b := ha_only b hbS hbx
  have hno_bx : ¬ C.Adj b x := hb_only x hxS hxy
  have hno_bc : ¬ C.Adj b c := hb_only c hcS hcy
  have hno_bd : ¬ C.Adj b d := hb_only d hdS hdy_ne
  refine embed_of_fun (vec7 u0 a x y c d b) (vec7_injective_of_card h7card) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [vec7] at hij <;> first
    | exact absurd hij (hno_u0 _ (by assumption))
    | exact absurd hij.symm (hno_u0 _ (by assumption))
    | exact absurd hij hno_ay
    | exact absurd hij.symm hno_ay
    | exact absurd hij hno_ac
    | exact absurd hij.symm hno_ac
    | exact absurd hij hno_ad
    | exact absurd hij.symm hno_ad
    | exact absurd hij hno_ab
    | exact absurd hij.symm hno_ab
    | exact absurd hij hno_bx
    | exact absurd hij.symm hno_bx
    | exact absurd hij hno_bc
    | exact absurd hij.symm hno_bc
    | exact absurd hij hno_bd
    | exact absurd hij.symm hno_bd
    | exact absurd hij hnox_c
    | exact absurd hij.symm hnox_c
    | exact absurd hij hnox_d
    | exact absurd hij.symm hnox_d
    | exact absurd hij hnoy_c
    | exact absurd hij.symm hnoy_c
    | exact absurd hij hnoy_d
    | exact absurd hij.symm hnoy_d
    | exact absurd hij C.irrefl
    | decide

private lemma embed_of_no_indep_five {C : SimpleGraph (Fin 13)} (hcf : C.CliqueFree 3)
    (hno5 : ∀ S : Finset (Fin 13), Indep C S → S.card ≤ 4) : G7 ⊑ Cᶜ := by
  obtain ⟨S, u0, hScard, hsum_SS, hu0S, hno_u0, hS_no4⟩ := exists_six_deg_sum_eight hcf hno5
  exact embed_of_six_deg_sum_eight hcf hScard hsum_SS hu0S hno_u0 hS_no4

/- ### Top-Level Case Dispatch -/

theorem main_proof :
    ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 → G7 ⊑ Cᶜ := by
  intro C hcf
  by_cases h7 : ∃ I : Finset (Fin 13), Indep C I ∧ 7 ≤ I.card
  · obtain ⟨I, hI, hc⟩ := h7
    exact embed_of_indep_seven hI hc
  · by_cases h6 : ∃ I : Finset (Fin 13), Indep C I ∧ I.card = 6
    · obtain ⟨I, hI, hc⟩ := h6
      exact embed_of_indep_six hcf hI hc
    · have hno6 : ∀ S : Finset (Fin 13), Indep C S → S.card ≤ 5 := by
        intro S hS
        by_contra hgt
        by_cases hge7 : 7 ≤ S.card
        · exact h7 ⟨S, hS, hge7⟩
        · exact h6 ⟨S, hS, by omega⟩
      by_cases h5 : ∃ I : Finset (Fin 13), Indep C I ∧ I.card = 5
      · obtain ⟨I, hI, hc⟩ := h5
        exact embed_of_indep_five_no_six hcf hno6 hI hc
      · have hno5 : ∀ S : Finset (Fin 13), Indep C S → S.card ≤ 4 := by
          intro S hS
          have hle5 := hno6 S hS
          by_contra hgt
          exact h5 ⟨S, hS, by omega⟩
        exact embed_of_no_indep_five hcf hno5

end Erdos1182R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H1 :=
  fun C hC => Erdos1182R2H2R1H1R1H1.main_proof C hC
