import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
Proof of H1 for Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.
Non-5-colorability of the 6 large lines forces pairwise intersection;
double counting on Fin 13 then forces a 6-triangle pencil P6,
which is explicitly 13-colored via a symmetric 12x12 table.
-/

namespace OMA.Erdos19PencilH1

private def edgeColorNat : ℕ → ℕ → ℕ
  | 0, b => match b with
    | 2 => 5 | 3 => 4 | 4 => 0 | 5 => 11 | 6 => 6 | 7 => 3 | 8 => 1 | 9 => 9 | 10 => 8 | 11 => 2 | _ => 0
  | 1, b => match b with
    | 2 => 0 | 3 => 11 | 4 => 1 | 5 => 10 | 6 => 2 | 7 => 8 | 8 => 3 | 9 => 6 | 10 => 4 | 11 => 5 | _ => 0
  | 2, b => match b with
    | 0 => 5 | 1 => 0 | 4 => 6 | 5 => 4 | 6 => 1 | 7 => 11 | 8 => 7 | 9 => 3 | 10 => 2 | 11 => 9 | _ => 0
  | 3, b => match b with
    | 0 => 4 | 1 => 11 | 4 => 5 | 5 => 3 | 6 => 0 | 7 => 9 | 8 => 6 | 9 => 2 | 10 => 1 | 11 => 7 | _ => 0
  | 4, b => match b with
    | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 5 | 6 => 7 | 7 => 4 | 8 => 2 | 9 => 8 | 10 => 10 | 11 => 3 | _ => 0
  | 5, b => match b with
    | 0 => 11 | 1 => 10 | 2 => 4 | 3 => 3 | 6 => 5 | 7 => 2 | 8 => 0 | 9 => 7 | 10 => 6 | 11 => 1 | _ => 0
  | 6, b => match b with
    | 0 => 6 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 7 | 5 => 5 | 8 => 8 | 9 => 4 | 10 => 3 | 11 => 11 | _ => 0
  | 7, b => match b with
    | 0 => 3 | 1 => 8 | 2 => 11 | 3 => 9 | 4 => 4 | 5 => 2 | 8 => 5 | 9 => 1 | 10 => 0 | 11 => 6 | _ => 0
  | 8, b => match b with
    | 0 => 1 | 1 => 3 | 2 => 7 | 3 => 6 | 4 => 2 | 5 => 0 | 6 => 8 | 7 => 5 | 10 => 9 | 11 => 4 | _ => 0
  | 9, b => match b with
    | 0 => 9 | 1 => 6 | 2 => 3 | 3 => 2 | 4 => 8 | 5 => 7 | 6 => 4 | 7 => 1 | 10 => 5 | 11 => 0 | _ => 0
  | 10, b => match b with
    | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 10 | 5 => 6 | 6 => 3 | 7 => 0 | 8 => 9 | 9 => 5 | _ => 0
  | 11, b => match b with
    | 0 => 2 | 1 => 5 | 2 => 9 | 3 => 7 | 4 => 3 | 5 => 1 | 6 => 11 | 7 => 6 | 8 => 4 | 9 => 0 | _ => 0
  | _, _ => 0

private lemma edgeColorNat_lt : ∀ a b : Fin 12, edgeColorNat a.1 b.1 < 13 := by
  decide

private lemma edgeColorNat_symm : ∀ a b : Fin 12, edgeColorNat a.1 b.1 = edgeColorNat b.1 a.1 := by
  decide

private lemma edgeColorNat_proper :
    ∀ a b c : Fin 12, a.1 / 2 ≠ b.1 / 2 → a.1 / 2 ≠ c.1 / 2 → b ≠ c →
      edgeColorNat a.1 b.1 ≠ edgeColorNat a.1 c.1 := by
  decide

private lemma edgeColorNat_ne_tri :
    ∀ a b : Fin 12, a.1 / 2 ≠ b.1 / 2 → edgeColorNat a.1 b.1 ≠ 7 + a.1 / 2 := by
  decide

private def edgeColor (a b : Fin 12) : Fin 13 :=
  ⟨edgeColorNat a.1 b.1, edgeColorNat_lt a b⟩

private lemma edgeColor_symm (a b : Fin 12) : edgeColor a b = edgeColor b a :=
  Fin.ext (edgeColorNat_symm a b)

private lemma edgeColor_proper {a b c : Fin 12}
    (hab : a.1 / 2 ≠ b.1 / 2) (hac : a.1 / 2 ≠ c.1 / 2) (hbc : b ≠ c) :
    edgeColor a b ≠ edgeColor a c := by
  intro h
  exact edgeColorNat_proper a b c hab hac hbc (congrArg Fin.val h)

private lemma edgeColor_ne_tri {a b : Fin 12} (hab : a.1 / 2 ≠ b.1 / 2) (h7 : 7 + a.1 / 2 < 13) :
    edgeColor a b ≠ ⟨7 + a.1 / 2, h7⟩ := by
  intro h
  exact edgeColorNat_ne_tri a b hab (congrArg Fin.val h)

private lemma choose2_ge_linear (k : ℕ) (h1 : 3 ≤ k) (h2 : k ≤ 5) :
    3 * k ≤ k.choose 2 + 6 := by
  interval_cases k <;> decide

private lemma choose2_le_linear (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 3) :
    2 * m.choose 2 ≤ 3 * (m - 1) := by
  interval_cases m <;> decide

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma card_two_min_ne_max (S : Finset (Fin 13)) (hS : S.card = 2) :
    S.min' (Finset.card_pos.mp (by omega)) ≠ S.max' (Finset.card_pos.mp (by omega)) := by
  set hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  intro heq
  have hsub : S ⊆ {S.min' hpos} := by
    intro x hx
    rw [Finset.mem_singleton]
    have h1 : S.min' hpos ≤ x := Finset.min'_le S x hx
    have h2 : x ≤ S.min' hpos := heq ▸ Finset.le_max' S x hx
    exact le_antisymm h2 h1
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

private lemma card_two_eq_pair (S : Finset (Fin 13)) (hS : S.card = 2) :
    S = {S.min' (Finset.card_pos.mp (by omega)), S.max' (Finset.card_pos.mp (by omega))} := by
  set hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne : S.min' hpos ≠ S.max' hpos := card_two_min_ne_max S hS
  have hsub : ({S.min' hpos, S.max' hpos} : Finset (Fin 13)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem S hpos
    · exact Finset.max'_mem S hpos
  have hcard : ({S.min' hpos, S.max' hpos} : Finset (Fin 13)).card = 2 := Finset.card_pair hne
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma card_two_mem_or (S : Finset (Fin 13)) (hS : S.card = 2) {x : Fin 13} (hx : x ∈ S) :
    x = S.min' (Finset.card_pos.mp (by omega)) ∨ x = S.max' (Finset.card_pos.mp (by omega)) := by
  have heq := card_two_eq_pair S hS
  rw [heq] at hx
  simpa using hx

private lemma min'_congr {s t : Finset (Fin 13)} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h
  rfl

end OMA.Erdos19PencilH1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  open OMA.Erdos19PencilH1 in by
  intro L hmin hlin hcov hcardL hBcard hmax hno5 hsupp
  set B : Finset (Finset (Fin 13)) := L.filter fun b => 3 ≤ b.card
  set d : Fin 13 → ℕ := fun v => (B.filter fun b => v ∈ b).card
  -- Lemma 1: every two distinct large lines intersect in exactly one point
  have hBinter : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card = 1 := by
    intro a ha b hb hab
    have haL : a ∈ L := (Finset.mem_filter.mp ha).1
    have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
    have hle : (a ∩ b).card ≤ 1 := hlin a haL b hbL hab
    by_contra hne1
    have hzero : (a ∩ b).card = 0 := by omega
    have hdisj : ¬ (a ∩ b).Nonempty := by
      rw [← Finset.card_pos]
      omega
    set R : Finset (Finset (Fin 13)) := (B.erase a).erase b
    have hb_ea : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hRcard : R.card = 4 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hb_ea, Finset.card_erase_of_mem ha, hBcard]
    let eR : { x : Finset (Fin 13) // x ∈ R } ≃ Fin 4 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])
    let c3 : { x : Finset (Fin 13) // x ∈ B } → Fin 5 := fun x =>
      if h1 : x.1 = a then 0
      else if h2 : x.1 = b then 0
      else (eR ⟨x.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, x.2⟩⟩⟩).succ
    apply hno5
    refine ⟨c3, ?_⟩
    intro A B' hAB hne hc
    have hval : A.1 ≠ B'.1 := fun h => hAB (Subtype.ext h)
    dsimp [c3] at hc
    by_cases hAa : A.1 = a
    · simp only [hAa, ↓reduceDIte] at hc
      by_cases hBa : B'.1 = a
      · exact hval (hAa.trans hBa.symm)
      · by_cases hBb : B'.1 = b
        · rw [hAa, hBb] at hne
          exact hdisj hne
        · simp only [hBa, hBb, ↓reduceDIte] at hc
          exact (Fin.succ_ne_zero _ hc.symm).elim
    · by_cases hAb : A.1 = b
      · simp only [hAb, hab.symm, ↓reduceDIte] at hc
        by_cases hBa : B'.1 = a
        · rw [hAb, hBa, Finset.inter_comm] at hne
          exact hdisj hne
        · by_cases hBb : B'.1 = b
          · exact hval (hAb.trans hBb.symm)
          · simp only [hBa, hBb, ↓reduceDIte] at hc
            exact (Fin.succ_ne_zero _ hc.symm).elim
      · simp only [hAa, hAb, ↓reduceDIte] at hc
        by_cases hBa : B'.1 = a
        · simp only [hBa, ↓reduceDIte] at hc
          exact (Fin.succ_ne_zero _ hc).elim
        · by_cases hBb : B'.1 = b
          · simp only [hBb, hab.symm, ↓reduceDIte] at hc
            exact (Fin.succ_ne_zero _ hc).elim
          · simp only [hBa, hBb, ↓reduceDIte] at hc
            have hsub := eR.injective (Fin.succ_injective _ hc)
            exact hval (Subtype.mk.inj hsub)
  -- Lemma 2: pair count identity and sum of sizes of large lines
  have hsumL : ∑ a ∈ L, a.card.choose 2 = 78 := by
    have hunion : L.biUnion (fun a => a.powersetCard 2) =
        (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨a, _, _, hp2⟩
        exact hp2
      · intro hp2
        rcases Finset.card_eq_two.mp hp2 with ⟨i, j, hij, rfl⟩
        rcases hcov i j hij with ⟨e, heL, hi, hj⟩
        refine ⟨e, heL, ?_, Finset.card_pair hij⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hi
        · exact hj
    have hpd : (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      rw [Finset.mem_powersetCard] at hpa hpb
      have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa.1 hpb.1
      have h2 : 2 ≤ (a ∩ b).card := hpa.2 ▸ Finset.card_le_card hsub
      have h1 : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
      omega
    have hcard_bi := Finset.card_biUnion hpd
    rw [hunion] at hcard_bi
    have h78 : ((Finset.univ : Finset (Fin 13)).powersetCard 2).card = 78 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [h78] at hcard_bi
    have hchoose : ∑ a ∈ L, (a.powersetCard 2).card = ∑ a ∈ L, a.card.choose 2 := by
      refine Finset.sum_congr rfl ?_
      intro a _
      exact Finset.card_powersetCard 2 a
    omega
  have hsumB_choose : ∑ b ∈ B, b.card.choose 2 ≤ 29 := by
    set S : Finset (Finset (Fin 13)) := L.filter fun b => ¬ 3 ≤ b.card
    have hsplit := Finset.sum_filter_add_sum_filter_not L (fun b => 3 ≤ b.card)
      (fun a => a.card.choose 2)
    have hcardBS : B.card + S.card = L.card :=
      card_filter_add_card_filter_not' L (fun b => 3 ≤ b.card)
    have hScard : 49 ≤ S.card := by omega
    have hsumS : ∑ a ∈ S, a.card.choose 2 = S.card := by
      have h1 : ∑ a ∈ S, a.card.choose 2 = ∑ _a ∈ S, (1 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        have haL : a ∈ L := (Finset.mem_filter.mp ha).1
        have ha_lt : ¬ 3 ≤ a.card := (Finset.mem_filter.mp ha).2
        have ha_ge : 2 ≤ a.card := hmin a haL
        have ha2 : a.card = 2 := by omega
        rw [ha2]
        decide
      rw [h1]
      simp
    change (∑ b ∈ B, b.card.choose 2) + ∑ a ∈ S, a.card.choose 2 = ∑ a ∈ L, a.card.choose 2 at hsplit
    omega
  have hsumB_card : ∑ b ∈ B, b.card ≤ 21 := by
    have hstep : ∑ b ∈ B, 3 * b.card ≤ ∑ b ∈ B, (b.card.choose 2 + 6) := by
      refine Finset.sum_le_sum ?_
      intro b hb
      have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
      have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
      have hb5 : b.card ≤ 5 := hmax b hbL
      exact choose2_ge_linear b.card hb3 hb5
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hBcard] at hstep
    omega
  -- Lemma 3: degree bounds and double counting on Fin 13
  have hB_biUnion : B.biUnion id = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hd_pos : ∀ v : Fin 13, 1 ≤ d v := by
    intro v
    have hv : v ∈ B.biUnion id := hB_biUnion.symm ▸ Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv with ⟨b, hbB, hvb⟩
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hvb⟩⟩
  have hd_le6 : ∀ v : Fin 13, d v ≤ 6 := by
    intro v
    calc d v ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 6 := hBcard
  have hsum_d_eq : ∑ v : Fin 13, d v = ∑ b ∈ B, b.card := by
    have h1 : ∑ v : Fin 13, d v = ∑ v : Fin 13, ∑ b ∈ B, if v ∈ b then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp
  have hsum_dm1 : ∑ v : Fin 13, (d v - 1) ≤ 8 := by
    have hadd : ∑ v : Fin 13, (d v - 1 + 1) = ∑ v : Fin 13, d v := by
      refine Finset.sum_congr rfl ?_
      intro v _
      have := hd_pos v
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hadd
    simp only [smul_eq_mul, mul_one] at hadd
    omega
  have hsum_d_choose : ∑ v : Fin 13, (d v).choose 2 = 15 := by
    set Q : Fin 13 → Finset (Finset (Finset (Fin 13))) :=
      fun v => (B.filter fun b => v ∈ b).powersetCard 2
    have hunion : (Finset.univ : Finset (Fin 13)).biUnion Q = B.powersetCard 2 := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Q, Finset.mem_powersetCard]
      constructor
      · rintro ⟨v, hp, hp2⟩
        exact ⟨hp.trans (Finset.filter_subset _ _), hp2⟩
      · rintro ⟨hpB, hp2⟩
        rcases Finset.card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
        have haB : a ∈ B := hpB (Finset.mem_insert_self a {b})
        have hbB : b ∈ B := hpB (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have h1 : (a ∩ b).card = 1 := hBinter a haB b hbB hab
        rcases Finset.card_pos.mp (by omega : 0 < (a ∩ b).card) with ⟨v, hv⟩
        rw [Finset.mem_inter] at hv
        refine ⟨v, ?_, Finset.card_pair hab⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haB, hv.1⟩
        · exact Finset.mem_filter.mpr ⟨hbB, hv.2⟩
    have hpd : ((Finset.univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint Q := by
      intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpu hpv
      simp only [Q, Finset.mem_powersetCard] at hpu hpv
      rcases Finset.card_eq_two.mp hpu.2 with ⟨a, b, hab, rfl⟩
      have ha_u := Finset.mem_filter.mp (hpu.1 (Finset.mem_insert_self a {b}))
      have hb_u := Finset.mem_filter.mp (hpu.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have ha_v := Finset.mem_filter.mp (hpv.1 (Finset.mem_insert_self a {b}))
      have hb_v := Finset.mem_filter.mp (hpv.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha_u.2, hb_u.2⟩
        · exact Finset.mem_inter.mpr ⟨ha_v.2, hb_v.2⟩
      have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair huv) ▸ Finset.card_le_card hsub
      have h1 : (a ∩ b).card ≤ 1 := hlin a (Finset.mem_filter.mp ha_u.1).1
        b (Finset.mem_filter.mp hb_u.1).1 hab
      omega
    have hcard_bi := Finset.card_biUnion hpd
    rw [hunion, Finset.card_powersetCard, hBcard] at hcard_bi
    have hchoose : ∑ v : Fin 13, (Q v).card = ∑ v : Fin 13, (d v).choose 2 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      exact Finset.card_powersetCard 2 _
    have h15 : Nat.choose 6 2 = 15 := by decide
    omega
  -- Lemma 4: pencil forcing (there exists a common center v0 with d v0 = 6)
  have hex_v0 : ∃ v0 : Fin 13, d v0 = 6 := by
    by_contra hno6
    have hd_le5 : ∀ v : Fin 13, d v ≤ 5 := by
      intro v
      have hle := hd_le6 v
      have hne : d v ≠ 6 := fun h => hno6 ⟨v, h⟩
      omega
    -- Rule out d u = 5
    have hd_le4 : ∀ v : Fin 13, d v ≤ 4 := by
      intro v
      by_contra hgt4
      have hv5 : d v = 5 := by
        have := hd_le5 v
        omega
      set Bv : Finset (Finset (Fin 13)) := B.filter fun b => v ∈ b
      set Bnv : Finset (Finset (Fin 13)) := B.filter fun b => v ∉ b
      have hBv_card : Bv.card = 5 := hv5
      have hsplit : Bv.card + Bnv.card = B.card :=
        card_filter_add_card_filter_not' B (fun b => v ∈ b)
      have hBnv_pos : Bnv.Nonempty := Finset.card_pos.mp (by omega)
      rcases hBnv_pos with ⟨b6, hb6_mem⟩
      have hb6B : b6 ∈ B := (Finset.mem_filter.mp hb6_mem).1
      have hv_not_b6 : v ∉ b6 := (Finset.mem_filter.mp hb6_mem).2
      have hinter_ne : ∀ a ∈ Bv, (a ∩ b6).Nonempty := by
        intro a ha
        have haB : a ∈ B := (Finset.mem_filter.mp ha).1
        have hva : v ∈ a := (Finset.mem_filter.mp ha).2
        have hab6 : a ≠ b6 := fun h => hv_not_b6 (h ▸ hva)
        have hc1 := hBinter a haB b6 hb6B hab6
        exact Finset.card_pos.mp (by omega)
      let f : Finset (Fin 13) → Fin 13 := fun a =>
        if h : (a ∩ b6).Nonempty then (a ∩ b6).min' h else v
      have hf_mem : ∀ a ∈ Bv, f a ∈ a ∧ f a ∈ b6 := by
        intro a ha
        have hne := hinter_ne a ha
        have hmem : f a ∈ a ∩ b6 := by
          dsimp [f]
          rw [dif_pos hne]
          exact Finset.min'_mem _ hne
        exact Finset.mem_inter.mp hmem
      have hf_ne_v : ∀ a ∈ Bv, f a ≠ v := by
        intro a ha heq
        exact hv_not_b6 (heq ▸ (hf_mem a ha).2)
      have hf_deg : ∀ a ∈ Bv, 2 ≤ d (f a) := by
        intro a ha
        have haB : a ∈ B := (Finset.mem_filter.mp ha).1
        have hva : v ∈ a := (Finset.mem_filter.mp ha).2
        have hab6 : a ≠ b6 := fun h => hv_not_b6 (h ▸ hva)
        have hsub : ({a, b6} : Finset (Finset (Fin 13))) ⊆ B.filter (fun b => f a ∈ b) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]
            exact Finset.mem_filter.mpr ⟨haB, (hf_mem a ha).1⟩
          · rw [hx]
            exact Finset.mem_filter.mpr ⟨hb6B, (hf_mem a ha).2⟩
        calc 2 = ({a, b6} : Finset (Finset (Fin 13))).card := (Finset.card_pair hab6).symm
          _ ≤ d (f a) := Finset.card_le_card hsub
      have hf_inj : Set.InjOn f (Bv : Set (Finset (Fin 13))) := by
        intro a1 ha1 a2 ha2 hfeq
        by_contra hne
        have ha1L : a1 ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
        have ha2L : a2 ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1
        have hsub : ({v, f a1} : Finset (Fin 13)) ⊆ a1 ∩ a2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2⟩
          · exact Finset.mem_inter.mpr ⟨(hf_mem a1 ha1).1, hfeq ▸ (hf_mem a2 ha2).1⟩
        have h2 : 2 ≤ (a1 ∩ a2).card :=
          (Finset.card_pair (hf_ne_v a1 ha1).symm) ▸ Finset.card_le_card hsub
        have h1 : (a1 ∩ a2).card ≤ 1 := hlin a1 ha1L a2 ha2L hne
        omega
      set T : Finset (Fin 13) := Bv.image f
      have hTcard : T.card = 5 := by
        rw [Finset.card_image_of_injOn hf_inj]
        exact hv5
      have hv_not_T : v ∉ T := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a, ha, hfa⟩
        exact hf_ne_v a ha hfa
      have hsumT : 5 ≤ ∑ x ∈ T, (d x - 1) := by
        calc 5 = ∑ _x ∈ T, (1 : ℕ) := by simp [hTcard]
          _ ≤ ∑ x ∈ T, (d x - 1) := by
            refine Finset.sum_le_sum ?_
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            have := hf_deg a ha
            omega
      have hsum_ins : ∑ x ∈ insert v T, (d x - 1) ≤ ∑ x : Fin 13, (d x - 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_insert hv_not_T] at hsum_ins
      omega
    -- Rule out d u = 4
    have hd_le3 : ∀ v : Fin 13, d v ≤ 3 := by
      intro u
      by_contra hgt3
      have hu4 : d u = 4 := by
        have := hd_le4 u
        omega
      by_cases hex2 : ∃ w : Fin 13, w ≠ u ∧ d w = 4
      · rcases hex2 with ⟨w, hwu, hw4⟩
        set Bu : Finset (Finset (Fin 13)) := B.filter fun b => u ∈ b
        set Bw : Finset (Finset (Fin 13)) := B.filter fun b => w ∈ b
        have hinter_le1 : (Bu ∩ Bw).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro a ha b hb
          by_contra hab
          rw [Finset.mem_inter] at ha hb
          have ha_u := Finset.mem_filter.mp ha.1
          have ha_w := Finset.mem_filter.mp ha.2
          have hb_u := Finset.mem_filter.mp hb.1
          have hb_w := Finset.mem_filter.mp hb.2
          have hsub : ({u, w} : Finset (Fin 13)) ⊆ a ∩ b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨ha_u.2, hb_u.2⟩
            · exact Finset.mem_inter.mpr ⟨ha_w.2, hb_w.2⟩
          have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair hwu.symm) ▸ Finset.card_le_card hsub
          have h1 : (a ∩ b).card ≤ 1 := hlin a (Finset.mem_filter.mp ha_u.1).1
            b (Finset.mem_filter.mp hb_u.1).1 hab
          omega
        have hunion_le6 : (Bu ∪ Bw).card ≤ 6 := by
          calc (Bu ∪ Bw).card ≤ B.card := Finset.card_le_card
                (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            _ = 6 := hBcard
        have hBu_card : Bu.card = 4 := hu4
        have hBw_card : Bw.card = 4 := hw4
        have hui := Finset.card_union_add_card_inter Bu Bw
        omega
      · have hother_le3 : ∀ v ∈ (Finset.univ : Finset (Fin 13)).erase u, d v ≤ 3 := by
          intro v hv
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          have hv4 : d v ≤ 4 := hd_le4 v
          have hne4 : d v ≠ 4 := fun h => hex2 ⟨v, hvu, h⟩
          omega
        have hch_er : (d u).choose 2 + ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase u, (d v).choose 2 = 15 := by
          rw [Finset.add_sum_erase Finset.univ (fun v => (d v).choose 2) (Finset.mem_univ u)]
          exact hsum_d_choose
        have hdm_er : (d u - 1) + ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase u, (d v - 1) ≤ 8 := by
          rw [Finset.add_sum_erase Finset.univ (fun v => d v - 1) (Finset.mem_univ u)]
          exact hsum_dm1
        have hstep : ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase u, 2 * (d v).choose 2 ≤
            ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase u, 3 * (d v - 1) := by
          refine Finset.sum_le_sum ?_
          intro v hv
          exact choose2_le_linear (d v) (hd_pos v) (hother_le3 v hv)
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hstep
        have hu6 : (d u).choose 2 = 6 := by
          rw [hu4]
          decide
        omega
    -- All degrees at most 3 contradicts sum of choose 2 = 15
    have hstep : ∑ v : Fin 13, 2 * (d v).choose 2 ≤ ∑ v : Fin 13, 3 * (d v - 1) := by
      refine Finset.sum_le_sum ?_
      intro v _
      exact choose2_le_linear (d v) (hd_pos v) (hd_le3 v)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hstep
    omega
  -- Lemma 5: exact 6-triangle pencil structure around v0
  rcases hex_v0 with ⟨v0, hv0⟩
  have hv0_mem_all : ∀ b ∈ B, v0 ∈ b := by
    have heq : B.filter (fun b => v0 ∈ b) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change B.card ≤ d v0; omega)
    intro b hb
    have hmem : b ∈ B.filter (fun b => v0 ∈ b) := heq.symm ▸ hb
    exact (Finset.mem_filter.mp hmem).2
  have hd_other : ∀ v : Fin 13, v ≠ v0 → d v = 1 := by
    have hch_er : (d v0).choose 2 + ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase v0, (d v).choose 2 = 15 := by
      rw [Finset.add_sum_erase Finset.univ (fun v => (d v).choose 2) (Finset.mem_univ v0)]
      exact hsum_d_choose
    have hv0_15 : (d v0).choose 2 = 15 := by
      rw [hv0]
      decide
    have hsum_zero : ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase v0, (d v).choose 2 = 0 := by omega
    intro v hvv0
    have hzv : (d v).choose 2 = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum_zero) v (Finset.mem_erase.mpr ⟨hvv0, Finset.mem_univ v⟩)
    have hpos := hd_pos v
    by_contra hne1
    have hge2 : 2 ≤ d v := by omega
    have hch_pos : 0 < (d v).choose 2 := Nat.choose_pos hge2
    omega
  have hB_card3 : ∀ b ∈ B, b.card = 3 := by
    have hsum_d18 : ∑ v : Fin 13, d v = 18 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
      have h12 : ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase v0, d v = 12 := by
        have heq1 : ∑ v ∈ (Finset.univ : Finset (Fin 13)).erase v0, d v =
            ∑ _v ∈ (Finset.univ : Finset (Fin 13)).erase v0, (1 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          exact hd_other v (Finset.mem_erase.mp hv).1
        rw [heq1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v0),
          Finset.card_univ, Fintype.card_fin]
        decide
      omega
    have hsumB18 : ∑ b ∈ B, b.card = 18 := hsum_d_eq.symm.trans hsum_d18
    intro b0 hb0
    have hb0_ge3 : 3 ≤ b0.card := (Finset.mem_filter.mp hb0).2
    by_contra hne3
    have hb0_ge4 : 4 ≤ b0.card := by omega
    have her : ∑ b ∈ B.erase b0, b.card ≥ 15 := by
      calc ∑ b ∈ B.erase b0, b.card ≥ ∑ _b ∈ B.erase b0, (3 : ℕ) := by
            refine Finset.sum_le_sum ?_
            intro b hb
            exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
        _ = 15 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hb0, hBcard]
            decide
    have htot := Finset.add_sum_erase B (fun b => b.card) hb0
    omega
  -- Unique triangle containing each v != v0
  have hbOf_ex : ∀ v : Fin 13, v ≠ v0 → ∃ b ∈ B, v ∈ b := by
    intro v _
    have hpos : 0 < (B.filter fun b => v ∈ b).card := by
      change 0 < d v
      have := hd_pos v
      omega
    rcases Finset.card_pos.mp hpos with ⟨b, hb⟩
    exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  let bOf : (v : Fin 13) → v ≠ v0 → Finset (Fin 13) := fun v hv =>
    Classical.choose (hbOf_ex v hv)
  have hbOf_memB : ∀ (v : Fin 13) (hv : v ≠ v0), bOf v hv ∈ B := fun v hv =>
    (Classical.choose_spec (hbOf_ex v hv)).1
  have hbOf_mem : ∀ (v : Fin 13) (hv : v ≠ v0), v ∈ bOf v hv := fun v hv =>
    (Classical.choose_spec (hbOf_ex v hv)).2
  have hbOf_unique : ∀ (v : Fin 13) (hv : v ≠ v0) (b : Finset (Fin 13)),
      b ∈ B → v ∈ b → b = bOf v hv := by
    intro v hv b hbB hvb
    have hcard1 : (B.filter fun x => v ∈ x).card ≤ 1 := by
      change d v ≤ 1
      have := hd_other v hv
      omega
    exact Finset.card_le_one.mp hcard1 b (Finset.mem_filter.mpr ⟨hbB, hvb⟩)
      (bOf v hv) (Finset.mem_filter.mpr ⟨hbOf_memB v hv, hbOf_mem v hv⟩)
  -- Indexing the 6 triangles and embedding Fin 13 \ {v0} into Fin 12
  let eB : { b : Finset (Fin 13) // b ∈ B } ≃ Fin 6 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])
  have herase_card2 : ∀ b ∈ B, (b.erase v0).card = 2 := by
    intro b hb
    rw [Finset.card_erase_of_mem (hv0_mem_all b hb), hB_card3 b hb]
  let phi : (v : Fin 13) → v ≠ v0 → Fin 12 := fun v hv =>
    let b := bOf v hv
    let hb := hbOf_memB v hv
    let i := eB ⟨b, hb⟩
    let S := b.erase v0
    let hSpos : S.Nonempty := Finset.card_pos.mp (by rw [herase_card2 b hb]; omega)
    ⟨2 * i.1 + if v = S.min' hSpos then 0 else 1, by
      have hi : i.1 < 6 := i.2
      split_ifs <;> omega⟩
  have hphi_div : ∀ (v : Fin 13) (hv : v ≠ v0),
      (phi v hv).1 / 2 = (eB ⟨bOf v hv, hbOf_memB v hv⟩).1 := by
    intro v hv
    dsimp [phi]
    split_ifs <;> omega
  have hphi_congr : ∀ {a b : Fin 13} (ha : a ≠ v0) (hb : b ≠ v0),
      a = b → phi a ha = phi b hb := by
    intro a b ha hb hab
    subst hab
    rfl
  have hphi_inj : ∀ (u : Fin 13) (hu : u ≠ v0) (v : Fin 13) (hv : v ≠ v0),
      phi u hu = phi v hv → u = v := by
    intro u hu v hv hpeq
    have hdiv : (phi u hu).1 / 2 = (phi v hv).1 / 2 := congrArg (fun x => x.1 / 2) hpeq
    rw [hphi_div u hu, hphi_div v hv] at hdiv
    have hbeq : bOf u hu = bOf v hv :=
      congrArg Subtype.val (eB.injective (Fin.ext hdiv))
    set b := bOf u hu
    have hbB : b ∈ B := hbOf_memB u hu
    set S := b.erase v0
    have hS2 : S.card = 2 := herase_card2 b hbB
    have huS : u ∈ S := Finset.mem_erase.mpr ⟨hu, hbOf_mem u hu⟩
    have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hv, hbeq ▸ hbOf_mem v hv⟩
    have hval := congrArg Fin.val hpeq
    dsimp [phi] at hval
    have hmin_eq : (bOf u hu).erase v0 = (bOf v hv).erase v0 := congrArg (fun s => s.erase v0) hbeq
    have hi_eq : (eB ⟨bOf u hu, hbOf_memB u hu⟩).1 = (eB ⟨bOf v hv, hbOf_memB v hv⟩).1 := hdiv
    have hbit : (if u = S.min' (Finset.card_pos.mp (by omega)) then 0 else 1) =
        (if v = S.min' (Finset.card_pos.mp (by omega)) then 0 else 1) := by
      have hmin_u : ((bOf u hu).erase v0).min'
          (Finset.card_pos.mp (by rw [herase_card2 _ (hbOf_memB u hu)]; omega)) =
          S.min' (Finset.card_pos.mp (by omega)) :=
        min'_congr rfl _ _
      have hmin_v : ((bOf v hv).erase v0).min'
          (Finset.card_pos.mp (by rw [herase_card2 _ (hbOf_memB v hv)]; omega)) =
          S.min' (Finset.card_pos.mp (by omega)) :=
        min'_congr hmin_eq.symm _ _
      rw [hmin_u, hmin_v] at hval
      omega
    rcases card_two_mem_or S hS2 huS with hu_min | hu_max
    · rcases card_two_mem_or S hS2 hvS with hv_min | hv_max
      · exact hu_min.trans hv_min.symm
      · have hne := card_two_min_ne_max S hS2
        rw [if_pos hu_min, if_neg (fun h => hne (h.symm.trans hv_max))] at hbit
        omega
    · rcases card_two_mem_or S hS2 hvS with hv_min | hv_max
      · have hne := card_two_min_ne_max S hS2
        rw [if_neg (fun h => hne (h.symm.trans hu_max)), if_pos hv_min] at hbit
        omega
      · exact hu_max.trans hv_max.symm
  -- Properties of 2-element lines in L \ B
  have hsmall_card2 : ∀ e ∈ L, e ∉ B → e.card = 2 := by
    intro e heL heB
    have hge2 := hmin e heL
    have hnot3 : ¬ 3 ≤ e.card := fun h => heB (Finset.mem_filter.mpr ⟨heL, h⟩)
    omega
  have hsmall_no_v0 : ∀ e ∈ L, e ∉ B → v0 ∉ e := by
    intro e heL heB hv0e
    have he2 : e.card = 2 := hsmall_card2 e heL heB
    have hne_mm := card_two_min_ne_max e he2
    have hpos : e.Nonempty := Finset.card_pos.mp (by omega)
    have hex_x : ∃ x ∈ e, x ≠ v0 := by
      by_cases h : e.min' hpos = v0
      · exact ⟨e.max' hpos, Finset.max'_mem e hpos, fun hm => hne_mm (h.trans hm.symm)⟩
      · exact ⟨e.min' hpos, Finset.min'_mem e hpos, h⟩
    rcases hex_x with ⟨x, hxe, hxv0⟩
    set b := bOf x hxv0
    have hbB : b ∈ B := hbOf_memB x hxv0
    have hbL : b ∈ L := (Finset.mem_filter.mp hbB).1
    have heb : e ≠ b := fun h => heB (h ▸ hbB)
    have hsub : ({v0, x} : Finset (Fin 13)) ⊆ e ∩ b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]
        exact Finset.mem_inter.mpr ⟨hv0e, hv0_mem_all b hbB⟩
      · rw [hz]
        exact Finset.mem_inter.mpr ⟨hxe, hbOf_mem x hxv0⟩
    have h2 : 2 ≤ (e ∩ b).card := (Finset.card_pair hxv0.symm) ▸ Finset.card_le_card hsub
    have h1 : (e ∩ b).card ≤ 1 := hlin e heL b hbL heb
    omega
  have hsmall_cross : ∀ e ∈ L, e ∉ B → ∀ (u : Fin 13) (hu : u ≠ v0) (w : Fin 13) (hw : w ≠ v0),
      u ∈ e → w ∈ e → u ≠ w → (phi u hu).1 / 2 ≠ (phi w hw).1 / 2 := by
    intro e heL heB u hu w hw hue hwe huw heq
    rw [hphi_div u hu, hphi_div w hw] at heq
    have hbeq : bOf u hu = bOf w hw :=
      congrArg Subtype.val (eB.injective (Fin.ext heq))
    set b := bOf u hu
    have hbB : b ∈ B := hbOf_memB u hu
    have hbL : b ∈ L := (Finset.mem_filter.mp hbB).1
    have heb : e ≠ b := fun h => heB (h ▸ hbB)
    have hsub : ({u, w} : Finset (Fin 13)) ⊆ e ∩ b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]
        exact Finset.mem_inter.mpr ⟨hue, hbOf_mem u hu⟩
      · rw [hz]
        exact Finset.mem_inter.mpr ⟨hwe, hbeq ▸ hbOf_mem w hw⟩
    have h2 : 2 ≤ (e ∩ b).card := (Finset.card_pair huw) ▸ Finset.card_le_card hsub
    have h1 : (e ∩ b).card ≤ 1 := hlin e heL b hbL heb
    omega
  -- Lemma 6: explicit 13-coloring of L
  let c : { A : Finset (Fin 13) // A ∈ L } → Fin 13 := fun A =>
    if hB : A.1 ∈ B then
      ⟨7 + (eB ⟨A.1, hB⟩).1, by have := (eB ⟨A.1, hB⟩).2; omega⟩
    else
      have h2 : A.1.card = 2 := hsmall_card2 A.1 A.2 hB
      have hpos : A.1.Nonempty := Finset.card_pos.mp (by omega)
      have hnv0 : v0 ∉ A.1 := hsmall_no_v0 A.1 A.2 hB
      let u := A.1.min' hpos
      let w := A.1.max' hpos
      have hu : u ≠ v0 := fun h => hnv0 (h ▸ Finset.min'_mem A.1 hpos)
      have hw : w ≠ v0 := fun h => hnv0 (h ▸ Finset.max'_mem A.1 hpos)
      edgeColor (phi u hu) (phi w hw)
  -- Helper: value of c on a small line written as {x, y}
  have hc_small_eq : ∀ (A : { s : Finset (Fin 13) // s ∈ L }) (hA : A.1 ∉ B)
      (x : Fin 13) (hx : x ≠ v0) (hxA : x ∈ A.1),
      ∃ (y : Fin 13) (hy : y ≠ v0), y ∈ A.1 ∧ y ≠ x ∧ A.1 = {x, y} ∧
        c A = edgeColor (phi x hx) (phi y hy) := by
    intro A hA x hx hxA
    have h2 : A.1.card = 2 := hsmall_card2 A.1 A.2 hA
    have hpos : A.1.Nonempty := Finset.card_pos.mp (by omega)
    have hnv0 : v0 ∉ A.1 := hsmall_no_v0 A.1 A.2 hA
    set u := A.1.min' hpos
    set w := A.1.max' hpos
    have hu : u ≠ v0 := fun h => hnv0 (h ▸ Finset.min'_mem A.1 hpos)
    have hw : w ≠ v0 := fun h => hnv0 (h ▸ Finset.max'_mem A.1 hpos)
    have huw : u ≠ w := card_two_min_ne_max A.1 h2
    have hpair : A.1 = {u, w} := card_two_eq_pair A.1 h2
    have hcA : c A = edgeColor (phi u hu) (phi w hw) := by
      dsimp [c]
      rw [dif_neg hA]
    rcases card_two_mem_or A.1 h2 hxA with hxu | hxw
    · refine ⟨w, hw, Finset.max'_mem A.1 hpos, ?_, ?_, ?_⟩
      · exact fun h => huw (hxu.symm.trans h.symm)
      · rw [hxu]
        exact hpair
      · rw [hcA, hphi_congr hx hu hxu]
    · refine ⟨u, hu, Finset.min'_mem A.1 hpos, ?_, ?_, ?_⟩
      · exact fun h => huw (h.trans hxw)
      · rw [hxw, Finset.pair_comm]
        exact hpair
      · rw [hcA, edgeColor_symm, hphi_congr hx hw hxw]
  refine ⟨c, ?_⟩
  intro A B' hAB hne
  rcases hne with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  have hval : A.1 ≠ B'.1 := fun h => hAB (Subtype.ext h)
  by_cases hA : A.1 ∈ B
  · by_cases hB' : B'.1 ∈ B
    · dsimp [c]
      rw [dif_pos hA, dif_pos hB']
      intro heq
      have h1 : (eB ⟨A.1, hA⟩).1 = (eB ⟨B'.1, hB'⟩).1 := by
        have hfv := congrArg Fin.val heq
        dsimp at hfv
        omega
      exact hval (Subtype.mk.inj (eB.injective (Fin.ext h1)))
    · have hnv0 : v0 ∉ B'.1 := hsmall_no_v0 B'.1 B'.2 hB'
      have hxv0 : x ≠ v0 := fun h => hnv0 (h ▸ hx.2)
      rcases hc_small_eq B' hB' x hxv0 hx.2 with ⟨y, hy, hyB', hyx, _, hcB'⟩
      have hcross : (phi x hxv0).1 / 2 ≠ (phi y hy).1 / 2 :=
        hsmall_cross B'.1 B'.2 hB' x hxv0 y hy hx.2 hyB' hyx.symm
      have hbAx : A.1 = bOf x hxv0 := hbOf_unique x hxv0 A.1 hA hx.1
      have hdiv_eq : (eB ⟨A.1, hA⟩).1 = (phi x hxv0).1 / 2 := by
        rw [hphi_div x hxv0]
        exact congrArg (fun z => (eB z).1) (Subtype.ext hbAx)
      have hcA : c A = ⟨7 + (phi x hxv0).1 / 2, by have := (phi x hxv0).2; omega⟩ := by
        dsimp [c]
        rw [dif_pos hA]
        exact Fin.ext (by simp [hdiv_eq])
      rw [hcA, hcB']
      exact (edgeColor_ne_tri hcross (by have := (phi x hxv0).2; omega)).symm
  · by_cases hB' : B'.1 ∈ B
    · have hnv0 : v0 ∉ A.1 := hsmall_no_v0 A.1 A.2 hA
      have hxv0 : x ≠ v0 := fun h => hnv0 (h ▸ hx.1)
      rcases hc_small_eq A hA x hxv0 hx.1 with ⟨y, hy, hyA, hyx, _, hcA⟩
      have hcross : (phi x hxv0).1 / 2 ≠ (phi y hy).1 / 2 :=
        hsmall_cross A.1 A.2 hA x hxv0 y hy hx.1 hyA hyx.symm
      have hbBx : B'.1 = bOf x hxv0 := hbOf_unique x hxv0 B'.1 hB' hx.2
      have hdiv_eq : (eB ⟨B'.1, hB'⟩).1 = (phi x hxv0).1 / 2 := by
        rw [hphi_div x hxv0]
        exact congrArg (fun z => (eB z).1) (Subtype.ext hbBx)
      have hcB' : c B' = ⟨7 + (phi x hxv0).1 / 2, by have := (phi x hxv0).2; omega⟩ := by
        dsimp [c]
        rw [dif_pos hB']
        exact Fin.ext (by simp [hdiv_eq])
      rw [hcA, hcB']
      exact edgeColor_ne_tri hcross (by have := (phi x hxv0).2; omega)
    · have hnv0 : v0 ∉ A.1 := hsmall_no_v0 A.1 A.2 hA
      have hxv0 : x ≠ v0 := fun h => hnv0 (h ▸ hx.1)
      rcases hc_small_eq A hA x hxv0 hx.1 with ⟨y1, hy1, hy1A, hy1x, hApair, hcA⟩
      rcases hc_small_eq B' hB' x hxv0 hx.2 with ⟨y2, hy2, hy2B', hy2x, hBpair, hcB'⟩
      have hy12 : y1 ≠ y2 := by
        intro heq
        apply hval
        rw [hApair, hBpair, heq]
      have hphi_ne : phi y1 hy1 ≠ phi y2 hy2 := fun h => hy12 (hphi_inj y1 hy1 y2 hy2 h)
      have hc1 : (phi x hxv0).1 / 2 ≠ (phi y1 hy1).1 / 2 :=
        hsmall_cross A.1 A.2 hA x hxv0 y1 hy1 hx.1 hy1A hy1x.symm
      have hc2 : (phi x hxv0).1 / 2 ≠ (phi y2 hy2).1 / 2 :=
        hsmall_cross B'.1 B'.2 hB' x hxv0 y2 hy2 hx.2 hy2B' hy2x.symm
      rw [hcA, hcB']
      exact edgeColor_proper hc1 hc2 hphi_ne
