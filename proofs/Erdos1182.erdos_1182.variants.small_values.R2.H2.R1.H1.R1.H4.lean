import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-
Proof of `Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1.H4`:
every triangle-free graph `C` on 15 vertices has a copy of the 8-vertex
Brandt-Brinkmann-Harmuth template `G` (mask `70781333153792`) in `Cᶜ`.

Pure elementary graph-theoretic proof (zero search / zero certificates):
1. Show `alpha(C) ≤ 6` (star at vertex `4` vs. 8-vertex independent complement).
2. Show `alpha(C) ≤ 5` (adjacent `(4, 5)` and non-adjacent `(5, 3)` embeddings
   into `Gᶜ`, followed by double counting 3-neighbor vertices in `R`).
3. Classify 6-vertex common non-neighborhoods `P` of non-adjacent pairs `(v, u)`:
   either `P` contains a `C_5` or is bipartite `(3, 3)` with ≥ 2 missing edges
   (both embed `G` directly), or else `twiceEdges(P) ≥ 16` and `δ(P) ≥ 2`.
4. Deduce `|P(v, u)| ≤ 6` for every non-adjacent pair `v ≠ u`.
5. Deduce `deg_C(v) ∈ {4, 5}` for every vertex `v : Fin 15`.
6. For any degree-4 vertex `v`, let `M = M(v)` (`|M| = 10`) and `D_3 = {u ∈ M | deg_M u = 3}`.
   Show `2 * deg_{D_3}(u) ≥ |D_3|` for all `u ∈ D_3`, ruling out `|D_3| ∈ {4, 6}`,
   hence `|D_3| ≤ 2`.
7. By handshaking `S_4 = {v | deg_C v = 4}` is nonempty. Counting edges between
   `N_C(v)` and `M(v)` yields `2 + |M(v) ∩ S_4| + |N_C(v) ∩ S_5| = |D_3| ≤ 2`,
   forcing `S_4 = {v} ∪ N_C(v)`. Applying the same conclusion to any `w ∈ N_C(v)`
   forces `N_C(w) ⊆ {v}` (since `N_C(v)` is independent), contradicting `deg_C(w) = 4`.
-/

namespace OMA.Erdos1182H4

open SimpleGraph Finset

abbrev V := Fin 15

def templateMask : ℕ := 70781333153792

def templateG : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ templateMask.testBit ((min i j).val * 8 + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

def allow (i j : Fin 8) : Bool :=
  templateMask.testBit ((min i j).val * 8 + (max i j).val)

lemma allow_symm (i j : Fin 8) : allow i j = allow j i := by
  simp only [allow, min_comm i j, max_comm i j]

def mk8 (v0 v1 v2 v3 v4 v5 v6 v7 : V) : Fin 8 → V
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7

lemma mk8_injective {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    Function.Injective (mk8 v0 v1 v2 v3 v4 v5 v6 v7) := by
  intro i j hij
  have hget : ∀ k : Fin 8,
      ([v0, v1, v2, v3, v4, v5, v6, v7] : List V)[k.val]'(by simp [k.isLt]) =
      mk8 v0 v1 v2 v3 v4 v5 v6 v7 k := by
    intro k
    fin_cases k <;> rfl
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have heq : (⟨i.val, by simp [i.isLt]⟩ : Fin [v0, v1, v2, v3, v4, v5, v6, v7].length) =
      ⟨j.val, by simp [j.isLt]⟩ := by
    apply hinj
    simpa only [hget i, hget j] using hij
  exact Fin.ext (congrArg Fin.val heq)

lemma copy_of_embed {C : SimpleGraph V} (f : Fin 8 → V)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ i j : Fin 8, C.Adj (f i) (f j) → allow i j = true) :
    templateG ⊑ Cᶜ := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  refine ⟨fun h => hij.1 (hf_inj h), fun hC => ?_⟩
  have hallow := hf_adj i j hC
  exact Bool.false_ne_true (hij.2.symm.trans hallow)

lemma copy_of_mk8 {C : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup)
    (hv0 : ∀ w ∈ ([v1, v2, v3, v4, v5, v6, v7] : List V), ¬ C.Adj v0 w)
    (hv7 : ∀ w ∈ ([v1, v2, v3, v4, v5, v6] : List V), ¬ C.Adj v7 w)
    (h12 : ¬ C.Adj v1 v2) (h14 : ¬ C.Adj v1 v4) (h16 : ¬ C.Adj v1 v6)
    (h26 : ¬ C.Adj v2 v6) (h35 : ¬ C.Adj v3 v5) (h36 : ¬ C.Adj v3 v6) :
    templateG ⊑ Cᶜ := by
  refine copy_of_embed (mk8 v0 v1 v2 v3 v4 v5 v6 v7) (mk8_injective hnd) ?_
  suffices hlt : ∀ i j : Fin 8, i < j →
      C.Adj (mk8 v0 v1 v2 v3 v4 v5 v6 v7 i) (mk8 v0 v1 v2 v3 v4 v5 v6 v7 j) →
      allow i j = true by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt i j h hij
    · exact (hij.ne rfl).elim
    · rw [allow_symm]; exact hlt j i h hij.symm
  intro i j hlt hij
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hlt; decide)
  all_goals dsimp only [mk8] at hij
  all_goals first
    | decide
    | exact (hv0 _ (by simp) hij).elim
    | exact (hv7 _ (by simp) hij.symm).elim
    | exact (h12 hij).elim
    | exact (h14 hij).elim
    | exact (h16 hij).elim
    | exact (h26 hij).elim
    | exact (h35 hij).elim
    | exact (h36 hij).elim

def IsIndep (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ C.Adj a b

def nbr (C : SimpleGraph V) [DecidableRel C.Adj] (S : Finset V) (x : V) : Finset V :=
  S.filter (C.Adj x)

def nonNbr (C : SimpleGraph V) [DecidableRel C.Adj] (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y => y ≠ x ∧ ¬ C.Adj x y)

def twiceEdges (C : SimpleGraph V) [DecidableRel C.Adj] (S : Finset V) : ℕ :=
  ∑ x ∈ S, (nbr C S x).card

section Helpers

variable {C : SimpleGraph V} [DecidableRel C.Adj]

lemma mem_nbr {S : Finset V} {x y : V} : y ∈ nbr C S x ↔ y ∈ S ∧ C.Adj x y := by
  simp [nbr]

lemma mem_nonNbr {S : Finset V} {x y : V} : y ∈ nonNbr C S x ↔ y ∈ S ∧ y ≠ x ∧ ¬ C.Adj x y := by
  simp [nonNbr]

lemma nbr_subset {S : Finset V} {x : V} : nbr C S x ⊆ S :=
  filter_subset _ _

lemma nonNbr_subset {S : Finset V} {x : V} : nonNbr C S x ⊆ S :=
  filter_subset _ _

lemma nbr_mono {S T : Finset V} {x : V} (h : S ⊆ T) : nbr C S x ⊆ nbr C T x := by
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨h hy.1, hy.2⟩

lemma card_sdiff_sub {A B : Finset V} (h : B ⊆ A) : (A \ B).card = A.card - B.card := by
  rw [card_sdiff, inter_eq_left.mpr h]

omit [DecidableRel C.Adj] in
lemma no_triangle (hC : C.CliqueFree 3) {a b c : V}
    (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c) : False := by
  apply hC {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have h1 : a ≠ b := hab.ne
    have h2 : a ≠ c := hac.ne
    have h3 : b ≠ c := hbc.ne
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h3]
    · simp [h1, h2]

lemma nbr_isIndep (hC : C.CliqueFree 3) (S : Finset V) (x : V) : IsIndep C (nbr C S x) := by
  intro a ha b hb hab
  rw [mem_nbr] at ha hb
  exact no_triangle hC ha.2 hb.2 hab

lemma disjoint_nbr_of_adj (hC : C.CliqueFree 3) (S : Finset V) {x y : V}
    (hxy : C.Adj x y) : Disjoint (nbr C S x) (nbr C S y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [mem_nbr] at hzx hzy
  exact no_triangle hC hxy hzx.2 hzy.2

lemma not_adj_of_card_nbr_gt (hC : C.CliqueFree 3) {S : Finset V} {x y : V}
    (h : S.card < (nbr C S x).card + (nbr C S y).card) : ¬ C.Adj x y := by
  intro hxy
  have hdisj := disjoint_nbr_of_adj hC S hxy
  have hsub : nbr C S x ∪ nbr C S y ⊆ S := union_subset nbr_subset nbr_subset
  have hle : (nbr C S x ∪ nbr C S y).card ≤ S.card := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hle
  omega

lemma card_nonNbr_add_nbr {S : Finset V} {x : V} (hx : x ∈ S) :
    (nonNbr C S x).card + (nbr C S x).card + 1 = S.card := by
  have h1 : Disjoint (nonNbr C S x) (nbr C S x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [mem_nonNbr] at hy1
    rw [mem_nbr] at hy2
    exact hy1.2.2 hy2.2
  have h2 : x ∉ nonNbr C S x ∪ nbr C S x := by
    intro h
    rw [mem_union] at h
    rcases h with h | h
    · exact (mem_nonNbr.mp h).2.1 rfl
    · exact (mem_nbr.mp h).2.ne rfl
  have hun : insert x (nonNbr C S x ∪ nbr C S x) = S := by
    ext y
    simp only [mem_insert, mem_union, mem_nonNbr, mem_nbr]
    constructor
    · rintro (rfl | ⟨hy, _, _⟩ | ⟨hy, _⟩)
      · exact hx
      · exact hy
      · exact hy
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · by_cases hadj : C.Adj x y
        · exact Or.inr (Or.inr ⟨hy, hadj⟩)
        · exact Or.inr (Or.inl ⟨hy, hyx, hadj⟩)
  have hc := congrArg Finset.card hun
  rw [card_insert_of_notMem h2, card_union_of_disjoint h1] at hc
  omega

lemma sum_nbr_comm (A B : Finset V) :
    ∑ a ∈ A, (nbr C B a).card = ∑ b ∈ B, (nbr C A b).card := by
  have hA : ∑ a ∈ A, (nbr C B a).card = ∑ a ∈ A, ∑ b ∈ B, if C.Adj a b then 1 else 0 := by
    refine sum_congr rfl fun a _ => ?_
    rw [nbr, card_filter]
  have hB : ∑ b ∈ B, (nbr C A b).card = ∑ b ∈ B, ∑ a ∈ A, if C.Adj b a then 1 else 0 := by
    refine sum_congr rfl fun b _ => ?_
    rw [nbr, card_filter]
  rw [hA, hB, Finset.sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp [C.adj_comm]

lemma even_twiceEdges (S : Finset V) : Even (twiceEdges C S) := by
  have hsplit : twiceEdges C S =
      (∑ x ∈ S, ∑ y ∈ S, if C.Adj x y ∧ x < y then 1 else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if C.Adj x y ∧ y < x then 1 else 0) := by
    rw [twiceEdges, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    have hx : (nbr C S x).card = ∑ y ∈ S, if C.Adj x y then 1 else 0 := by
      rw [nbr, card_filter]
    rw [hx]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : C.Adj x y
    · have hne : x ≠ y := hxy.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hxy, hlt, not_lt_of_gt hlt]
      · simp [hxy, hgt, not_lt_of_gt hgt]
    · simp [hxy]
  have heq : (∑ x ∈ S, ∑ y ∈ S, if C.Adj x y ∧ y < x then 1 else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if C.Adj x y ∧ x < y then 1 else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [C.adj_comm]
  rw [hsplit, heq]
  exact ⟨_, rfl⟩

lemma exists_fin_bij {S : Finset V} {k : ℕ} (h : S.card = k) :
    ∃ f : Fin k → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ (∀ x ∈ S, ∃ i, f i = x) := by
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h])).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).2, ?_⟩
  intro x hx
  exact ⟨e.symm ⟨x, hx⟩, by simp [e]⟩

lemma exists_superset_card {S I : Finset V} {k : ℕ}
    (hSI : S ⊆ I) (hSk : S.card ≤ k) (hkI : k ≤ I.card) :
    ∃ W : Finset V, S ⊆ W ∧ W ⊆ I ∧ W.card = k := by
  have hdiff : k - S.card ≤ (I \ S).card := by
    rw [card_sdiff_sub hSI]
    omega
  obtain ⟨Z, hZsub, hZcard⟩ := exists_subset_card_eq hdiff
  refine ⟨S ∪ Z, subset_union_left, union_subset hSI (hZsub.trans sdiff_subset), ?_⟩
  have hdisj : Disjoint S Z := by
    rw [Finset.disjoint_left]
    intro x hxS hxZ
    exact (mem_sdiff.mp (hZsub hxZ)).2 hxS
  rw [card_union_of_disjoint hdisj, hZcard]
  omega

omit [DecidableRel C.Adj] in
lemma indep_le_of_not_indep {k : ℕ} (hk : ∀ I : Finset V, IsIndep C I → I.card ≠ k)
    {I : Finset V} (hI : IsIndep C I) : I.card < k := by
  by_contra hge
  push Not at hge
  obtain ⟨J, hJI, hJcard⟩ := exists_subset_card_eq hge
  exact hk J (fun a ha b hb => hI a (hJI ha) b (hJI hb)) hJcard

lemma card_nbr_le_of_alpha {k : ℕ} (hC : C.CliqueFree 3)
    (hα : ∀ I : Finset V, IsIndep C I → I.card ≤ k) (S : Finset V) (x : V) :
    (nbr C S x).card ≤ k :=
  hα (nbr C S x) (nbr_isIndep hC S x)

lemma card_nbr_le_of_alpha_nonNbr {k : ℕ} (hC : C.CliqueFree 3)
    (hα : ∀ I : Finset V, IsIndep C I → I.card ≤ k + 1)
    {S : Finset V} {x : V} (y : V) :
    (nbr C (nonNbr C S x) y).card ≤ k := by
  have hind : IsIndep C (insert x (nbr C (nonNbr C S x) y)) := by
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab.ne rfl
    · rw [mem_nbr, mem_nonNbr] at hb
      exact hb.1.2.2 hab
    · rw [mem_nbr, mem_nonNbr] at ha
      exact ha.1.2.2 hab.symm
    · exact nbr_isIndep hC (nonNbr C S x) y a ha b hb hab
  have hnotmem : x ∉ nbr C (nonNbr C S x) y := by
    intro hm
    rw [mem_nbr, mem_nonNbr] at hm
    exact hm.1.2.1 rfl
  have hcard := hα _ hind
  rw [card_insert_of_notMem hnotmem] at hcard
  omega

end Helpers

/- Section 1: Embedding lemmas into `templateGᶜ` and `alpha(C) ≤ 5`. -/
section AlphaBounds

variable {C : SimpleGraph V} [DecidableRel C.Adj]

omit [DecidableRel C.Adj] in
lemma embed_of_indep8 {I : Finset V} (hI : IsIndep C I) (hcard : I.card = 8) :
    templateG ⊑ Cᶜ := by
  obtain ⟨f, hf_inj, hf_mem, _⟩ := exists_fin_bij hcard
  exact copy_of_embed f hf_inj (fun i j hij => (hI (f i) (hf_mem i) (f j) (hf_mem j) hij).elim)

lemma embed_of_indep7_deg_le4 {I : Finset V} (hI : IsIndep C I) (hcard : I.card = 7)
    {x : V} (hx : x ∉ I) (hdeg : (nbr C I x).card ≤ 4) :
    templateG ⊑ Cᶜ := by
  obtain ⟨S, hsubS, hSI, hScard⟩ :=
    exists_superset_card (nbr_subset (C := C) (S := I) (x := x)) hdeg (by omega)
  have hTcard : (I \ S).card = 3 := by
    rw [card_sdiff_sub hSI, hcard, hScard]
  obtain ⟨fS, hfS_inj, hfS_mem, _⟩ := exists_fin_bij hScard
  obtain ⟨fT, hfT_inj, hfT_mem, _⟩ := exists_fin_bij hTcard
  have hST : ∀ a b, fS a ≠ fT b := fun a b h => (mem_sdiff.mp (hfT_mem b)).2 (h ▸ hfS_mem a)
  have hxS : ∀ a, x ≠ fS a := fun a h => hx (hSI (h ▸ hfS_mem a))
  have hxT : ∀ b, x ≠ fT b := fun b h => hx (sdiff_subset (h ▸ hfT_mem b))
  have hmemS : ∀ a, fS a ∈ I := fun a => hSI (hfS_mem a)
  have hmemT : ∀ b, fT b ∈ I := fun b => sdiff_subset (hfT_mem b)
  have hnot_xT : ∀ b, ¬ C.Adj x (fT b) := fun b hxb =>
    (mem_sdiff.mp (hfT_mem b)).2 (hsubS (mem_nbr.mpr ⟨hmemT b, hxb⟩))
  have hnd : ([fT 0, fT 1, fS 0, fS 1, x, fS 2, fS 3, fT 2] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨fun h => by have := hfT_inj h; omega, (hST 0 0).symm, (hST 1 0).symm, (hxT 0).symm,
      (hST 2 0).symm, (hST 3 0).symm, fun h => by have := hfT_inj h; omega⟩,
      ⟨(hST 0 1).symm, (hST 1 1).symm, (hxT 1).symm, (hST 2 1).symm, (hST 3 1).symm,
        fun h => by have := hfT_inj h; omega⟩,
      ⟨fun h => by have := hfS_inj h; omega, (hxS 0).symm, fun h => by have := hfS_inj h; omega,
        fun h => by have := hfS_inj h; omega, hST 0 2⟩,
      ⟨(hxS 1).symm, fun h => by have := hfS_inj h; omega, fun h => by have := hfS_inj h; omega, hST 1 2⟩,
      ⟨hxS 2, hxS 3, hxT 2⟩,
      ⟨fun h => by have := hfS_inj h; omega, hST 2 2⟩, hST 3 2, by simp⟩
  refine copy_of_mk8 hnd ?_ ?_ (hI _ (hmemT 1) _ (hmemS 0)) (fun h => hnot_xT 1 h.symm)
    (hI _ (hmemT 1) _ (hmemS 3)) (hI _ (hmemS 0) _ (hmemS 3))
    (hI _ (hmemS 1) _ (hmemS 2)) (hI _ (hmemS 1) _ (hmemS 3))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h <;> rw [h]
    · exact hI _ (hmemT 0) _ (hmemT 1)
    · exact hI _ (hmemT 0) _ (hmemS 0)
    · exact hI _ (hmemT 0) _ (hmemS 1)
    · exact fun h' => hnot_xT 0 h'.symm
    · exact hI _ (hmemT 0) _ (hmemS 2)
    · exact hI _ (hmemT 0) _ (hmemS 3)
    · exact hI _ (hmemT 0) _ (hmemT 2)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h <;> rw [h]
    · exact hI _ (hmemT 2) _ (hmemT 1)
    · exact hI _ (hmemT 2) _ (hmemS 0)
    · exact hI _ (hmemT 2) _ (hmemS 1)
    · exact fun h' => hnot_xT 2 h'.symm
    · exact hI _ (hmemT 2) _ (hmemS 2)
    · exact hI _ (hmemT 2) _ (hmemS 3)

lemma alpha_le_six (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ)) :
    ∀ I : Finset V, IsIndep C I → I.card ≤ 6 := by
  intro I hI
  suffices ∀ J : Finset V, IsIndep C J → J.card ≠ 7 by
    have := indep_le_of_not_indep this hI
    omega
  intro J hJ hJcard
  let R : Finset V := univ \ J
  have hRcard : R.card = 8 := by
    rw [card_sdiff_sub (subset_univ J), card_univ, Fintype.card_fin, hJcard]
  by_cases hex : ∃ x ∈ R, (nbr C J x).card ≤ 4
  · obtain ⟨x, hxR, hdeg⟩ := hex
    exact hno (embed_of_indep7_deg_le4 hJ hJcard (mem_sdiff.mp hxR).2 hdeg)
  · push Not at hex
    have hRind : IsIndep C R := by
      intro x hx y hy
      have hx5 := hex x hx
      have hy5 := hex y hy
      exact not_adj_of_card_nbr_gt hC (S := J) (by omega)
    exact hno (embed_of_indep8 hRind hRcard)

lemma embed_of_indep6_nonadj {I : Finset V} (hI : IsIndep C I) (hcard : I.card = 6)
    {x y : V} (hx : x ∉ I) (hy : y ∉ I) (hxy_ne : x ≠ y) (hxy : ¬ C.Adj x y)
    (hdy : (nbr C I y).card ≤ 3) (hdu : (nbr C I x ∪ nbr C I y).card ≤ 4) :
    templateG ⊑ Cᶜ := by
  have hunI : nbr C I x ∪ nbr C I y ⊆ I := union_subset nbr_subset nbr_subset
  obtain ⟨W, hunW, hWI, hWcard⟩ := exists_superset_card hunI hdu (by omega)
  obtain ⟨U, hyU, hUW, hUcard⟩ := exists_superset_card (subset_union_right.trans hunW) hdy (by omega)
  have hWUcard : (W \ U).card = 1 := by rw [card_sdiff_sub hUW, hWcard, hUcard]
  have hIWcard : (I \ W).card = 2 := by rw [card_sdiff_sub hWI, hcard, hWcard]
  obtain ⟨w, hwEq⟩ := card_eq_one.mp hWUcard
  have hw_mem : w ∈ W \ U := hwEq ▸ mem_singleton_self w
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hUeq⟩ := card_eq_three.mp hUcard
  obtain ⟨t0, t1, ht01, hTeq⟩ := card_eq_two.mp hIWcard
  have hu0U : u0 ∈ U := hUeq ▸ by simp
  have hu1U : u1 ∈ U := hUeq ▸ by simp
  have hu2U : u2 ∈ U := hUeq ▸ by simp
  have ht0T : t0 ∈ I \ W := hTeq ▸ by simp
  have ht1T : t1 ∈ I \ W := hTeq ▸ by simp
  have hu0I : u0 ∈ I := hWI (hUW hu0U)
  have hu1I : u1 ∈ I := hWI (hUW hu1U)
  have hu2I : u2 ∈ I := hWI (hUW hu2U)
  have hwI : w ∈ I := hWI (mem_sdiff.mp hw_mem).1
  have ht0I : t0 ∈ I := (mem_sdiff.mp ht0T).1
  have ht1I : t1 ∈ I := (mem_sdiff.mp ht1T).1
  have hWT : ∀ a ∈ W, ∀ b ∈ I \ W, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
  have hwU : ∀ a ∈ U, a ≠ w := fun a ha h => (mem_sdiff.mp hw_mem).2 (h ▸ ha)
  have hxI : ∀ z ∈ I, x ≠ z := fun z hz h => hx (h ▸ hz)
  have hyI : ∀ z ∈ I, y ≠ z := fun z hz h => hy (h ▸ hz)
  have hnd : ([t0, u0, u1, y, u2, x, w, t1] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨(hWT _ (hUW hu0U) _ ht0T).symm, (hWT _ (hUW hu1U) _ ht0T).symm, (hyI _ ht0I).symm,
      (hWT _ (hUW hu2U) _ ht0T).symm, (hxI _ ht0I).symm, (hWT _ (mem_sdiff.mp hw_mem).1 _ ht0T).symm, ht01⟩,
      ⟨hu01, (hyI _ hu0I).symm, hu02, (hxI _ hu0I).symm, hwU _ hu0U, hWT _ (hUW hu0U) _ ht1T⟩,
      ⟨(hyI _ hu1I).symm, hu12, (hxI _ hu1I).symm, hwU _ hu1U, hWT _ (hUW hu1U) _ ht1T⟩,
      ⟨hyI _ hu2I, hxy_ne.symm, hyI _ hwI, hyI _ ht1I⟩,
      ⟨(hxI _ hu2I).symm, hwU _ hu2U, hWT _ (hUW hu2U) _ ht1T⟩,
      ⟨hxI _ hwI, hxI _ ht1I⟩,
      hWT _ (mem_sdiff.mp hw_mem).1 _ ht1T, by simp⟩
  have hnot_xT : ∀ b ∈ I \ W, ¬ C.Adj x b := fun b hb h =>
    (mem_sdiff.mp hb).2 (hunW (mem_union_left _ (mem_nbr.mpr ⟨(mem_sdiff.mp hb).1, h⟩)))
  have hnot_yT : ∀ b ∈ I \ W, ¬ C.Adj y b := fun b hb h =>
    (mem_sdiff.mp hb).2 (hunW (mem_union_right _ (mem_nbr.mpr ⟨(mem_sdiff.mp hb).1, h⟩)))
  have hnot_yw : ¬ C.Adj y w := fun h => (mem_sdiff.mp hw_mem).2 (hyU (mem_nbr.mpr ⟨hwI, h⟩))
  refine copy_of_mk8 hnd ?_ ?_ (hI _ hu0I _ hu1I) (hI _ hu0I _ hu2I) (hI _ hu0I _ hwI)
    (hI _ hu1I _ hwI) (fun h => hxy h.symm) hnot_yw
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h | h <;> rw [h]
    · exact hI _ ht0I _ hu0I
    · exact hI _ ht0I _ hu1I
    · exact fun h' => hnot_yT t0 ht0T h'.symm
    · exact hI _ ht0I _ hu2I
    · exact fun h' => hnot_xT t0 ht0T h'.symm
    · exact hI _ ht0I _ hwI
    · exact hI _ ht0I _ ht1I
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h]
    · exact hI _ ht1I _ hu0I
    · exact hI _ ht1I _ hu1I
    · exact fun h' => hnot_yT t1 ht1T h'.symm
    · exact hI _ ht1I _ hu2I
    · exact fun h' => hnot_xT t1 ht1T h'.symm
    · exact hI _ ht1I _ hwI

lemma embed_of_indep6_adj (hC : C.CliqueFree 3) {I : Finset V} (hI : IsIndep C I) (hcard : I.card = 6)
    {x y : V} (hx : x ∉ I) (hy : y ∉ I) (hxy : C.Adj x y)
    (hdx : (nbr C I x).card ≤ 3) (hdy : (nbr C I y).card ≤ 3)
    (hsum : (nbr C I x).card + (nbr C I y).card ≤ 4) :
    templateG ⊑ Cᶜ := by
  have hdisj : Disjoint (nbr C I x) (nbr C I y) := disjoint_nbr_of_adj hC I hxy
  have hdu : (nbr C I x ∪ nbr C I y).card ≤ 4 := by
    rw [card_union_of_disjoint hdisj]; exact hsum
  have hunI : nbr C I x ∪ nbr C I y ⊆ I := union_subset nbr_subset nbr_subset
  obtain ⟨W, hunW, hWI, hWcard⟩ := exists_superset_card hunI hdu (by omega)
  have hxW : nbr C I x ⊆ W := subset_union_left.trans hunW
  have hyW : nbr C I y ⊆ W := subset_union_right.trans hunW
  have hex_p3_p1 : ∃ p3 p1 : V, p3 ∈ W ∧ p1 ∈ W ∧ p3 ≠ p1 ∧ p3 ∉ nbr C I y ∧ p1 ∉ nbr C I x := by
    by_cases hne : (nbr C I x).Nonempty
    · obtain ⟨p3, hp3x⟩ := hne
      have hp3W : p3 ∈ W := hxW hp3x
      have hp3ny : p3 ∉ nbr C I y := Finset.disjoint_left.mp hdisj hp3x
      have hpos : 0 < (W \ nbr C I x).card := by rw [card_sdiff_sub hxW, hWcard]; omega
      obtain ⟨p1, hp1⟩ := card_pos.mp hpos
      rw [mem_sdiff] at hp1
      exact ⟨p3, p1, hp3W, hp1.1, fun h => hp1.2 (h ▸ hp3x), hp3ny, hp1.2⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      have hpos3 : 0 < (W \ nbr C I y).card := by rw [card_sdiff_sub hyW, hWcard]; omega
      obtain ⟨p3, hp3⟩ := card_pos.mp hpos3
      rw [mem_sdiff] at hp3
      have hpos1 : 0 < (W.erase p3).card := by rw [card_erase_of_mem hp3.1, hWcard]; omega
      obtain ⟨p1, hp1⟩ := card_pos.mp hpos1
      rw [mem_erase] at hp1
      exact ⟨p3, p1, hp3.1, hp1.2, hp1.1.symm, hp3.2, by simp [hne]⟩
  obtain ⟨p3, p1, hp3W, hp1W, hp31, hp3ny, hp1nx⟩ := hex_p3_p1
  have hsub2 : ({p3, p1} : Finset V) ⊆ W := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hW2card : (W \ {p3, p1}).card = 2 := by
    rw [card_sdiff_sub hsub2, hWcard, card_insert_of_notMem (by simp [hp31]), card_singleton]
  have hIWcard : (I \ W).card = 2 := by rw [card_sdiff_sub hWI, hcard, hWcard]
  obtain ⟨p2, p6, hp26, hW2eq⟩ := card_eq_two.mp hW2card
  obtain ⟨p0, p7, hp07, hIWeq⟩ := card_eq_two.mp hIWcard
  have hp2_mem : p2 ∈ W \ {p3, p1} := hW2eq ▸ by simp
  have hp6_mem : p6 ∈ W \ {p3, p1} := hW2eq ▸ by simp
  have hp0_mem : p0 ∈ I \ W := hIWeq ▸ by simp
  have hp7_mem : p7 ∈ I \ W := hIWeq ▸ by simp
  have hp1I : p1 ∈ I := hWI hp1W
  have hp3I : p3 ∈ I := hWI hp3W
  have hp2I : p2 ∈ I := hWI (mem_sdiff.mp hp2_mem).1
  have hp6I : p6 ∈ I := hWI (mem_sdiff.mp hp6_mem).1
  have hp0I : p0 ∈ I := (mem_sdiff.mp hp0_mem).1
  have hp7I : p7 ∈ I := (mem_sdiff.mp hp7_mem).1
  have hWT : ∀ a ∈ W, ∀ b ∈ I \ W, a ≠ b := fun a ha b hb h => (mem_sdiff.mp hb).2 (h ▸ ha)
  have hp2ne : p2 ≠ p3 ∧ p2 ≠ p1 := by
    have h := (mem_sdiff.mp hp2_mem).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  have hp6ne : p6 ≠ p3 ∧ p6 ≠ p1 := by
    have h := (mem_sdiff.mp hp6_mem).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  have hxI : ∀ z ∈ I, x ≠ z := fun z hz h => hx (h ▸ hz)
  have hyI : ∀ z ∈ I, y ≠ z := fun z hz h => hy (h ▸ hz)
  have hnd : ([p0, p1, p2, p3, x, y, p6, p7] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨(hWT _ hp1W _ hp0_mem).symm, (hWT _ (mem_sdiff.mp hp2_mem).1 _ hp0_mem).symm,
      (hWT _ hp3W _ hp0_mem).symm, (hxI _ hp0I).symm, (hyI _ hp0I).symm,
      (hWT _ (mem_sdiff.mp hp6_mem).1 _ hp0_mem).symm, hp07⟩,
      ⟨hp2ne.2.symm, hp31.symm, (hxI _ hp1I).symm, (hyI _ hp1I).symm, hp6ne.2.symm, hWT _ hp1W _ hp7_mem⟩,
      ⟨hp2ne.1, (hxI _ hp2I).symm, (hyI _ hp2I).symm, hp26, hWT _ (mem_sdiff.mp hp2_mem).1 _ hp7_mem⟩,
      ⟨(hxI _ hp3I).symm, (hyI _ hp3I).symm, hp6ne.1.symm, hWT _ hp3W _ hp7_mem⟩,
      ⟨hxy.ne, hxI _ hp6I, hxI _ hp7I⟩,
      ⟨hyI _ hp6I, hyI _ hp7I⟩,
      hWT _ (mem_sdiff.mp hp6_mem).1 _ hp7_mem, by simp⟩
  have hnot_xT : ∀ b ∈ I \ W, ¬ C.Adj x b := fun b hb h =>
    (mem_sdiff.mp hb).2 (hxW (mem_nbr.mpr ⟨(mem_sdiff.mp hb).1, h⟩))
  have hnot_yT : ∀ b ∈ I \ W, ¬ C.Adj y b := fun b hb h =>
    (mem_sdiff.mp hb).2 (hyW (mem_nbr.mpr ⟨(mem_sdiff.mp hb).1, h⟩))
  have hnot_p1x : ¬ C.Adj p1 x := fun h => hp1nx (mem_nbr.mpr ⟨hp1I, h.symm⟩)
  have hnot_p3y : ¬ C.Adj p3 y := fun h => hp3ny (mem_nbr.mpr ⟨hp3I, h.symm⟩)
  refine copy_of_mk8 hnd ?_ ?_ (hI _ hp1I _ hp2I) hnot_p1x (hI _ hp1I _ hp6I)
    (hI _ hp2I _ hp6I) hnot_p3y (hI _ hp3I _ hp6I)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h | h <;> rw [h]
    · exact hI _ hp0I _ hp1I
    · exact hI _ hp0I _ hp2I
    · exact hI _ hp0I _ hp3I
    · exact fun h' => hnot_xT p0 hp0_mem h'.symm
    · exact fun h' => hnot_yT p0 hp0_mem h'.symm
    · exact hI _ hp0I _ hp6I
    · exact hI _ hp0I _ hp7I
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h]
    · exact hI _ hp7I _ hp1I
    · exact hI _ hp7I _ hp2I
    · exact hI _ hp7I _ hp3I
    · exact fun h' => hnot_xT p7 hp7_mem h'.symm
    · exact fun h' => hnot_yT p7 hp7_mem h'.symm
    · exact hI _ hp7I _ hp6I

lemma alpha_le_five (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ)) :
    ∀ I : Finset V, IsIndep C I → I.card ≤ 5 := by
  have hα6 := alpha_le_six hC hno
  intro I hI
  suffices ∀ J : Finset V, IsIndep C J → J.card ≠ 6 by
    have := indep_le_of_not_indep this hI
    omega
  intro J hJ hJcard
  let R : Finset V := univ \ J
  have hRcard : R.card = 9 := by
    rw [card_sdiff_sub (subset_univ J), card_univ, Fintype.card_fin, hJcard]
  have hdeg_pos : ∀ x ∈ R, 1 ≤ (nbr C J x).card := by
    intro x hx
    by_contra h0
    have hempty : nbr C J x = ∅ := card_eq_zero.mp (by omega)
    have hxJ : x ∉ J := (mem_sdiff.mp hx).2
    have hind7 : IsIndep C (insert x J) := by
      intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab.ne rfl
      · exact Finset.notMem_empty b (hempty ▸ mem_nbr.mpr ⟨hb, hab⟩)
      · exact Finset.notMem_empty a (hempty ▸ mem_nbr.mpr ⟨ha, hab.symm⟩)
      · exact hJ a ha b hb hab
    have hle := hα6 (insert x J) hind7
    rw [card_insert_of_notMem hxJ, hJcard] at hle
    omega
  have hpair_le4 : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (nbr C J x).card ≤ 3 → (nbr C J y).card ≤ 3 →
      4 < (nbr C J x).card + (nbr C J y).card := by
    intro x hx y hy hxy_ne hdx hdy
    by_contra hle
    push Not at hle
    have hxJ : x ∉ J := (mem_sdiff.mp hx).2
    have hyJ : y ∉ J := (mem_sdiff.mp hy).2
    by_cases hadj : C.Adj x y
    · exact hno (embed_of_indep6_adj hC hJ hJcard hxJ hyJ hadj hdx hdy hle)
    · have hdu : (nbr C J x ∪ nbr C J y).card ≤ 4 := (card_union_le _ _).trans hle
      exact hno (embed_of_indep6_nonadj hJ hJcard hxJ hyJ hxy_ne hadj hdy hdu)
  have hno_deg1 : ∀ x ∈ R, (nbr C J x).card ≠ 1 := by
    intro x hx hdx1
    have hge4 : ∀ y ∈ R.erase x, 4 ≤ (nbr C J y).card := by
      intro y hy
      rw [mem_erase] at hy
      by_contra hlt
      have := hpair_le4 x hx y hy.2 hy.1.symm (by omega) (by omega)
      omega
    have hind8 : IsIndep C (R.erase x) := by
      intro a ha b hb
      have ha4 := hge4 a ha
      have hb4 := hge4 b hb
      exact not_adj_of_card_nbr_gt hC (S := J) (by omega)
    have hc8 : (R.erase x).card = 8 := by rw [card_erase_of_mem hx, hRcard]
    exact hno (embed_of_indep8 hind8 hc8)
  let A := R.filter (fun x => 4 ≤ (nbr C J x).card)
  let B := R.filter (fun x => (nbr C J x).card = 3)
  let D := R.filter (fun x => (nbr C J x).card = 2)
  have hAind : IsIndep C A := by
    intro a ha b hb
    have ha4 : 4 ≤ (nbr C J a).card := (mem_filter.mp ha).2
    have hb4 : 4 ≤ (nbr C J b).card := (mem_filter.mp hb).2
    exact not_adj_of_card_nbr_gt hC (S := J) (by omega)
  have hA_le6 : A.card ≤ 6 := hα6 A hAind
  have hAB_noadj : ∀ a ∈ A, ∀ b ∈ B, ¬ C.Adj a b := by
    intro a ha b hb
    have ha4 : 4 ≤ (nbr C J a).card := (mem_filter.mp ha).2
    have hb3 : (nbr C J b).card = 3 := (mem_filter.mp hb).2
    exact not_adj_of_card_nbr_gt hC (S := J) (by omega)
  have hABD : A.card + B.card + D.card = 9 := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; omega
    have hdisjABD : Disjoint (A ∪ B) D := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [mem_union] at hx1
      have h2 := (mem_filter.mp hx2).2
      rcases hx1 with h1 | h1
      · have := (mem_filter.mp h1).2; omega
      · have := (mem_filter.mp h1).2; omega
    have hun : A ∪ B ∪ D = R := by
      ext x
      simp only [A, B, D, mem_union, mem_filter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have h1 := hdeg_pos x hx
        have hne1 := hno_deg1 x hx
        by_cases h4 : 4 ≤ (nbr C J x).card
        · exact Or.inl (Or.inl ⟨hx, h4⟩)
        · by_cases h3 : (nbr C J x).card = 3
          · exact Or.inl (Or.inr ⟨hx, h3⟩)
          · exact Or.inr ⟨hx, by omega⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisjABD, card_union_of_disjoint hdisjAB, hRcard] at hc
    exact hc
  have hD_le1 : D.card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hxD, y, hyD, hxy⟩ := one_lt_card.mp (by omega : 1 < D.card)
    have hx := mem_filter.mp hxD
    have hy := mem_filter.mp hyD
    have := hpair_le4 x hx.1 y hy.1 hxy (by omega) (by omega)
    omega
  have hD_zero : D.card = 0 := by
    by_contra hnz
    have hD1 : D.card = 1 := by omega
    obtain ⟨d, hdEq⟩ := card_eq_one.mp hD1
    have hdD : d ∈ D := hdEq ▸ mem_singleton_self d
    have hdR : d ∈ R := (mem_filter.mp hdD).1
    have hd2 : (nbr C J d).card = 2 := (mem_filter.mp hdD).2
    have hdisj_dB : ∀ b ∈ B, Disjoint (nbr C J d) (nbr C J b) := by
      intro b hbB
      have hbR : b ∈ R := (mem_filter.mp hbB).1
      have hb3 : (nbr C J b).card = 3 := (mem_filter.mp hbB).2
      have hne : d ≠ b := fun h => by rw [← h] at hb3; omega
      by_cases hadj : C.Adj d b
      · exact disjoint_nbr_of_adj hC J hadj
      · rw [Finset.disjoint_left]
        intro z hzd hzb
        have hint : 1 ≤ (nbr C J d ∩ nbr C J b).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzd, hzb⟩⟩
        have hun4 : (nbr C J d ∪ nbr C J b).card ≤ 4 := by
          have := card_union_add_card_inter (nbr C J d) (nbr C J b)
          omega
        exact hno (embed_of_indep6_nonadj hJ hJcard (mem_sdiff.mp hdR).2 (mem_sdiff.mp hbR).2
          hne hadj (by omega) hun4)
    have hB_le1 : B.card ≤ 1 := by
      by_contra hgt
      obtain ⟨b1, hb1B, b2, hb2B, hne⟩ := one_lt_card.mp (by omega : 1 < B.card)
      have hb1R : b1 ∈ R := (mem_filter.mp hb1B).1
      have hb2R : b2 ∈ R := (mem_filter.mp hb2B).1
      have hb1c : (nbr C J b1).card = 3 := (mem_filter.mp hb1B).2
      have hb2c : (nbr C J b2).card = 3 := (mem_filter.mp hb2B).2
      have hsub1 : nbr C J b1 ⊆ J \ nbr C J d := fun z hz =>
        mem_sdiff.mpr ⟨nbr_subset hz, fun hzd => Finset.disjoint_left.mp (hdisj_dB b1 hb1B) hzd hz⟩
      have hsub2 : nbr C J b2 ⊆ J \ nbr C J d := fun z hz =>
        mem_sdiff.mpr ⟨nbr_subset hz, fun hzd => Finset.disjoint_left.mp (hdisj_dB b2 hb2B) hzd hz⟩
      have hJdc : (J \ nbr C J d).card = 4 := by rw [card_sdiff_sub nbr_subset, hJcard, hd2]
      have hun_le4 : (nbr C J b1 ∪ nbr C J b2).card ≤ 4 :=
        (card_le_card (union_subset hsub1 hsub2)).trans (le_of_eq hJdc)
      have hnot_adj : ¬ C.Adj b1 b2 := by
        intro hadj
        have hc6 : (nbr C J b1 ∪ nbr C J b2).card = 6 := by
          rw [card_union_of_disjoint (disjoint_nbr_of_adj hC J hadj), hb1c, hb2c]
        omega
      exact hno (embed_of_indep6_nonadj hJ hJcard (mem_sdiff.mp hb1R).2 (mem_sdiff.mp hb2R).2
        hne hnot_adj (by omega) hun_le4)
    omega
  have hB_inter : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → (nbr C J b1 ∩ nbr C J b2).card ≤ 1 := by
    intro b1 hb1 b2 hb2 hne
    have hb1R : b1 ∈ R := (mem_filter.mp hb1).1
    have hb2R : b2 ∈ R := (mem_filter.mp hb2).1
    have hb1c : (nbr C J b1).card = 3 := (mem_filter.mp hb1).2
    have hb2c : (nbr C J b2).card = 3 := (mem_filter.mp hb2).2
    by_cases hadj : C.Adj b1 b2
    · have : nbr C J b1 ∩ nbr C J b2 = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (disjoint_nbr_of_adj hC J hadj)
      simp [this]
    · by_contra hgt
      have hun_le4 : (nbr C J b1 ∪ nbr C J b2).card ≤ 4 := by
        have := card_union_add_card_inter (nbr C J b1) (nbr C J b2)
        omega
      exact hno (embed_of_indep6_nonadj hJ hJcard (mem_sdiff.mp hb1R).2 (mem_sdiff.mp hb2R).2
        hne hadj (by omega) hun_le4)
  have hdegB_le2 : ∀ u ∈ J, (nbr C B u).card ≤ 2 := by
    intro u huJ
    let Bu := nbr C B u
    have hdisj : Set.PairwiseDisjoint (↑Bu : Set V) (fun b => (nbr C J b).erase u) := by
      intro b1 hb1 b2 hb2 hne
      change Disjoint ((nbr C J b1).erase u) ((nbr C J b2).erase u)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_erase] at hz1 hz2
      rw [mem_coe, mem_nbr] at hb1 hb2
      have hu1 : u ∈ nbr C J b1 := mem_nbr.mpr ⟨huJ, hb1.2.symm⟩
      have hu2 : u ∈ nbr C J b2 := mem_nbr.mpr ⟨huJ, hb2.2.symm⟩
      have hsub : ({u, z} : Finset V) ⊆ nbr C J b1 ∩ nbr C J b2 := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hu1, hu2⟩
        · exact mem_inter.mpr ⟨hz1.2, hz2.2⟩
      have h2 : ({u, z} : Finset V).card = 2 := by
        rw [card_insert_of_notMem (by simp [hz1.1.symm]), card_singleton]
      have hle := hB_inter b1 hb1.1 b2 hb2.1 hne
      have hge := card_le_card hsub
      omega
    have hsub : Bu.biUnion (fun b => (nbr C J b).erase u) ⊆ J.erase u := by
      intro z hz
      rw [mem_biUnion] at hz
      obtain ⟨b, _, hzb⟩ := hz
      rw [mem_erase] at hzb ⊢
      exact ⟨hzb.1, nbr_subset hzb.2⟩
    have hcard_u : (Bu.biUnion (fun b => (nbr C J b).erase u)).card = 2 * Bu.card := by
      rw [card_biUnion hdisj]
      have hsum2 : ∑ b ∈ Bu, ((nbr C J b).erase u).card = ∑ _b ∈ Bu, 2 := by
        refine sum_congr rfl fun b hb => ?_
        rw [mem_nbr] at hb
        have hu_mem : u ∈ nbr C J b := mem_nbr.mpr ⟨huJ, hb.2.symm⟩
        have hb3 : (nbr C J b).card = 3 := (mem_filter.mp hb.1).2
        rw [card_erase_of_mem hu_mem, hb3]
      rw [hsum2, sum_const, smul_eq_mul, mul_comm]
    have hle : (Bu.biUnion (fun b => (nbr C J b).erase u)).card ≤ (J.erase u).card :=
      card_le_card hsub
    rw [hcard_u, card_erase_of_mem huJ, hJcard] at hle
    dsimp only [Bu] at hle
    omega
  have hB_le4 : B.card ≤ 4 := by
    have hsum1 : ∑ b ∈ B, (nbr C J b).card = 3 * B.card := by
      have : ∑ b ∈ B, (nbr C J b).card = ∑ _b ∈ B, 3 :=
        sum_congr rfl fun b hb => (mem_filter.mp hb).2
      rw [this, sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ u ∈ J, (nbr C B u).card ≤ 12 := by
      have hle : ∑ u ∈ J, (nbr C B u).card ≤ ∑ _u ∈ J, 2 :=
        sum_le_sum fun u hu => hdegB_le2 u hu
      rw [sum_const, hJcard, smul_eq_mul] at hle
      exact hle
    have hcomm := sum_nbr_comm (C := C) B J
    omega
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; omega
  by_cases hA6 : A.card = 6
  · have hBpos : 0 < B.card := by omega
    obtain ⟨b, hbB⟩ := card_pos.mp hBpos
    have hbA : b ∉ A := fun hbA => Finset.disjoint_left.mp hdisjAB hbA hbB
    have hind7 : IsIndep C (insert b A) := by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy.ne rfl
      · exact hAB_noadj y hy x hbB hxy.symm
      · exact hAB_noadj x hx y hbB hxy
      · exact hAind x hx y hy hxy
    have hle := hα6 (insert b A) hind7
    rw [card_insert_of_notMem hbA, hA6] at hle
    omega
  · have hA5 : A.card = 5 := by omega
    have hB4 : B.card = 4 := by omega
    obtain ⟨S3, hS3B, hS3c⟩ := exists_subset_card_eq (by omega : 3 ≤ B.card)
    obtain ⟨b1, b2, b3, h12, h13, h23, hS3eq⟩ := card_eq_three.mp hS3c
    have hb1B : b1 ∈ B := hS3B (hS3eq ▸ by simp)
    have hb2B : b2 ∈ B := hS3B (hS3eq ▸ by simp)
    have hb3B : b3 ∈ B := hS3B (hS3eq ▸ by simp)
    have hex_nonadj : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ C.Adj x y := by
      by_cases h1 : C.Adj b1 b2
      · by_cases h2 : C.Adj b1 b3
        · exact ⟨b2, hb2B, b3, hb3B, h23, fun h3 => no_triangle hC h1 h2 h3⟩
        · exact ⟨b1, hb1B, b3, hb3B, h13, h2⟩
      · exact ⟨b1, hb1B, b2, hb2B, h12, h1⟩
    obtain ⟨x, hxB, y, hyB, hxy_ne, hxy_na⟩ := hex_nonadj
    have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hdisjAB h hxB
    have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hdisjAB h hyB
    have hind7 : IsIndep C (insert x (insert y A)) := by
      intro p hp q hq hpq
      simp only [mem_insert] at hp hq
      rcases hp with rfl | rfl | hp <;> rcases hq with rfl | rfl | hq
      · exact hpq.ne rfl
      · exact hxy_na hpq
      · exact hAB_noadj q hq p hxB hpq.symm
      · exact hxy_na hpq.symm
      · exact hpq.ne rfl
      · exact hAB_noadj q hq p hyB hpq.symm
      · exact hAB_noadj p hp q hxB hpq
      · exact hAB_noadj p hp q hyB hpq
      · exact hAind p hp q hq hpq
    have hle := hα6 (insert x (insert y A)) hind7
    rw [card_insert_of_notMem (by simp [hxy_ne, hxA]), card_insert_of_notMem hyA, hA5] at hle
    omega

end AlphaBounds

/- Section 2: 6-vertex common non-neighborhood characterization (`Lemma C`) and `|P(v, u)| ≤ 6`. -/
section CommonNonNbr

variable {C : SimpleGraph V} [DecidableRel C.Adj]

omit [DecidableRel C.Adj] in
lemma embed_of_C5_aligned (hC : C.CliqueFree 3)
    {v u a0 a1 a2 a3 a4 z : V}
    (hdist : ([v, a3, z, a4, a0, a2, a1, u] : List V).Nodup)
    (hvu : ¬ C.Adj v u)
    (hv : ∀ w ∈ ([a0, a1, a2, a3, a4, z] : List V), ¬ C.Adj v w)
    (hu : ∀ w ∈ ([a0, a1, a2, a3, a4, z] : List V), ¬ C.Adj u w)
    (h01 : C.Adj a0 a1) (h12 : C.Adj a1 a2) (h23 : C.Adj a2 a3)
    (h34 : C.Adj a3 a4) (h40 : C.Adj a4 a0)
    (hz1 : ¬ C.Adj z a1) (hz3 : ¬ C.Adj z a3) :
    templateG ⊑ Cᶜ := by
  have h03 : ¬ C.Adj a3 a0 := fun h => no_triangle hC h40.symm h.symm h34.symm
  have h13 : ¬ C.Adj a3 a1 := fun h => no_triangle hC h12 h.symm h23
  have h24 : ¬ C.Adj a4 a2 := fun h => no_triangle hC h23 h.symm h34
  have h14 : ¬ C.Adj a4 a1 := fun h => no_triangle hC h01.symm h.symm h40.symm
  refine copy_of_mk8 hdist ?_ ?_ (fun h => hz3 h.symm) h03 h13 hz1 h24 h14
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h <;> rw [h] <;>
      first | exact hvu | exact hv _ (by simp)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h <;> rw [h] <;> exact hu _ (by simp)

lemma embed_of_C5 (hC : C.CliqueFree 3)
    {v u : V} (hvu_ne : v ≠ u) (hvu : ¬ C.Adj v u)
    {P : Finset V} (hPcard : P.card = 6)
    (hPv : ∀ w ∈ P, w ≠ v ∧ ¬ C.Adj v w)
    (hPu : ∀ w ∈ P, w ≠ u ∧ ¬ C.Adj u w)
    {a0 a1 a2 a3 a4 : V}
    (haP : a0 ∈ P ∧ a1 ∈ P ∧ a2 ∈ P ∧ a3 ∈ P ∧ a4 ∈ P)
    (hanodup : ([a0, a1, a2, a3, a4] : List V).Nodup)
    (h01 : C.Adj a0 a1) (h12 : C.Adj a1 a2) (h23 : C.Adj a2 a3)
    (h34 : C.Adj a3 a4) (h40 : C.Adj a4 a0) :
    templateG ⊑ Cᶜ := by
  let S5 : Finset V := {a0, a1, a2, a3, a4}
  have hS5sub : S5 ⊆ P := by
    intro w hw
    simp only [S5, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact haP.1
    · exact haP.2.1
    · exact haP.2.2.1
    · exact haP.2.2.2.1
    · exact haP.2.2.2.2
  have hS5card : S5.card = 5 := by
    have hto : S5 = ([a0, a1, a2, a3, a4] : List V).toFinset := by ext w; simp [S5]
    rw [hto, List.toFinset_card_of_nodup hanodup]
    rfl
  have hdiff_pos : 0 < (P \ S5).card := by
    rw [card_sdiff_sub hS5sub, hPcard, hS5card]; omega
  obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
  rw [mem_sdiff] at hz
  have hzP : z ∈ P := hz.1
  have hz_not : z ∉ ([a0, a1, a2, a3, a4] : List V) := by
    intro hm
    apply hz.2
    simp only [S5, mem_insert, mem_singleton]
    simpa using hm
  have hnodup_all : ∀ (b0 b1 b2 b3 b4 : V),
      ([b0, b1, b2, b3, b4] : List V).Perm [a0, a1, a2, a3, a4] →
      ([v, b3, z, b4, b0, b2, b1, u] : List V).Nodup := by
    intro b0 b1 b2 b3 b4 hperm
    have hbn : ([b0, b1, b2, b3, b4] : List V).Nodup := hperm.nodup_iff.mpr hanodup
    have hbP : ∀ w ∈ ([b0, b1, b2, b3, b4] : List V), w ∈ P := fun w hw => by
      have hw' := hperm.subset hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · exact haP.1
      · exact haP.2.1
      · exact haP.2.2.1
      · exact haP.2.2.2.1
      · exact haP.2.2.2.2
    have hzb : z ∉ ([b0, b1, b2, b3, b4] : List V) := fun hm => hz_not (hperm.subset hm)
    have hbase : ([v, u, z, b0, b1, b2, b3, b4] : List V).Nodup := by
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hzb, hbn⟩
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hvu_ne rfl
        · rcases List.mem_cons.mp hm with h | hm
          · exact (hPv z hzP).1 h.symm
          · exact (hPv v (hbP v hm)).1 rfl
      · intro hm
        rcases List.mem_cons.mp hm with h | hm
        · exact (hPu z hzP).1 h.symm
        · exact (hPu u (hbP u hm)).1 rfl
    have hperm8 : ([v, b3, z, b4, b0, b2, b1, u] : List V).Perm [v, u, z, b0, b1, b2, b3, b4] := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
    exact hperm8.nodup_iff.mpr hbase
  have hv_all : ∀ (b0 b1 b2 b3 b4 : V),
      ([b0, b1, b2, b3, b4] : List V).Perm [a0, a1, a2, a3, a4] →
      ∀ w ∈ ([b0, b1, b2, b3, b4, z] : List V), ¬ C.Adj v w := by
    intro b0 b1 b2 b3 b4 hperm w hw
    have hwP : w ∈ P := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [w, b1, b2, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, w, b2, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, w, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, b2, w, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, b2, b3, w]); simpa [S5] using this)
      · exact hzP
    exact (hPv w hwP).2
  have hu_all : ∀ (b0 b1 b2 b3 b4 : V),
      ([b0, b1, b2, b3, b4] : List V).Perm [a0, a1, a2, a3, a4] →
      ∀ w ∈ ([b0, b1, b2, b3, b4, z] : List V), ¬ C.Adj u w := by
    intro b0 b1 b2 b3 b4 hperm w hw
    have hwP : w ∈ P := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [w, b1, b2, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, w, b2, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, w, b3, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, b2, w, b4]); simpa [S5] using this)
      · exact hS5sub (by have := hperm.subset (by simp : w ∈ [b0, b1, b2, b3, w]); simpa [S5] using this)
      · exact hzP
    exact (hPu w hwP).2
  by_cases hz1 : C.Adj z a1
  · have hz0 : ¬ C.Adj z a0 := fun h => no_triangle hC hz1 h h01.symm
    have hz2 : ¬ C.Adj z a2 := fun h => no_triangle hC hz1 h h12
    have hperm : ([a4, a0, a1, a2, a3] : List V).Perm [a0, a1, a2, a3, a4] := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
    exact embed_of_C5_aligned hC (hnodup_all _ _ _ _ _ hperm) hvu
      (hv_all _ _ _ _ _ hperm) (hu_all _ _ _ _ _ hperm) h40 h01 h12 h23 h34 hz0 hz2
  · by_cases hz3 : C.Adj z a3
    · have hz2 : ¬ C.Adj z a2 := fun h => no_triangle hC hz3 h h23.symm
      have hz4 : ¬ C.Adj z a4 := fun h => no_triangle hC hz3 h h34
      have hperm : ([a1, a2, a3, a4, a0] : List V).Perm [a0, a1, a2, a3, a4] := by
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
      exact embed_of_C5_aligned hC (hnodup_all _ _ _ _ _ hperm) hvu
        (hv_all _ _ _ _ _ hperm) (hu_all _ _ _ _ _ hperm) h12 h23 h34 h40 h01 hz2 hz4
    · exact embed_of_C5_aligned hC (hnodup_all _ _ _ _ _ (List.Perm.refl [a0, a1, a2, a3, a4])) hvu
        (hv_all _ _ _ _ _ (List.Perm.refl [a0, a1, a2, a3, a4]))
        (hu_all _ _ _ _ _ (List.Perm.refl [a0, a1, a2, a3, a4]))
        h01 h12 h23 h34 h40 hz1 hz3

omit [DecidableRel C.Adj] in
lemma embed_of_bip33_disjoint
    {v u a1 a2 a3 b1 b2 b3 : V}
    (hdist : ([v, a1, a3, b2, b1, b3, a2, u] : List V).Nodup)
    (hvu : ¬ C.Adj v u)
    (hv : ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj v w)
    (hu : ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj u w)
    (hA : IsIndep C {a1, a2, a3}) (hB : IsIndep C {b1, b2, b3})
    (h11 : ¬ C.Adj a1 b1) (h22 : ¬ C.Adj a2 b2) :
    templateG ⊑ Cᶜ := by
  refine copy_of_mk8 hdist ?_ ?_ (hA a1 (by simp) a3 (by simp)) h11
    (hA a1 (by simp) a2 (by simp)) (hA a3 (by simp) a2 (by simp))
    (hB b2 (by simp) b3 (by simp)) (fun h => h22 h.symm)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h <;> rw [h] <;>
      first | exact hvu | exact hv _ (by simp)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h <;> rw [h] <;> exact hu _ (by simp)

omit [DecidableRel C.Adj] in
lemma embed_of_bip33_shared
    {v u a1 a2 a3 b1 b2 b3 : V}
    (hdist : ([v, b1, b2, a2, b3, a3, a1, u] : List V).Nodup)
    (hvu : ¬ C.Adj v u)
    (hv : ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj v w)
    (hu : ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj u w)
    (hA : IsIndep C {a1, a2, a3}) (hB : IsIndep C {b1, b2, b3})
    (h11 : ¬ C.Adj a1 b1) (h12 : ¬ C.Adj a1 b2) :
    templateG ⊑ Cᶜ := by
  refine copy_of_mk8 hdist ?_ ?_ (hB b1 (by simp) b2 (by simp))
    (hB b1 (by simp) b3 (by simp)) (fun h => h11 h.symm) (fun h => h12 h.symm)
    (hA a2 (by simp) a3 (by simp)) (hA a2 (by simp) a1 (by simp))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h <;> rw [h] <;>
      first | exact hvu | exact hv _ (by simp)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h <;> rw [h] <;> exact hu _ (by simp)

/-- Any subset `Q` of size ≤ 6 with max degree ≤ 2, triangle-free, and no 5-cycle is bipartite. -/
lemma bipartite_of_maxDeg_le2 (hC : C.CliqueFree 3) :
    ∀ n : ℕ, ∀ Q : Finset V, Q.card = n → n ≤ 6 →
      (∀ x ∈ Q, (nbr C Q x).card ≤ 2) →
      (∀ a0 a1 a2 a3 a4 : V, a0 ∈ Q → a1 ∈ Q → a2 ∈ Q → a3 ∈ Q → a4 ∈ Q →
        ([a0, a1, a2, a3, a4] : List V).Nodup →
        C.Adj a0 a1 → C.Adj a1 a2 → C.Adj a2 a3 → C.Adj a3 a4 → C.Adj a4 a0 → False) →
      ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Q ∧ IsIndep C A ∧ IsIndep C B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hQcard hn6 hdeg2 hnoC5
    by_cases hQ0 : n = 0
    · subst hQ0
      have hQe : Q = ∅ := card_eq_zero.mp hQcard
      exact ⟨∅, ∅, disjoint_empty_left ∅, by simp [hQe], fun _ h => (notMem_empty _ h).elim,
        fun _ h => (notMem_empty _ h).elim⟩
    by_cases hex1 : ∃ x ∈ Q, (nbr C Q x).card ≤ 1
    · obtain ⟨x, hxQ, hdx1⟩ := hex1
      have hcard' : (Q.erase x).card = n - 1 := by rw [card_erase_of_mem hxQ, hQcard]
      obtain ⟨A, B, hdisj, hun, hA, hB⟩ := ih (n - 1) (by omega) (Q.erase x) hcard' (by omega)
        (fun y hy => (card_le_card (nbr_mono (erase_subset x Q))).trans (hdeg2 y (mem_of_mem_erase hy)))
        (fun a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 hnd =>
          hnoC5 a0 a1 a2 a3 a4 (mem_of_mem_erase h0) (mem_of_mem_erase h1) (mem_of_mem_erase h2)
            (mem_of_mem_erase h3) (mem_of_mem_erase h4) hnd)
      have hxA : x ∉ A := fun h => (notMem_erase x Q) (hun ▸ mem_union_left B h)
      have hxB : x ∉ B := fun h => (notMem_erase x Q) (hun ▸ mem_union_right A h)
      by_cases hnaA : ∀ a ∈ A, ¬ C.Adj x a
      · refine ⟨insert x A, B, disjoint_insert_left.mpr ⟨hxB, hdisj⟩, ?_, ?_, hB⟩
        · rw [insert_union, hun, insert_erase hxQ]
        · intro p hp q hq hpq
          rw [mem_insert] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · exact hpq.ne rfl
          · exact hnaA q hq hpq
          · exact hnaA p hp hpq.symm
          · exact hA p hp q hq hpq
      · push Not at hnaA
        obtain ⟨a, haA, hxa⟩ := hnaA
        have hnaB : ∀ b ∈ B, ¬ C.Adj x b := by
          intro b hbB hxb
          have haQ : a ∈ Q := mem_of_mem_erase (hun ▸ mem_union_left B haA)
          have hbQ : b ∈ Q := mem_of_mem_erase (hun ▸ mem_union_right A hbB)
          have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
          have hsub : ({a, b} : Finset V) ⊆ nbr C Q x := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_nbr.mpr ⟨haQ, hxa⟩
            · exact mem_nbr.mpr ⟨hbQ, hxb⟩
          have hc2 : ({a, b} : Finset V).card = 2 := by
            rw [card_insert_of_notMem (by simp [hab]), card_singleton]
          have := card_le_card hsub
          omega
        refine ⟨A, insert x B, disjoint_insert_right.mpr ⟨hxA, hdisj⟩, ?_, hA, ?_⟩
        · rw [union_insert, hun, insert_erase hxQ]
        · intro p hp q hq hpq
          rw [mem_insert] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · exact hpq.ne rfl
          · exact hnaB q hq hpq
          · exact hnaB p hp hpq.symm
          · exact hB p hp q hq hpq
    · push Not at hex1
      have hreg2 : ∀ x ∈ Q, (nbr C Q x).card = 2 := fun x hx => le_antisymm (hdeg2 x hx) (hex1 x hx)
      obtain ⟨x0, hx0Q⟩ := card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨x1, x2, h12, hN0⟩ := card_eq_two.mp (hreg2 x0 hx0Q)
      have hx1N0 : x1 ∈ nbr C Q x0 := hN0 ▸ by simp
      have hx2N0 : x2 ∈ nbr C Q x0 := hN0 ▸ by simp
      have hx1Q : x1 ∈ Q := (mem_nbr.mp hx1N0).1
      have hx2Q : x2 ∈ Q := (mem_nbr.mp hx2N0).1
      have h01 : C.Adj x0 x1 := (mem_nbr.mp hx1N0).2
      have h02 : C.Adj x0 x2 := (mem_nbr.mp hx2N0).2
      have hna12 : ¬ C.Adj x1 x2 := fun h => no_triangle hC h01 h02 h
      have hN1pos : 0 < ((nbr C Q x1).erase x0).card := by
        rw [card_erase_of_mem (mem_nbr.mpr ⟨hx0Q, h01.symm⟩), hreg2 x1 hx1Q]; omega
      obtain ⟨x3, hx3⟩ := card_pos.mp hN1pos
      rw [mem_erase, mem_nbr] at hx3
      obtain ⟨h30, hx3Q, h13⟩ := hx3
      have h31 : x3 ≠ x1 := h13.ne.symm
      have h32 : x3 ≠ x2 := fun h => hna12 (h ▸ h13)
      have hN1eq : nbr C Q x1 = {x0, x3} := by
        symm
        apply eq_of_subset_of_card_le
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_nbr.mpr ⟨hx0Q, h01.symm⟩
          · exact mem_nbr.mpr ⟨hx3Q, h13⟩
        · rw [hreg2 x1 hx1Q, card_insert_of_notMem (by simp [h30.symm]), card_singleton]
      by_cases h23 : C.Adj x2 x3
      · let K : Finset V := {x0, x1, x2, x3}
        have hKsub : K ⊆ Q := by
          intro w hw; simp only [K, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hKcard : K.card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h32.symm]
          · simp [h12, h31.symm]
          · simp [h01.ne, h02.ne, h30.symm]
        have hN2eq : nbr C Q x2 = {x0, x3} := by
          symm
          apply eq_of_subset_of_card_le
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_nbr.mpr ⟨hx0Q, h02.symm⟩
            · exact mem_nbr.mpr ⟨hx3Q, h23⟩
          · rw [hreg2 x2 hx2Q, card_insert_of_notMem (by simp [h30.symm]), card_singleton]
        have hN3eq : nbr C Q x3 = {x1, x2} := by
          symm
          apply eq_of_subset_of_card_le
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_nbr.mpr ⟨hx1Q, h13.symm⟩
            · exact mem_nbr.mpr ⟨hx2Q, h23.symm⟩
          · rw [hreg2 x3 hx3Q, card_insert_of_notMem (by simp [h12]), card_singleton]
        have hKiso : ∀ w ∈ K, ∀ z ∈ Q \ K, ¬ C.Adj w z := by
          intro w hw z hz hwz
          have hzK : z ∉ K := (mem_sdiff.mp hz).2
          have hzQ : z ∈ Q := (mem_sdiff.mp hz).1
          have hzm : z ∈ nbr C Q w := mem_nbr.mpr ⟨hzQ, hwz⟩
          simp only [K, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · rw [hN0] at hzm; simp only [mem_insert, mem_singleton] at hzm
            exact hzK (by simp only [K, mem_insert, mem_singleton]; tauto)
          · rw [hN1eq] at hzm; simp only [mem_insert, mem_singleton] at hzm
            exact hzK (by simp only [K, mem_insert, mem_singleton]; tauto)
          · rw [hN2eq] at hzm; simp only [mem_insert, mem_singleton] at hzm
            exact hzK (by simp only [K, mem_insert, mem_singleton]; tauto)
          · rw [hN3eq] at hzm; simp only [mem_insert, mem_singleton] at hzm
            exact hzK (by simp only [K, mem_insert, mem_singleton]; tauto)
        have hdiff_card : (Q \ K).card = n - 4 := by rw [card_sdiff_sub hKsub, hQcard, hKcard]
        have hn4 : 4 ≤ n := by rw [← hQcard, ← hKcard]; exact card_le_card hKsub
        obtain ⟨A', B', hdisj', hun', hA', hB'⟩ := ih (n - 4) (by omega) (Q \ K) hdiff_card (by omega)
          (fun y hy => (card_le_card (nbr_mono sdiff_subset)).trans (hdeg2 y (sdiff_subset hy)))
          (fun a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 hnd =>
            hnoC5 a0 a1 a2 a3 a4 (sdiff_subset h0) (sdiff_subset h1) (sdiff_subset h2)
              (sdiff_subset h3) (sdiff_subset h4) hnd)
        have hna03 : ¬ C.Adj x0 x3 := fun h => no_triangle hC h01 h h13
        refine ⟨A' ∪ {x0, x3}, B' ∪ {x1, x2}, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [mem_union] at hw1 hw2
          rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
          · exact Finset.disjoint_left.mp hdisj' hw1 hw2
          · have h1 : w ∈ Q \ K := hun' ▸ mem_union_left B' hw1
            simp only [mem_insert, mem_singleton] at hw2
            exact (mem_sdiff.mp h1).2 (by simp only [K, mem_insert, mem_singleton]; tauto)
          · have h2 : w ∈ Q \ K := hun' ▸ mem_union_right A' hw2
            simp only [mem_insert, mem_singleton] at hw1
            exact (mem_sdiff.mp h2).2 (by simp only [K, mem_insert, mem_singleton]; tauto)
          · simp only [mem_insert, mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact h01.ne rfl
            · exact h02.ne rfl
            · exact h31 rfl
            · exact h32 rfl
        · ext w
          simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ((hw | rfl | rfl) | (hw | rfl | rfl))
            · exact sdiff_subset (hun' ▸ mem_union_left B' hw)
            · exact hx0Q
            · exact hx3Q
            · exact sdiff_subset (hun' ▸ mem_union_right A' hw)
            · exact hx1Q
            · exact hx2Q
          · intro hw
            by_cases hwK : w ∈ K
            · simp only [K, mem_insert, mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl <;> simp
            · have : w ∈ A' ∪ B' := hun'.symm ▸ mem_sdiff.mpr ⟨hw, hwK⟩
              rw [mem_union] at this
              rcases this with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
        · intro p hp q hq hpq
          rw [mem_union] at hp hq
          rcases hp with hp | hp <;> rcases hq with hq | hq
          · exact hA' p hp q hq hpq
          · exact hKiso q (by simp only [K, mem_insert, mem_singleton] at hq ⊢; tauto)
              p (hun' ▸ mem_union_left B' hp) hpq.symm
          · exact hKiso p (by simp only [K, mem_insert, mem_singleton] at hp ⊢; tauto)
              q (hun' ▸ mem_union_left B' hq) hpq
          · simp only [mem_insert, mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact hpq.ne rfl
            · exact hna03 hpq
            · exact hna03 hpq.symm
            · exact hpq.ne rfl
        · intro p hp q hq hpq
          rw [mem_union] at hp hq
          rcases hp with hp | hp <;> rcases hq with hq | hq
          · exact hB' p hp q hq hpq
          · exact hKiso q (by simp only [K, mem_insert, mem_singleton] at hq ⊢; tauto)
              p (hun' ▸ mem_union_right A' hp) hpq.symm
          · exact hKiso p (by simp only [K, mem_insert, mem_singleton] at hp ⊢; tauto)
              q (hun' ▸ mem_union_right A' hq) hpq
          · simp only [mem_insert, mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact hpq.ne rfl
            · exact hna12 hpq
            · exact hna12 hpq.symm
            · exact hpq.ne rfl
      · have hN2pos : 0 < ((nbr C Q x2).erase x0).card := by
          rw [card_erase_of_mem (mem_nbr.mpr ⟨hx0Q, h02.symm⟩), hreg2 x2 hx2Q]; omega
        obtain ⟨x4, hx4⟩ := card_pos.mp hN2pos
        rw [mem_erase, mem_nbr] at hx4
        obtain ⟨h40, hx4Q, h24⟩ := hx4
        have h41 : x4 ≠ x1 := fun h => hna12 (h ▸ h24).symm
        have h42 : x4 ≠ x2 := h24.ne.symm
        have h43 : x4 ≠ x3 := fun h => h23 (h ▸ h24)
        have hna03 : ¬ C.Adj x0 x3 := fun h => no_triangle hC h01 h h13
        have hna04 : ¬ C.Adj x0 x4 := fun h => no_triangle hC h02 h h24
        have hna34 : ¬ C.Adj x3 x4 := by
          intro h34
          have hnd : ([x0, x1, x3, x4, x2] : List V).Nodup := by
            simp [h01.ne, h30.symm, h40.symm, h02.ne, h31.symm, h41.symm, h12, h43.symm, h32, h42]
          exact hnoC5 x0 x1 x3 x4 x2 hx0Q hx1Q hx3Q hx4Q hx2Q hnd h01 h13 h34 h24.symm h02.symm
        have hN2eq : nbr C Q x2 = {x0, x4} := by
          symm
          apply eq_of_subset_of_card_le
          · intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_nbr.mpr ⟨hx0Q, h02.symm⟩
            · exact mem_nbr.mpr ⟨hx4Q, h24⟩
          · rw [hreg2 x2 hx2Q, card_insert_of_notMem (by simp [h40.symm]), card_singleton]
        have hN3pos : 0 < ((nbr C Q x3).erase x1).card := by
          rw [card_erase_of_mem (mem_nbr.mpr ⟨hx1Q, h13.symm⟩), hreg2 x3 hx3Q]; omega
        obtain ⟨x5, hx5⟩ := card_pos.mp hN3pos
        rw [mem_erase, mem_nbr] at hx5
        obtain ⟨h51, hx5Q, h35⟩ := hx5
        have h50 : x5 ≠ x0 := fun h => hna03 (h ▸ h35.symm)
        have h52 : x5 ≠ x2 := fun h => h23 (h ▸ h35.symm)
        have h53 : x5 ≠ x3 := h35.ne.symm
        have h54 : x5 ≠ x4 := fun h => hna34 (h ▸ h35)
        have hna15 : ¬ C.Adj x1 x5 := fun h => by
          have : x5 ∈ nbr C Q x1 := mem_nbr.mpr ⟨hx5Q, h⟩
          rw [hN1eq] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact h50 rfl
          · exact h53 rfl
        have hna25 : ¬ C.Adj x2 x5 := fun h => by
          have : x5 ∈ nbr C Q x2 := mem_nbr.mpr ⟨hx5Q, h⟩
          rw [hN2eq] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact h50 rfl
          · exact h54 rfl
        let A : Finset V := {x0, x3, x4}
        let B : Finset V := {x1, x2, x5}
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro w hwA hwB
          simp only [A, B, mem_insert, mem_singleton] at hwA hwB
          rcases hwA with rfl | rfl | rfl <;> rcases hwB with rfl | rfl | rfl
          · exact h01.ne rfl
          · exact h02.ne rfl
          · exact h50.symm rfl
          · exact h31 rfl
          · exact h32 rfl
          · exact h53.symm rfl
          · exact h41 rfl
          · exact h42 rfl
          · exact h54.symm rfl
        have hAcard : A.card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h43.symm]
          · simp [h30.symm, h40.symm]
        have hBcard : B.card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [h52.symm]
          · simp [h12, h51.symm]
        have hun : A ∪ B = Q := by
          apply eq_of_subset_of_card_le
          · intro w hw
            simp only [A, B, mem_union, mem_insert, mem_singleton] at hw
            rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> assumption
          · rw [card_union_of_disjoint hdisj, hAcard, hBcard, hQcard]; omega
        refine ⟨A, B, hdisj, hun, ?_, ?_⟩
        · intro p hp q hq hpq
          simp only [A, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact hpq.ne rfl
          · exact hna03 hpq
          · exact hna04 hpq
          · exact hna03 hpq.symm
          · exact hpq.ne rfl
          · exact hna34 hpq
          · exact hna04 hpq.symm
          · exact hna34 hpq.symm
          · exact hpq.ne rfl
        · intro p hp q hq hpq
          simp only [B, mem_insert, mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact hpq.ne rfl
          · exact hna12 hpq
          · exact hna15 hpq
          · exact hna12 hpq.symm
          · exact hpq.ne rfl
          · exact hna25 hpq
          · exact hna15 hpq.symm
          · exact hna25 hpq.symm
          · exact hpq.ne rfl

/-- Core Lemma C: any 6-vertex common non-neighborhood `P` of a non-adjacent pair `(v, u)`
in an `H4`-avoiding triangle-free graph is bipartite `(3, 3)` with at most 1 missing edge. -/
lemma common_nonNbr6_structure (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ))
    {v u : V} (hvu_ne : v ≠ u) (hvu : ¬ C.Adj v u)
    {P : Finset V} (hPcard : P.card = 6)
    (hPv : ∀ w ∈ P, w ≠ v ∧ ¬ C.Adj v w)
    (hPu : ∀ w ∈ P, w ≠ u ∧ ¬ C.Adj u w) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = P ∧ A.card = 3 ∧ B.card = 3 ∧
      IsIndep C A ∧ IsIndep C B ∧
      ((A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2)).card ≤ 1 := by
  have hα5 := alpha_le_five hC hno
  have hαP3 : ∀ I ⊆ P, IsIndep C I → I.card ≤ 3 := by
    intro I hIP hI
    have hind : IsIndep C (insert v (insert u I)) := by
      intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact hxy.ne rfl
      · exact hvu hxy
      · exact (hPv y (hIP hy)).2 hxy
      · exact hvu hxy.symm
      · exact hxy.ne rfl
      · exact (hPu y (hIP hy)).2 hxy
      · exact (hPv x (hIP hx)).2 hxy.symm
      · exact (hPu x (hIP hx)).2 hxy.symm
      · exact hI x hx y hy hxy
    have hvI : v ∉ I := fun h => (hPv v (hIP h)).1 rfl
    have huI : u ∉ I := fun h => (hPu u (hIP h)).1 rfl
    have hle := hα5 _ hind
    rw [card_insert_of_notMem (by simp [hvu_ne, hvI]), card_insert_of_notMem huI] at hle
    omega
  have hnoC5 : ∀ a0 a1 a2 a3 a4 : V, a0 ∈ P → a1 ∈ P → a2 ∈ P → a3 ∈ P → a4 ∈ P →
      ([a0, a1, a2, a3, a4] : List V).Nodup →
      C.Adj a0 a1 → C.Adj a1 a2 → C.Adj a2 a3 → C.Adj a3 a4 → C.Adj a4 a0 → False := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 hnd e01 e12 e23 e34 e40
    exact hno (embed_of_C5 hC hvu_ne hvu hPcard hPv hPu ⟨h0, h1, h2, h3, h4⟩ hnd e01 e12 e23 e34 e40)
  have hbip : ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = P ∧ IsIndep C A ∧ IsIndep C B := by
    by_cases hdeg3 : ∃ x ∈ P, 3 ≤ (nbr C P x).card
    · obtain ⟨x, hxP, hdx3⟩ := hdeg3
      have hdx_le3 : (nbr C P x).card ≤ 3 := hαP3 _ nbr_subset (nbr_isIndep hC P x)
      have hdx : (nbr C P x).card = 3 := le_antisymm hdx_le3 hdx3
      let B := nbr C P x
      let A := P \ B
      have hdisj : Disjoint A B := sdiff_disjoint
      have hun : A ∪ B = P := sdiff_union_of_subset nbr_subset
      have hBind : IsIndep C B := nbr_isIndep hC P x
      have hAind : IsIndep C A := by
        intro y hyA z hzA hyz
        have hyx : y ≠ x := fun h => by
          subst h; exact (mem_sdiff.mp hzA).2 (mem_nbr.mpr ⟨(mem_sdiff.mp hzA).1, hyz⟩)
        have hzx : z ≠ x := fun h => by
          subst h; exact (mem_sdiff.mp hyA).2 (mem_nbr.mpr ⟨(mem_sdiff.mp hyA).1, hyz.symm⟩)
        have hyB : (nbr C B y).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hind4 : IsIndep C (insert y B) := by
            intro p hp q hq hpq
            rw [mem_insert] at hp hq
            rcases hp with rfl | hp <;> rcases hq with rfl | hq
            · exact hpq.ne rfl
            · exact notMem_empty q (hemp ▸ mem_nbr.mpr ⟨hq, hpq⟩)
            · exact notMem_empty p (hemp ▸ mem_nbr.mpr ⟨hp, hpq.symm⟩)
            · exact hBind p hp q hq hpq
          have hy_notB : y ∉ B := (mem_sdiff.mp hyA).2
          have hle := hαP3 (insert y B) (insert_subset (mem_sdiff.mp hyA).1 nbr_subset) hind4
          rw [card_insert_of_notMem hy_notB, hdx] at hle
          omega
        have hzB : (nbr C B z).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hind4 : IsIndep C (insert z B) := by
            intro p hp q hq hpq
            rw [mem_insert] at hp hq
            rcases hp with rfl | hp <;> rcases hq with rfl | hq
            · exact hpq.ne rfl
            · exact notMem_empty q (hemp ▸ mem_nbr.mpr ⟨hq, hpq⟩)
            · exact notMem_empty p (hemp ▸ mem_nbr.mpr ⟨hp, hpq.symm⟩)
            · exact hBind p hp q hq hpq
          have hz_notB : z ∉ B := (mem_sdiff.mp hzA).2
          have hle := hαP3 (insert z B) (insert_subset (mem_sdiff.mp hzA).1 nbr_subset) hind4
          rw [card_insert_of_notMem hz_notB, hdx] at hle
          omega
        obtain ⟨b1, hb1⟩ := hyB
        obtain ⟨b2, hb2⟩ := hzB
        rw [mem_nbr] at hb1 hb2
        have hb1x : C.Adj x b1 := (mem_nbr.mp hb1.1).2
        have hb2x : C.Adj x b2 := (mem_nbr.mp hb2.1).2
        have hb12 : b1 ≠ b2 := fun h => no_triangle hC hyz hb1.2 (h ▸ hb2.2)
        have hb1y : b1 ≠ y := hb1.2.ne.symm
        have hb1z : b1 ≠ z := fun h => (mem_sdiff.mp hzA).2 (h ▸ hb1.1)
        have hb2y : b2 ≠ y := fun h => (mem_sdiff.mp hyA).2 (h ▸ hb2.1)
        have hb2z : b2 ≠ z := hb2.2.ne.symm
        have hnd : ([x, b1, y, z, b2] : List V).Nodup := by
          simp [hb1x.ne, hyx.symm, hzx.symm, hb2x.ne, hb1y, hb1z, hb12, hyz.ne, hb2y.symm, hb2z.symm]
        exact hnoC5 x b1 y z b2 hxP (nbr_subset hb1.1) (mem_sdiff.mp hyA).1 (mem_sdiff.mp hzA).1
          (nbr_subset hb2.1) hnd hb1x hb1.2.symm hyz hb2.2 hb2x.symm
      exact ⟨A, B, hdisj, hun, hAind, hBind⟩
    · push Not at hdeg3
      exact bipartite_of_maxDeg_le2 hC 6 P hPcard (le_refl 6) (fun x hx => by have := hdeg3 x hx; omega) hnoC5
  obtain ⟨A, B, hdisj, hun, hAind, hBind⟩ := hbip
  have hA_le3 : A.card ≤ 3 := hαP3 A (hun ▸ subset_union_left) hAind
  have hB_le3 : B.card ≤ 3 := hαP3 B (hun ▸ subset_union_right) hBind
  have hABsum : A.card + B.card = 6 := by rw [← card_union_of_disjoint hdisj, hun, hPcard]
  have hA3 : A.card = 3 := by omega
  have hB3 : B.card = 3 := by omega
  refine ⟨A, B, hdisj, hun, hA3, hB3, hAind, hBind, ?_⟩
  let M := (A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2)
  by_contra hM2
  have hMgt : 1 < M.card := by dsimp only [M]; omega
  obtain ⟨p, hpM, q, hqM, hpq⟩ := one_lt_card.mp hMgt
  rw [mem_filter, mem_product] at hpM hqM
  have hnodup_AB : ∀ {a1 a2 a3 b1 b2 b3 : V},
      A = {a1, a2, a3} → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      B = {b1, b2, b3} → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      ([v, u, a1, a2, a3, b1, b2, b3] : List V).Nodup := by
    intro a1 a2 a3 b1 b2 b3 hAeq ha12 ha13 ha23 hBeq hb12 hb13 hb23
    have hABne : ∀ a ∈ ([a1, a2, a3] : List V), ∀ b ∈ ([b1, b2, b3] : List V), a ≠ b := by
      intro a ha b hb hab
      have haA : a ∈ A := by rw [hAeq]; simpa using ha
      have hbB : b ∈ B := by rw [hBeq]; simpa using hb
      exact Finset.disjoint_left.mp hdisj haA (hab ▸ hbB)
    have hmemP : ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), w ∈ P := by
      intro w hw
      rw [← hun, mem_union, hAeq, hBeq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have h6 : ([a1, a2, a3, b1, b2, b3] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨ha12, ha13, hABne a1 (by simp) b1 (by simp), hABne a1 (by simp) b2 (by simp),
        hABne a1 (by simp) b3 (by simp)⟩,
        ⟨ha23, hABne a2 (by simp) b1 (by simp), hABne a2 (by simp) b2 (by simp),
        hABne a2 (by simp) b3 (by simp)⟩,
        ⟨hABne a3 (by simp) b1 (by simp), hABne a3 (by simp) b2 (by simp),
        hABne a3 (by simp) b3 (by simp)⟩,
        ⟨hb12, hb13⟩, hb23, by simp⟩
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, h6⟩
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hvu_ne rfl
      · exact (hPv v (hmemP v hm)).1 rfl
    · intro hm
      exact (hPu u (hmemP u hm)).1 rfl
  have hv_AB : ∀ {a1 a2 a3 b1 b2 b3 : V}, A = {a1, a2, a3} → B = {b1, b2, b3} →
      ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj v w := by
    intro a1 a2 a3 b1 b2 b3 hAeq hBeq w hw
    have hwP : w ∈ P := by
      rw [← hun, mem_union, hAeq, hBeq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hPv w hwP).2
  have hu_AB : ∀ {a1 a2 a3 b1 b2 b3 : V}, A = {a1, a2, a3} → B = {b1, b2, b3} →
      ∀ w ∈ ([a1, a2, a3, b1, b2, b3] : List V), ¬ C.Adj u w := by
    intro a1 a2 a3 b1 b2 b3 hAeq hBeq w hw
    have hwP : w ∈ P := by
      rw [← hun, mem_union, hAeq, hBeq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hPu w hwP).2
  by_cases h1 : p.1 = q.1
  · have hbne : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
    have hA2c : (A.erase p.1).card = 2 := by rw [card_erase_of_mem hpM.1.1, hA3]
    obtain ⟨a2, a3, ha23, hA2eq⟩ := card_eq_two.mp hA2c
    have ha12 : p.1 ≠ a2 := fun h => (notMem_erase p.1 A) (hA2eq ▸ h ▸ by simp)
    have ha13 : p.1 ≠ a3 := fun h => (notMem_erase p.1 A) (hA2eq ▸ h ▸ by simp)
    have hAeq : A = {p.1, a2, a3} := by rw [← insert_erase hpM.1.1, hA2eq]
    have hB1c : (B \ {p.2, q.2}).card = 1 := by
      have hsub : ({p.2, q.2} : Finset V) ⊆ B := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl; exact hpM.1.2; exact hqM.1.2
      rw [card_sdiff_sub hsub, hB3, card_insert_of_notMem (by simp [hbne]), card_singleton]
    obtain ⟨b3, hb3eq⟩ := card_eq_one.mp hB1c
    have hb3_mem : b3 ∈ B \ {p.2, q.2} := hb3eq ▸ mem_singleton_self b3
    have hb13 : p.2 ≠ b3 := fun h => (mem_sdiff.mp hb3_mem).2 (by simp [h])
    have hb23 : q.2 ≠ b3 := fun h => (mem_sdiff.mp hb3_mem).2 (by simp [h])
    have hBeq : B = {p.2, q.2, b3} := by
      apply eq_of_subset_of_card_le
      · intro w hw
        by_cases h12 : w ∈ ({p.2, q.2} : Finset V)
        · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
        · have : w ∈ B \ {p.2, q.2} := mem_sdiff.mpr ⟨hw, h12⟩
          rw [hb3eq, mem_singleton] at this; simp [this]
      · rw [hB3, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hb23]
        · simp [hbne, hb13]
    have hnd := hnodup_AB hAeq ha12 ha13 ha23 hBeq hbne hb13 hb23
    have hperm : ([v, p.2, q.2, a2, b3, a3, p.1, u] : List V).Perm [v, u, p.1, a2, a3, p.2, q.2, b3] := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
    exact hno (embed_of_bip33_shared (hperm.nodup_iff.mpr hnd) hvu
      (hv_AB hAeq hBeq) (hu_AB hAeq hBeq) (hAeq ▸ hAind) (hBeq ▸ hBind) hpM.2 (h1 ▸ hqM.2))
  · by_cases h2 : p.2 = q.2
    · have hane : p.1 ≠ q.1 := h1
      have hB2c : (B.erase p.2).card = 2 := by rw [card_erase_of_mem hpM.1.2, hB3]
      obtain ⟨b2, b3, hb23, hB2eq⟩ := card_eq_two.mp hB2c
      have hb12 : p.2 ≠ b2 := fun h => (notMem_erase p.2 B) (hB2eq ▸ h ▸ by simp)
      have hb13 : p.2 ≠ b3 := fun h => (notMem_erase p.2 B) (hB2eq ▸ h ▸ by simp)
      have hBeq : B = {p.2, b2, b3} := by rw [← insert_erase hpM.1.2, hB2eq]
      have hA1c : (A \ {p.1, q.1}).card = 1 := by
        have hsub : ({p.1, q.1} : Finset V) ⊆ A := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact hpM.1.1; exact hqM.1.1
        rw [card_sdiff_sub hsub, hA3, card_insert_of_notMem (by simp [hane]), card_singleton]
      obtain ⟨a3, ha3eq⟩ := card_eq_one.mp hA1c
      have ha3_mem : a3 ∈ A \ {p.1, q.1} := ha3eq ▸ mem_singleton_self a3
      have ha13 : p.1 ≠ a3 := fun h => (mem_sdiff.mp ha3_mem).2 (by simp [h])
      have ha23 : q.1 ≠ a3 := fun h => (mem_sdiff.mp ha3_mem).2 (by simp [h])
      have hAeq : A = {p.1, q.1, a3} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          by_cases h12 : w ∈ ({p.1, q.1} : Finset V)
          · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
          · have : w ∈ A \ {p.1, q.1} := mem_sdiff.mpr ⟨hw, h12⟩
            rw [ha3eq, mem_singleton] at this; simp [this]
        · rw [hA3, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [ha23]
          · simp [hane, ha13]
      have hnd := hnodup_AB hAeq hane ha13 ha23 hBeq hb12 hb13 hb23
      have hperm : ([v, p.1, q.1, b2, a3, b3, p.2, u] : List V).Perm [v, u, p.1, q.1, a3, p.2, b2, b3] := by
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
      have hv_sw : ∀ w ∈ ([p.2, b2, b3, p.1, q.1, a3] : List V), ¬ C.Adj v w := fun w hw =>
        hv_AB hAeq hBeq w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      have hu_sw : ∀ w ∈ ([p.2, b2, b3, p.1, q.1, a3] : List V), ¬ C.Adj u w := fun w hw =>
        hu_AB hAeq hBeq w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      exact hno (embed_of_bip33_shared (hperm.nodup_iff.mpr hnd) hvu
        hv_sw hu_sw (hBeq ▸ hBind) (hAeq ▸ hAind)
        (fun h => hpM.2 h.symm) (fun h => hqM.2 (h2 ▸ h.symm)))
    · have hA1c : (A \ {p.1, q.1}).card = 1 := by
        have hsub : ({p.1, q.1} : Finset V) ⊆ A := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact hpM.1.1; exact hqM.1.1
        rw [card_sdiff_sub hsub, hA3, card_insert_of_notMem (by simp [h1]), card_singleton]
      obtain ⟨a3, ha3eq⟩ := card_eq_one.mp hA1c
      have ha3_mem : a3 ∈ A \ {p.1, q.1} := ha3eq ▸ mem_singleton_self a3
      have ha13 : p.1 ≠ a3 := fun h => (mem_sdiff.mp ha3_mem).2 (by simp [h])
      have ha23 : q.1 ≠ a3 := fun h => (mem_sdiff.mp ha3_mem).2 (by simp [h])
      have hAeq : A = {p.1, q.1, a3} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          by_cases h12 : w ∈ ({p.1, q.1} : Finset V)
          · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
          · have : w ∈ A \ {p.1, q.1} := mem_sdiff.mpr ⟨hw, h12⟩
            rw [ha3eq, mem_singleton] at this; simp [this]
        · rw [hA3, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [ha23]
          · simp [h1, ha13]
      have hB1c : (B \ {p.2, q.2}).card = 1 := by
        have hsub : ({p.2, q.2} : Finset V) ⊆ B := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact hpM.1.2; exact hqM.1.2
        rw [card_sdiff_sub hsub, hB3, card_insert_of_notMem (by simp [h2]), card_singleton]
      obtain ⟨b3, hb3eq⟩ := card_eq_one.mp hB1c
      have hb3_mem : b3 ∈ B \ {p.2, q.2} := hb3eq ▸ mem_singleton_self b3
      have hb13 : p.2 ≠ b3 := fun h => (mem_sdiff.mp hb3_mem).2 (by simp [h])
      have hb23 : q.2 ≠ b3 := fun h => (mem_sdiff.mp hb3_mem).2 (by simp [h])
      have hBeq : B = {p.2, q.2, b3} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          by_cases h12 : w ∈ ({p.2, q.2} : Finset V)
          · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
          · have : w ∈ B \ {p.2, q.2} := mem_sdiff.mpr ⟨hw, h12⟩
            rw [hb3eq, mem_singleton] at this; simp [this]
        · rw [hB3, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hb23]
          · simp [h2, hb13]
      have hnd := hnodup_AB hAeq h1 ha13 ha23 hBeq h2 hb13 hb23
      have hperm : ([v, p.1, a3, q.2, p.2, b3, q.1, u] : List V).Perm [v, u, p.1, q.1, a3, p.2, q.2, b3] := by
        rw [List.perm_iff_count]; intro w; simp only [List.count_cons, List.count_nil]; omega
      exact hno (embed_of_bip33_disjoint (hperm.nodup_iff.mpr hnd) hvu
        (hv_AB hAeq hBeq) (hu_AB hAeq hBeq) (hAeq ▸ hAind) (hBeq ▸ hBind) hpM.2 hqM.2)

lemma common_nonNbr6_deg_and_edges (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ))
    {v u : V} (hvu_ne : v ≠ u) (hvu : ¬ C.Adj v u)
    {P : Finset V} (hPcard : P.card = 6)
    (hPv : ∀ w ∈ P, w ≠ v ∧ ¬ C.Adj v w)
    (hPu : ∀ w ∈ P, w ≠ u ∧ ¬ C.Adj u w) :
    16 ≤ twiceEdges C P ∧ ∀ x ∈ P, 2 ≤ (nbr C P x).card := by
  obtain ⟨A, B, hdisj, hun, hA3, hB3, hAind, hBind, hmiss⟩ :=
    common_nonNbr6_structure hC hno hvu_ne hvu hPcard hPv hPu
  have hmiss_card : 8 ≤ ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
    have htot := card_filter_add_card_filter_not (s := A ×ˢ B) (p := fun p => C.Adj p.1 p.2)
    rw [card_product, hA3, hB3] at htot
    omega
  have hsumA : ∑ a ∈ A, (nbr C B a).card = ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card := by
    have h1 : ((A ×ˢ B).filter (fun p => C.Adj p.1 p.2)).card =
        ∑ p ∈ A ×ˢ B, if C.Adj p.1 p.2 then 1 else 0 := by rw [card_filter]
    rw [h1, Finset.sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [nbr, card_filter]
  have hA_eq : ∀ a ∈ A, nbr C P a = nbr C B a := by
    intro a ha
    ext y
    simp only [mem_nbr, ← hun, mem_union]
    constructor
    · rintro ⟨hyA | hyB, hay⟩
      · exact (hAind a ha y hyA hay).elim
      · exact ⟨hyB, hay⟩
    · rintro ⟨hyB, hay⟩
      exact ⟨Or.inr hyB, hay⟩
  have hB_eq : ∀ b ∈ B, nbr C P b = nbr C A b := by
    intro b hb
    ext y
    simp only [mem_nbr, ← hun, mem_union]
    constructor
    · rintro ⟨hyA | hyB, hby⟩
      · exact ⟨hyA, hby⟩
      · exact (hBind b hb y hyB hby).elim
    · rintro ⟨hyA, hby⟩
      exact ⟨Or.inl hyA, hby⟩
  constructor
  · rw [twiceEdges, ← hun, sum_union hdisj]
    have h1 : ∑ a ∈ A, (nbr C (A ∪ B) a).card = ∑ a ∈ A, (nbr C B a).card :=
      sum_congr rfl fun a ha => by rw [hun, hA_eq a ha]
    have h2 : ∑ b ∈ B, (nbr C (A ∪ B) b).card = ∑ b ∈ B, (nbr C A b).card :=
      sum_congr rfl fun b hb => by rw [hun, hB_eq b hb]
    rw [h1, h2, ← sum_nbr_comm (C := C) A B, hsumA]
    omega
  · intro x hxP
    rw [← hun, mem_union] at hxP
    rcases hxP with hxA | hxB
    · rw [hA_eq x hxA]
      have hle1 : (B.filter (fun b => ¬ C.Adj x b)).card ≤ 1 := by
        have hsub : (B.filter (fun b => ¬ C.Adj x b)).image (fun b => (x, b)) ⊆
            (A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2) := by
          intro p hp
          rw [mem_image] at hp
          obtain ⟨b, hb, rfl⟩ := hp
          rw [mem_filter] at hb ⊢
          exact ⟨mem_product.mpr ⟨hxA, hb.1⟩, hb.2⟩
        have hinj : Set.InjOn (fun b => (x, b)) (↑(B.filter (fun b => ¬ C.Adj x b)) : Set V) :=
          fun _ _ _ _ h => (Prod.mk.inj h).2
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub).trans hmiss
      have htot := card_filter_add_card_filter_not (s := B) (p := C.Adj x)
      rw [hB3] at htot
      show 2 ≤ (B.filter (C.Adj x)).card
      omega
    · rw [hB_eq x hxB]
      have hle1 : (A.filter (fun a => ¬ C.Adj a x)).card ≤ 1 := by
        have hsub : (A.filter (fun a => ¬ C.Adj a x)).image (fun a => (a, x)) ⊆
            (A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2) := by
          intro p hp
          rw [mem_image] at hp
          obtain ⟨a, ha, rfl⟩ := hp
          rw [mem_filter] at ha ⊢
          exact ⟨mem_product.mpr ⟨ha.1, hxB⟩, ha.2⟩
        have hinj : Set.InjOn (fun a => (a, x)) (↑(A.filter (fun a => ¬ C.Adj a x)) : Set V) :=
          fun _ _ _ _ h => (Prod.mk.inj h).1
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub).trans hmiss
      have htot := card_filter_add_card_filter_not (s := A) (p := fun a => C.Adj a x)
      rw [hA3] at htot
      have heq : (nbr C A x).card = (A.filter (fun a => C.Adj a x)).card := by
        congr 1; ext a; simp [nbr, C.adj_comm]
      rw [heq]
      omega

/-- Step 4: Every non-adjacent pair `(v, u)` has at most 6 common non-neighbors. -/
lemma card_common_nonNbr_le6 (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ))
    {v u : V} (hvu_ne : v ≠ u) (hvu : ¬ C.Adj v u) :
    (nonNbr C (nonNbr C univ v) u).card ≤ 6 := by
  have hα5 := alpha_le_five hC hno
  by_contra hgt
  obtain ⟨Q, hQsub, hQcard⟩ :=
    exists_subset_card_eq (by omega : 7 ≤ (nonNbr C (nonNbr C univ v) u).card)
  have hQv : ∀ w ∈ Q, w ≠ v ∧ ¬ C.Adj v w := fun w hw =>
    (mem_nonNbr.mp (mem_nonNbr.mp (hQsub hw)).1).2
  have hQu : ∀ w ∈ Q, w ≠ u ∧ ¬ C.Adj u w := fun w hw =>
    (mem_nonNbr.mp (hQsub hw)).2
  have hαQ3 : ∀ I ⊆ Q, IsIndep C I → I.card ≤ 3 := by
    intro I hIQ hI
    have hind : IsIndep C (insert v (insert u I)) := by
      intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact hxy.ne rfl
      · exact hvu hxy
      · exact (hQv y (hIQ hy)).2 hxy
      · exact hvu hxy.symm
      · exact hxy.ne rfl
      · exact (hQu y (hIQ hy)).2 hxy
      · exact (hQv x (hIQ hx)).2 hxy.symm
      · exact (hQu x (hIQ hx)).2 hxy.symm
      · exact hI x hx y hy hxy
    have hvI : v ∉ I := fun h => (hQv v (hIQ h)).1 rfl
    have huI : u ∉ I := fun h => (hQu u (hIQ h)).1 rfl
    have hle := hα5 _ hind
    rw [card_insert_of_notMem (by simp [hvu_ne, hvI]), card_insert_of_notMem huI] at hle
    omega
  obtain ⟨z, hzQ⟩ := card_pos.mp (by omega : 0 < Q.card)
  let P0 := Q.erase z
  have hP0card : P0.card = 6 := by rw [card_erase_of_mem hzQ, hQcard]
  obtain ⟨A, B, hdisj, hun, hA3, hB3, hAind, hBind, hmiss⟩ :=
    common_nonNbr6_structure hC hno hvu_ne hvu hP0card
      (fun w hw => hQv w (mem_of_mem_erase hw))
      (fun w hw => hQu w (mem_of_mem_erase hw))
  have hzA : z ∉ A := fun h => notMem_erase z Q (by change z ∈ P0; rw [← hun]; exact mem_union_left B h)
  have hzB : z ∉ B := fun h => notMem_erase z Q (by change z ∈ P0; rw [← hun]; exact mem_union_right A h)
  have hAQ : A ⊆ Q := (hun ▸ subset_union_left).trans (erase_subset z Q)
  have hBQ : B ⊆ Q := (hun ▸ subset_union_right).trans (erase_subset z Q)
  have hexA : (nbr C A z).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hind4 : IsIndep C (insert z A) := by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy.ne rfl
      · exact notMem_empty y (hemp ▸ mem_nbr.mpr ⟨hy, hxy⟩)
      · exact notMem_empty x (hemp ▸ mem_nbr.mpr ⟨hx, hxy.symm⟩)
      · exact hAind x hx y hy hxy
    have hle := hαQ3 (insert z A) (insert_subset hzQ hAQ) hind4
    rw [card_insert_of_notMem hzA, hA3] at hle
    omega
  have hexB : (nbr C B z).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hind4 : IsIndep C (insert z B) := by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy.ne rfl
      · exact notMem_empty y (hemp ▸ mem_nbr.mpr ⟨hy, hxy⟩)
      · exact notMem_empty x (hemp ▸ mem_nbr.mpr ⟨hx, hxy.symm⟩)
      · exact hBind x hx y hy hxy
    have hle := hαQ3 (insert z B) (insert_subset hzQ hBQ) hind4
    rw [card_insert_of_notMem hzB, hB3] at hle
    omega
  obtain ⟨a, ha⟩ := hexA
  obtain ⟨b, hb⟩ := hexB
  rw [mem_nbr] at ha hb
  have hab_na : ¬ C.Adj a b := fun h => no_triangle hC ha.2 hb.2 h
  have huniq : ∀ a' ∈ A, ∀ b' ∈ B, (a', b') ≠ (a, b) → C.Adj a' b' := by
    intro a' ha' b' hb' hne
    by_contra hna
    have hsub : ({(a, b), (a', b')} : Finset (V × V)) ⊆ (A ×ˢ B).filter (fun p => ¬ C.Adj p.1 p.2) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha.1, hb.1⟩, hab_na⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, hna⟩
    have hc2 : ({(a, b), (a', b')} : Finset (V × V)).card = 2 := by
      rw [card_insert_of_notMem (by simp [hne.symm]), card_singleton]
    have := card_le_card hsub
    omega
  obtain ⟨a', ha'⟩ := card_pos.mp (by rw [card_erase_of_mem ha.1, hA3]; omega : 0 < (A.erase a).card)
  obtain ⟨b', hb'⟩ := card_pos.mp (by rw [card_erase_of_mem hb.1, hB3]; omega : 0 < (B.erase b).card)
  rw [mem_erase] at ha' hb'
  have hab' : C.Adj a b' := huniq a ha.1 b' hb'.2 (fun h => hb'.1 (Prod.mk.inj h).2)
  have hb'a' : C.Adj b' a' := (huniq a' ha'.2 b' hb'.2 (fun h => ha'.1 (Prod.mk.inj h).1)).symm
  have ha'b : C.Adj a' b := huniq a' ha'.2 b hb.1 (fun h => ha'.1 (Prod.mk.inj h).1)
  have hArem : 0 < ((A.erase a).erase a').card := by
    rw [card_erase_of_mem (mem_erase.mpr ha'), card_erase_of_mem ha.1, hA3]; omega
  obtain ⟨w6, hw6⟩ := card_pos.mp hArem
  rw [mem_erase, mem_erase] at hw6
  have hw6Q : w6 ∈ Q := hAQ hw6.2.2
  have hw6_ne : w6 ∉ ({z, a, b', a', b} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => hzA (h ▸ hw6.2.2), hw6.2.1,
      fun h => Finset.disjoint_left.mp hdisj hw6.2.2 (h ▸ hb'.2), hw6.1,
      fun h => Finset.disjoint_left.mp hdisj hw6.2.2 (h ▸ hb.1)⟩
  let P1 : Finset V := Q.erase w6
  have hP1card : P1.card = 6 := by rw [card_erase_of_mem hw6Q, hQcard]
  have hzP1 : z ∈ P1 := mem_erase.mpr ⟨fun h => hw6_ne (by simp [h]), hzQ⟩
  have haP1 : a ∈ P1 := mem_erase.mpr ⟨hw6.2.1.symm, hAQ ha.1⟩
  have hb'P1 : b' ∈ P1 := mem_erase.mpr ⟨fun h => hw6_ne (by simp [h]), hBQ hb'.2⟩
  have ha'P1 : a' ∈ P1 := mem_erase.mpr ⟨hw6.1.symm, hAQ ha'.2⟩
  have hbP1 : b ∈ P1 := mem_erase.mpr ⟨fun h => hw6_ne (by simp [h]), hBQ hb.1⟩
  have hnd : ([z, a, b', a', b] : List V).Nodup := by
    have hza : z ≠ a := fun h => hzA (h ▸ ha.1)
    have hzb' : z ≠ b' := fun h => hzB (h ▸ hb'.2)
    have hza' : z ≠ a' := fun h => hzA (h ▸ ha'.2)
    have hzb : z ≠ b := fun h => hzB (h ▸ hb.1)
    have hab'_ne : a ≠ b' := fun h => Finset.disjoint_left.mp hdisj ha.1 (h ▸ hb'.2)
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha.1 (h ▸ hb.1)
    have hb'a'_ne : b' ≠ a' := fun h => Finset.disjoint_left.mp hdisj ha'.2 (h ▸ hb'.2)
    have ha'b_ne : a' ≠ b := fun h => Finset.disjoint_left.mp hdisj ha'.2 (h ▸ hb.1)
    simp [hza, hzb', hza', hzb, hab'_ne, ha'.1.symm, hab_ne, hb'a'_ne, hb'.1, ha'b_ne]
  exact hno (embed_of_C5 hC hvu_ne hvu hP1card
    (fun w hw => hQv w (mem_of_mem_erase hw))
    (fun w hw => hQu w (mem_of_mem_erase hw))
    ⟨hzP1, haP1, hb'P1, ha'P1, hbP1⟩ hnd ha.2 hab' hb'a' ha'b hb.2.symm)

end CommonNonNbr

/- Section 3: Degree bounds (`deg_C(v) ∈ {4, 5}`), `d_3(M(v)) ≤ 2`, and final contradiction. -/
section DegreeCounting

variable {C : SimpleGraph V} [DecidableRel C.Adj]

lemma deg_in_four_five (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ)) (v : V) :
    (nbr C univ v).card = 4 ∨ (nbr C univ v).card = 5 := by
  have hα5 := alpha_le_five hC hno
  have hle5 : (nbr C univ v).card ≤ 5 := card_nbr_le_of_alpha hC hα5 univ v
  have hge4 : 4 ≤ (nbr C univ v).card := by
    by_contra hlt
    let M := nonNbr C univ v
    have hMcard : M.card = 14 - (nbr C univ v).card := by
      have hc := card_nonNbr_add_nbr (C := C) (S := univ) (x := v) (mem_univ v)
      change M.card + (nbr C univ v).card + 1 = univ.card at hc
      rw [card_univ, Fintype.card_fin] at hc
      omega
    have hMdeg_le4 : ∀ u ∈ M, (nbr C M u).card ≤ 4 :=
      fun u _ => card_nbr_le_of_alpha_nonNbr hC hα5 u
    have hMdeg_ge : ∀ u ∈ M, M.card - 7 ≤ (nbr C M u).card := by
      intro u hu
      have hvu := (mem_nonNbr.mp hu).2
      have hP6 : (nonNbr C M u).card ≤ 6 := card_common_nonNbr_le6 hC hno hvu.1.symm hvu.2
      have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) hu
      omega
    by_cases hM12 : 12 ≤ M.card
    · obtain ⟨u, huM⟩ := card_pos.mp (by omega : 0 < M.card)
      have := hMdeg_le4 u huM
      have := hMdeg_ge u huM
      omega
    · have hM11 : M.card = 11 := by omega
      have hreg4 : ∀ u ∈ M, (nbr C M u).card = 4 := fun u hu => by
        have := hMdeg_le4 u hu; have := hMdeg_ge u hu; omega
      obtain ⟨u, huM⟩ := card_pos.mp (by omega : 0 < M.card)
      have hvu := (mem_nonNbr.mp huM).2
      let Nu := nbr C M u
      let P := nonNbr C M u
      have hNuc : Nu.card = 4 := hreg4 u huM
      have hPc : P.card = 6 := by
        have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) huM
        change P.card + (nbr C M u).card + 1 = M.card at hc
        have := hreg4 u huM
        omega
      have htwM : twiceEdges C M = 44 := by
        rw [twiceEdges]
        have : ∑ x ∈ M, (nbr C M x).card = ∑ _x ∈ M, 4 := sum_congr rfl fun x hx => hreg4 x hx
        rw [this, sum_const, hM11, smul_eq_mul]
      have hdisjNP : Disjoint Nu P := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (mem_nonNbr.mp hz2).2.2 (mem_nbr.mp hz1).2
      have huNP : u ∉ Nu ∪ P := by
        intro h
        rw [mem_union] at h
        rcases h with h | h
        · exact (mem_nbr.mp h).2.ne rfl
        · exact (mem_nonNbr.mp h).2.1 rfl
      have hunM : insert u (Nu ∪ P) = M := by
        ext z
        simp only [mem_insert, mem_union, Nu, P, mem_nbr, mem_nonNbr]
        constructor
        · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _, _⟩) <;> assumption
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases hadj : C.Adj u z
            · exact Or.inr (Or.inl ⟨hz, hadj⟩)
            · exact Or.inr (Or.inr ⟨hz, hzu, hadj⟩)
      have hNu_P : ∑ y ∈ Nu, (nbr C P y).card = 12 := by
        have hstep : ∀ y ∈ Nu, (nbr C P y).card = 3 := by
          intro y hy
          have hyM : y ∈ M := (mem_nbr.mp hy).1
          have huy : C.Adj u y := (mem_nbr.mp hy).2
          have heq : nbr C M y = insert u (nbr C P y) := by
            ext z
            simp only [mem_nbr, mem_insert, P, mem_nonNbr]
            constructor
            · rintro ⟨hzM, hyz⟩
              by_cases hzu : z = u
              · exact Or.inl hzu
              · refine Or.inr ⟨⟨hzM, hzu, fun huz => no_triangle hC huy huz hyz⟩, hyz⟩
            · rintro (rfl | ⟨⟨hzM, _, _⟩, hyz⟩)
              · exact ⟨huM, huy.symm⟩
              · exact ⟨hzM, hyz⟩
          have hu_not : u ∉ nbr C P y := fun h => (mem_nonNbr.mp (mem_nbr.mp h).1).2.1 rfl
          have hc := congrArg Finset.card heq
          rw [hreg4 y hyM, card_insert_of_notMem hu_not] at hc
          omega
        have : ∑ y ∈ Nu, (nbr C P y).card = ∑ _y ∈ Nu, 3 := sum_congr rfl hstep
        rw [this, sum_const, hNuc, smul_eq_mul]
      have hP_sum : ∑ z ∈ P, (nbr C M z).card = twiceEdges C P + ∑ z ∈ P, (nbr C Nu z).card := by
        rw [twiceEdges, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun z hz => ?_
        have hdisj : Disjoint (nbr C P z) (nbr C Nu z) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          exact Finset.disjoint_left.mp hdisjNP (mem_nbr.mp hw2).1 (mem_nbr.mp hw1).1
        have heq : nbr C M z = nbr C P z ∪ nbr C Nu z := by
          ext w
          simp only [mem_nbr, mem_union]
          constructor
          · rintro ⟨hwM, hzw⟩
            have hwu : w ≠ u := fun h => (mem_nonNbr.mp hz).2.2 (h ▸ hzw.symm)
            by_cases huw : C.Adj u w
            · exact Or.inr ⟨mem_nbr.mpr ⟨hwM, huw⟩, hzw⟩
            · exact Or.inl ⟨mem_nonNbr.mpr ⟨hwM, hwu, huw⟩, hzw⟩
          · rintro (⟨hwP, hzw⟩ | ⟨hwNu, hzw⟩)
            · exact ⟨nonNbr_subset hwP, hzw⟩
            · exact ⟨nbr_subset hwNu, hzw⟩
        rw [heq, card_union_of_disjoint hdisj]
      have hsumM : twiceEdges C M = (nbr C M u).card +
          (∑ y ∈ Nu, (nbr C M y).card) + ∑ z ∈ P, (nbr C M z).card := by
        calc twiceEdges C M = ∑ x ∈ insert u (Nu ∪ P), (nbr C M x).card := by rw [twiceEdges, hunM]
          _ = (nbr C M u).card + (∑ y ∈ Nu, (nbr C M y).card) + ∑ z ∈ P, (nbr C M z).card := by
            rw [sum_insert huNP, sum_union hdisjNP]; omega
      have hsumNu : ∑ y ∈ Nu, (nbr C M y).card = 16 := by
        have : ∑ y ∈ Nu, (nbr C M y).card = ∑ _y ∈ Nu, 4 :=
          sum_congr rfl fun y hy => hreg4 y (nbr_subset hy)
        rw [this, sum_const, hNuc, smul_eq_mul]
      have hu4 : (nbr C M u).card = 4 := hreg4 u huM
      have hcomm := sum_nbr_comm (C := C) P Nu
      have h16 := (common_nonNbr6_deg_and_edges hC hno hvu.1.symm hvu.2 hPc
        (fun w hw => (mem_nonNbr.mp (nonNbr_subset hw)).2)
        (fun w hw => (mem_nonNbr.mp hw).2)).1
      omega
  omega

/-- Step 6: For any degree-4 vertex `v`, `M = nonNbr C univ v` has at most 2 vertices of degree 3 in `M`. -/
lemma card_deg3_in_M_le2 (hC : C.CliqueFree 3) (hno : ¬ (templateG ⊑ Cᶜ))
    {v : V} (hv4 : (nbr C univ v).card = 4) :
    ((nonNbr C univ v).filter (fun u => (nbr C (nonNbr C univ v) u).card = 3)).card ≤ 2 := by
  have hα5 := alpha_le_five hC hno
  let M := nonNbr C univ v
  have hMcard : M.card = 10 := by
    have hc := card_nonNbr_add_nbr (C := C) (S := univ) (x := v) (mem_univ v)
    change M.card + (nbr C univ v).card + 1 = univ.card at hc
    rw [card_univ, Fintype.card_fin, hv4] at hc
    omega
  have hMdeg_le4 : ∀ u ∈ M, (nbr C M u).card ≤ 4 :=
    fun u _ => card_nbr_le_of_alpha_nonNbr hC hα5 u
  have hMdeg_ge3 : ∀ u ∈ M, 3 ≤ (nbr C M u).card := by
    intro u hu
    have hvu := (mem_nonNbr.mp hu).2
    have hP6 : (nonNbr C M u).card ≤ 6 := card_common_nonNbr_le6 hC hno hvu.1.symm hvu.2
    have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) hu
    omega
  let D3 := M.filter (fun u => (nbr C M u).card = 3)
  have htwM : twiceEdges C M + D3.card = 40 := by
    have hsum : ∑ u ∈ M, ((nbr C M u).card + if u ∈ D3 then 1 else 0) = 40 := by
      have : ∑ u ∈ M, ((nbr C M u).card + if u ∈ D3 then 1 else 0) = ∑ _u ∈ M, 4 := by
        refine sum_congr rfl fun u hu => ?_
        have h3 := hMdeg_ge3 u hu
        have h4 := hMdeg_le4 u hu
        by_cases hu3 : (nbr C M u).card = 3
        · have : u ∈ D3 := mem_filter.mpr ⟨hu, hu3⟩
          simp only [this, ↓reduceIte]; omega
        · have : u ∉ D3 := fun h => hu3 (mem_filter.mp h).2
          simp only [this, ↓reduceIte]; omega
      rw [this, sum_const, hMcard, smul_eq_mul]
    rw [Finset.sum_add_distrib] at hsum
    have hd_eq : ∑ u ∈ M, (if u ∈ D3 then 1 else 0) = D3.card := by
      rw [← card_filter]
      congr 1; ext u; simp [D3]
    rw [hd_eq] at hsum
    exact hsum
  have hd_even : Even D3.card := by
    obtain ⟨m, hm⟩ := even_twiceEdges (C := C) M
    refine ⟨20 - m, ?_⟩
    omega
  have hdeg_D3 : ∀ u ∈ D3, D3.card ≤ 2 * (nbr C D3 u).card := by
    intro u huD
    have huM : u ∈ M := (mem_filter.mp huD).1
    have hu3 : (nbr C M u).card = 3 := (mem_filter.mp huD).2
    have hvu := (mem_nonNbr.mp huM).2
    let Nu := nbr C M u
    let P := nonNbr C M u
    have hPc : P.card = 6 := by
      have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) huM
      change P.card + (nbr C M u).card + 1 = M.card at hc
      omega
    have hdisjNP : Disjoint Nu P := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (mem_nonNbr.mp hz2).2.2 (mem_nbr.mp hz1).2
    have huNP : u ∉ Nu ∪ P := by
      intro h
      rw [mem_union] at h
      rcases h with h | h
      · exact (mem_nbr.mp h).2.ne rfl
      · exact (mem_nonNbr.mp h).2.1 rfl
    have hunM : insert u (Nu ∪ P) = M := by
      ext z
      simp only [mem_insert, mem_union, Nu, P, mem_nbr, mem_nonNbr]
      constructor
      · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _, _⟩) <;> assumption
      · intro hz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hadj : C.Adj u z
          · exact Or.inr (Or.inl ⟨hz, hadj⟩)
          · exact Or.inr (Or.inr ⟨hz, hzu, hadj⟩)
    have hsumNu : ∑ y ∈ Nu, (nbr C M y).card + (nbr C D3 u).card = 12 := by
      have hstep : ∑ y ∈ Nu, ((nbr C M y).card + if y ∈ D3 then 1 else 0) = 12 := by
        have : ∑ y ∈ Nu, ((nbr C M y).card + if y ∈ D3 then 1 else 0) = ∑ _y ∈ Nu, 4 := by
          refine sum_congr rfl fun y hy => ?_
          have hyM : y ∈ M := nbr_subset hy
          have h3 := hMdeg_ge3 y hyM
          have h4 := hMdeg_le4 y hyM
          by_cases hy3 : (nbr C M y).card = 3
          · have : y ∈ D3 := mem_filter.mpr ⟨hyM, hy3⟩
            simp only [this, ↓reduceIte]; omega
          · have : y ∉ D3 := fun h => hy3 (mem_filter.mp h).2
            simp only [this, ↓reduceIte]; omega
        rw [this, sum_const, hu3, smul_eq_mul]
      rw [Finset.sum_add_distrib] at hstep
      have hfilt : ∑ y ∈ Nu, (if y ∈ D3 then 1 else 0) = (nbr C D3 u).card := by
        rw [← card_filter]
        congr 1; ext y; simp only [mem_filter, Nu, D3, mem_nbr]; tauto
      rw [hfilt] at hstep
      exact hstep
    have hNu_P : ∑ y ∈ Nu, (nbr C P y).card + 3 = ∑ y ∈ Nu, (nbr C M y).card := by
      have hstep : ∀ y ∈ Nu, (nbr C P y).card + 1 = (nbr C M y).card := by
        intro y hy
        have huy : C.Adj u y := (mem_nbr.mp hy).2
        have heq : nbr C M y = insert u (nbr C P y) := by
          ext z
          simp only [mem_nbr, mem_insert, P, mem_nonNbr]
          constructor
          · rintro ⟨hzM, hyz⟩
            by_cases hzu : z = u
            · exact Or.inl hzu
            · exact Or.inr ⟨⟨hzM, hzu, fun huz => no_triangle hC huy huz hyz⟩, hyz⟩
          · rintro (rfl | ⟨⟨hzM, _, _⟩, hyz⟩)
            · exact ⟨huM, huy.symm⟩
            · exact ⟨hzM, hyz⟩
        have hu_not : u ∉ nbr C P y := fun h => (mem_nonNbr.mp (mem_nbr.mp h).1).2.1 rfl
        have hc := congrArg Finset.card heq
        rw [card_insert_of_notMem hu_not] at hc
        omega
      have hsum := sum_congr rfl hstep
      rw [Finset.sum_add_distrib, sum_const, hu3, smul_eq_mul, mul_one] at hsum
      exact hsum
    have hP_sum : ∑ z ∈ P, (nbr C M z).card = twiceEdges C P + ∑ z ∈ P, (nbr C Nu z).card := by
      rw [twiceEdges, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun z hz => ?_
      have hdisj : Disjoint (nbr C P z) (nbr C Nu z) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        exact Finset.disjoint_left.mp hdisjNP (mem_nbr.mp hw2).1 (mem_nbr.mp hw1).1
      have heq : nbr C M z = nbr C P z ∪ nbr C Nu z := by
        ext w
        simp only [mem_nbr, mem_union]
        constructor
        · rintro ⟨hwM, hzw⟩
          have hwu : w ≠ u := fun h => (mem_nonNbr.mp hz).2.2 (h ▸ hzw.symm)
          by_cases huw : C.Adj u w
          · exact Or.inr ⟨mem_nbr.mpr ⟨hwM, huw⟩, hzw⟩
          · exact Or.inl ⟨mem_nonNbr.mpr ⟨hwM, hwu, huw⟩, hzw⟩
        · rintro (⟨hwP, hzw⟩ | ⟨hwNu, hzw⟩)
          · exact ⟨nonNbr_subset hwP, hzw⟩
          · exact ⟨nbr_subset hwNu, hzw⟩
      rw [heq, card_union_of_disjoint hdisj]
    have hsumM : twiceEdges C M = 3 + (∑ y ∈ Nu, (nbr C M y).card) + ∑ z ∈ P, (nbr C M z).card := by
      calc twiceEdges C M = ∑ x ∈ insert u (Nu ∪ P), (nbr C M x).card := by rw [twiceEdges, hunM]
        _ = 3 + (∑ y ∈ Nu, (nbr C M y).card) + ∑ z ∈ P, (nbr C M z).card := by
          rw [sum_insert huNP, sum_union hdisjNP, hu3]; omega
    have hcomm := sum_nbr_comm (C := C) P Nu
    have h16 := (common_nonNbr6_deg_and_edges hC hno hvu.1.symm hvu.2 hPc
      (fun w hw => (mem_nonNbr.mp (nonNbr_subset hw)).2)
      (fun w hw => (mem_nonNbr.mp hw).2)).1
    omega
  change D3.card ≤ 2
  by_contra hgt
  obtain ⟨u, huD⟩ := card_pos.mp (by omega : 0 < D3.card)
  have hu3 : (nbr C M u).card = 3 := (mem_filter.mp huD).2
  have hdu_le3 : (nbr C D3 u).card ≤ 3 :=
    (card_le_card (nbr_mono (filter_subset _ M))).trans (le_of_eq hu3)
  have hd_le6 : D3.card ≤ 6 := by have := hdeg_D3 u huD; omega
  obtain ⟨k, hk⟩ := hd_even
  have hd46 : D3.card = 4 ∨ D3.card = 6 := by omega
  rcases hd46 with hd4 | hd6
  · have hdu_ge2 : 2 ≤ (nbr C D3 u).card := by have := hdeg_D3 u huD; omega
    have hdu_ne3 : (nbr C D3 u).card ≠ 3 := by
      intro h3
      have hsub : nbr C D3 u ⊆ D3.erase u := fun w hw =>
        mem_erase.mpr ⟨(mem_nbr.mp hw).2.ne.symm, (mem_nbr.mp hw).1⟩
      have heq : nbr C D3 u = D3.erase u := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem huD, hd4]; omega)
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (nbr C D3 u).card)
      have hwD : w ∈ D3 := (mem_nbr.mp hw).1
      have hsub_u : nbr C D3 w ⊆ {u} := by
        intro z hz
        rw [mem_singleton]
        by_contra hzu
        have hz_er : z ∈ D3.erase u := mem_erase.mpr ⟨hzu, (mem_nbr.mp hz).1⟩
        rw [← heq] at hz_er
        exact nbr_isIndep hC D3 u w hw z hz_er (mem_nbr.mp hz).2
      have hle1 : (nbr C D3 w).card ≤ 1 := (card_le_card hsub_u).trans (by simp)
      have hge2 := hdeg_D3 w hwD
      omega
    have hdu2 : (nbr C D3 u).card = 2 := by omega
    have hnon_card : (nonNbr C D3 u).card = 1 := by
      have hc := card_nonNbr_add_nbr (C := C) (S := D3) (x := u) huD
      omega
    obtain ⟨x, hxEq⟩ := card_eq_one.mp hnon_card
    have hx_mem : x ∈ nonNbr C D3 u := hxEq ▸ mem_singleton_self x
    have hxD : x ∈ D3 := (mem_nonNbr.mp hx_mem).1
    have hxu : x ≠ u := (mem_nonNbr.mp hx_mem).2.1
    have hx_na : ¬ C.Adj u x := (mem_nonNbr.mp hx_mem).2.2
    have hsub_x : nbr C D3 x ⊆ nbr C D3 u := by
      intro w hw
      rw [mem_nbr] at hw
      have hwu : w ≠ u := fun h => hx_na (h ▸ hw.2.symm)
      have hwx : w ≠ x := hw.2.ne.symm
      by_contra hw_not
      have hw_non : w ∈ nonNbr C D3 u :=
        mem_nonNbr.mpr ⟨hw.1, hwu, fun huw => hw_not (mem_nbr.mpr ⟨hw.1, huw⟩)⟩
      rw [hxEq, mem_singleton] at hw_non
      exact hwx hw_non
    have hdx_ge2 : 2 ≤ (nbr C D3 x).card := by have := hdeg_D3 x hxD; omega
    let P := nonNbr C M u
    have huM : u ∈ M := (mem_filter.mp huD).1
    have hvu := (mem_nonNbr.mp huM).2
    have hPc : P.card = 6 := by
      have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) huM
      change P.card + (nbr C M u).card + 1 = M.card at hc
      omega
    have hxP : x ∈ P := mem_nonNbr.mpr ⟨(mem_filter.mp hxD).1, hxu, hx_na⟩
    have hdisj_x : Disjoint (nbr C P x) (nbr C D3 x) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (mem_nonNbr.mp (mem_nbr.mp hw1).1).2.2 (mem_nbr.mp (hsub_x hw2)).2
    have hun_sub : nbr C P x ∪ nbr C D3 x ⊆ nbr C M x :=
      union_subset (nbr_mono nonNbr_subset) (nbr_mono (filter_subset _ M))
    have hle3 : (nbr C P x).card + (nbr C D3 x).card ≤ 3 := by
      have := card_le_card hun_sub
      rw [card_union_of_disjoint hdisj_x, (mem_filter.mp hxD).2] at this
      exact this
    have hge2 := (common_nonNbr6_deg_and_edges hC hno hvu.1.symm hvu.2 hPc
      (fun w hw => (mem_nonNbr.mp (nonNbr_subset hw)).2)
      (fun w hw => (mem_nonNbr.mp hw).2)).2 x hxP
    omega
  · have hM4card : (M \ D3).card = 4 := by
      rw [card_sdiff_sub (filter_subset _ M), hMcard, hd6]
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (M \ D3).card)
    have hwM : w ∈ M := (mem_sdiff.mp hw).1
    have hw_notD : w ∉ D3 := (mem_sdiff.mp hw).2
    have hw4 : (nbr C M w).card = 4 := by
      have h3 := hMdeg_ge3 w hwM
      have h4 := hMdeg_le4 w hwM
      have hne3 : (nbr C M w).card ≠ 3 := fun h => hw_notD (mem_filter.mpr ⟨hwM, h⟩)
      omega
    have hsub : nbr C M w ⊆ (M \ D3).erase w := by
      intro z hz
      rw [mem_nbr] at hz
      refine mem_erase.mpr ⟨hz.2.ne.symm, mem_sdiff.mpr ⟨hz.1, fun hzD => ?_⟩⟩
      have hz_eq : nbr C D3 z = nbr C M z := eq_of_subset_of_card_le
        (nbr_mono (filter_subset _ M))
        (by have hge := hdeg_D3 z hzD; rw [(mem_filter.mp hzD).2]; omega)
      have hw_in : w ∈ nbr C D3 z := hz_eq.symm ▸ mem_nbr.mpr ⟨hwM, hz.2.symm⟩
      exact hw_notD (mem_nbr.mp hw_in).1
    have hle3 : (nbr C M w).card ≤ 3 := by
      have := card_le_card hsub
      rw [card_erase_of_mem hw, hM4card] at this
      exact this
    omega

theorem main_proof (hC : C.CliqueFree 3) : templateG ⊑ Cᶜ := by
  by_contra hno
  have hdeg45 := deg_in_four_five hC hno
  let S4 := (univ : Finset V).filter (fun x => (nbr C univ x).card = 4)
  let S5 := (univ : Finset V).filter (fun x => (nbr C univ x).card = 5)
  have hS45 : S4.card + S5.card = 15 := by
    have hdisj : Disjoint S4 S5 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S4 ∪ S5 = univ := by
      ext x
      simp only [S4, S5, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact hdeg45 x
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc
    exact hc
  have hsum_deg : twiceEdges C univ = 4 * S4.card + 5 * S5.card := by
    have hdisj : Disjoint S4 S5 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S4 ∪ S5 = univ := by
      ext x; simp only [S4, S5, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hdeg45 x
    rw [twiceEdges, ← hun, sum_union hdisj]
    have h1 : ∑ x ∈ S4, (nbr C univ x).card = 4 * S4.card := by
      have : ∑ x ∈ S4, (nbr C univ x).card = ∑ _x ∈ S4, 4 :=
        sum_congr rfl fun x hx => (mem_filter.mp hx).2
      rw [this, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ x ∈ S5, (nbr C univ x).card = 5 * S5.card := by
      have : ∑ x ∈ S5, (nbr C univ x).card = ∑ _x ∈ S5, 5 :=
        sum_congr rfl fun x hx => (mem_filter.mp hx).2
      rw [this, sum_const, smul_eq_mul, mul_comm]
    rw [hun, h1, h2]
  have hS4_pos : 0 < S4.card := by
    obtain ⟨m, hm⟩ := even_twiceEdges (C := C) univ
    omega
  have hS4_closed : ∀ v ∈ S4, nbr C univ v ⊆ S4 ∧ Disjoint (nonNbr C univ v) S4 := by
    intro v hvS4
    have hv4 : (nbr C univ v).card = 4 := (mem_filter.mp hvS4).2
    let Nv := nbr C univ v
    let M := nonNbr C univ v
    let D3 := M.filter (fun u => (nbr C M u).card = 3)
    have hα5 := alpha_le_five hC hno
    have hMcard : M.card = 10 := by
      have hc := card_nonNbr_add_nbr (C := C) (S := univ) (x := v) (mem_univ v)
      change M.card + (nbr C univ v).card + 1 = univ.card at hc
      rw [card_univ, Fintype.card_fin, hv4] at hc
      omega
    have hMdeg_le4 : ∀ u ∈ M, (nbr C M u).card ≤ 4 :=
      fun u _ => card_nbr_le_of_alpha_nonNbr hC hα5 u
    have hMdeg_ge3 : ∀ u ∈ M, 3 ≤ (nbr C M u).card := by
      intro u hu
      have hvu := (mem_nonNbr.mp hu).2
      have hP6 : (nonNbr C M u).card ≤ 6 := card_common_nonNbr_le6 hC hno hvu.1.symm hvu.2
      have hc := card_nonNbr_add_nbr (C := C) (S := M) (x := u) hu
      omega
    have hNv_M : ∑ w ∈ Nv, (nbr C M w).card = 12 + (Nv ∩ S5).card := by
      have hstep : ∀ w ∈ Nv, (nbr C M w).card = 3 + if w ∈ S5 then 1 else 0 := by
        intro w hw
        have hvw : C.Adj v w := (mem_nbr.mp hw).2
        have heq : nbr C univ w = insert v (nbr C M w) := by
          ext z
          simp only [mem_nbr, mem_univ, true_and, mem_insert, M, mem_nonNbr]
          constructor
          · intro hwz
            by_cases hzv : z = v
            · exact Or.inl hzv
            · exact Or.inr ⟨⟨hzv, fun hvz => no_triangle hC hvw hvz hwz⟩, hwz⟩
          · rintro (rfl | ⟨_, hwz⟩)
            · exact hvw.symm
            · exact hwz
        have hv_not : v ∉ nbr C M w := fun h => (mem_nonNbr.mp (mem_nbr.mp h).1).2.1 rfl
        have hc := congrArg Finset.card heq
        rw [card_insert_of_notMem hv_not] at hc
        rcases hdeg45 w with h4 | h5
        · have : w ∉ S5 := fun h => by have := (mem_filter.mp h).2; omega
          simp only [this, ↓reduceIte]; omega
        · have : w ∈ S5 := mem_filter.mpr ⟨mem_univ w, h5⟩
          simp only [this, ↓reduceIte]; omega
      rw [sum_congr rfl hstep, Finset.sum_add_distrib, sum_const, hv4, smul_eq_mul]
      have hfilt : ∑ w ∈ Nv, (if w ∈ S5 then 1 else 0) = (Nv ∩ S5).card := by
        rw [← card_filter]
        rfl
      rw [hfilt]
    have hM_Nv : ∑ x ∈ M, (nbr C Nv x).card + (M ∩ S4).card = 10 + D3.card := by
      have hstep : ∀ x ∈ M, (nbr C Nv x).card + (if x ∈ S4 then 1 else 0) =
          1 + (if x ∈ D3 then 1 else 0) := by
        intro x hx
        have hvx := (mem_nonNbr.mp hx).2
        have hdisj : Disjoint (nbr C M x) (nbr C Nv x) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (mem_nonNbr.mp (mem_nbr.mp hz1).1).2.2 (mem_nbr.mp (mem_nbr.mp hz2).1).2
        have heq : nbr C univ x = nbr C M x ∪ nbr C Nv x := by
          ext z
          simp only [mem_nbr, mem_univ, true_and, mem_union, M, Nv, mem_nonNbr]
          constructor
          · intro hxz
            have hzv : z ≠ v := fun h => hvx.2 (h ▸ hxz.symm)
            by_cases hvz : C.Adj v z
            · exact Or.inr ⟨hvz, hxz⟩
            · exact Or.inl ⟨⟨hzv, hvz⟩, hxz⟩
          · rintro (⟨_, hxz⟩ | ⟨_, hxz⟩) <;> exact hxz
        have hc := congrArg Finset.card heq
        rw [card_union_of_disjoint hdisj] at hc
        have h3 := hMdeg_ge3 x hx
        have h4 := hMdeg_le4 x hx
        rcases hdeg45 x with hx4 | hx5 <;> by_cases hx3 : (nbr C M x).card = 3
        · have hS : x ∈ S4 := mem_filter.mpr ⟨mem_univ x, hx4⟩
          have hD : x ∈ D3 := mem_filter.mpr ⟨hx, hx3⟩
          simp only [hS, hD, ↓reduceIte]; omega
        · have hS : x ∈ S4 := mem_filter.mpr ⟨mem_univ x, hx4⟩
          have hD : x ∉ D3 := fun h => hx3 (mem_filter.mp h).2
          simp only [hS, hD, ↓reduceIte]; omega
        · have hS : x ∉ S4 := fun h => by have := (mem_filter.mp h).2; omega
          have hD : x ∈ D3 := mem_filter.mpr ⟨hx, hx3⟩
          simp only [hS, hD, ↓reduceIte]; omega
        · have hS : x ∉ S4 := fun h => by have := (mem_filter.mp h).2; omega
          have hD : x ∉ D3 := fun h => hx3 (mem_filter.mp h).2
          simp only [hS, hD, ↓reduceIte]; omega
      have hsum := sum_congr rfl hstep
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const, hMcard, smul_eq_mul, mul_one] at hsum
      have h1 : ∑ x ∈ M, (if x ∈ S4 then 1 else 0) = (M ∩ S4).card := by
        rw [← card_filter]
        rfl
      have h2 : ∑ x ∈ M, (if x ∈ D3 then 1 else 0) = D3.card := by
        rw [← card_filter]; congr 1; ext x; simp [D3]
      rw [h1, h2] at hsum
      exact hsum
    have hD3_le2 : D3.card ≤ 2 := card_deg3_in_M_le2 hC hno hv4
    have hcomm := sum_nbr_comm (C := C) Nv M
    have hNvS5_zero : (Nv ∩ S5).card = 0 := by omega
    have hMS4_zero : (M ∩ S4).card = 0 := by omega
    constructor
    · intro w hw
      rcases hdeg45 w with h4 | h5
      · exact mem_filter.mpr ⟨mem_univ w, h4⟩
      · have hw5 : w ∈ S5 := mem_filter.mpr ⟨mem_univ w, h5⟩
        exact (notMem_empty w (card_eq_zero.mp hNvS5_zero ▸ mem_inter.mpr ⟨hw, hw5⟩)).elim
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hMS4_zero)
  obtain ⟨v, hvS4⟩ := card_pos.mp hS4_pos
  have hv4 : (nbr C univ v).card = 4 := (mem_filter.mp hvS4).2
  obtain ⟨w, hwNv⟩ := card_pos.mp (by omega : 0 < (nbr C univ v).card)
  have ⟨hNvS4, hMdisj⟩ := hS4_closed v hvS4
  have hwS4 : w ∈ S4 := hNvS4 hwNv
  have ⟨hNwS4, _⟩ := hS4_closed w hwS4
  have hsub_v : nbr C univ w ⊆ {v} := by
    intro z hz
    rw [mem_singleton]
    by_contra hzv
    have hzS4 : z ∈ S4 := hNwS4 hz
    have hzn : z ∉ nbr C univ v := fun h =>
      nbr_isIndep hC univ v w hwNv z h (mem_nbr.mp hz).2
    have hzM : z ∈ nonNbr C univ v :=
      mem_nonNbr.mpr ⟨mem_univ z, hzv, fun hvz => hzn (mem_nbr.mpr ⟨mem_univ z, hvz⟩)⟩
    exact Finset.disjoint_left.mp hMdisj hzM hzS4
  have hw_le1 : (nbr C univ w).card ≤ 1 := (card_le_card hsub_v).trans (by simp)
  have hw4 : (nbr C univ w).card = 4 := (mem_filter.mp hwS4).2
  omega

end DegreeCounting

end OMA.Erdos1182H4

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H4 := by
  intro C hC
  classical
  exact OMA.Erdos1182H4.main_proof hC
