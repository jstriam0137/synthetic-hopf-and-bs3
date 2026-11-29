(** Constant ordinary cochains on a principal region.
    The proof uses relevant certificates and the ordinary expansion theorem. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.Regions Cochains.TerminalField Cochains.SectionExpansion.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Section Principal.
  Context `{Funext} {Cell : Type0} (proper inclusive : Cell -> Cell -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : Cell -> nat)
    (ident : forall p, inclusive p p)
    (trans : forall a b c, inclusive a b -> proper b c -> proper a c)
    (U : Cell -> Type0) {propU : forall q, IsHProp (U q)} (p : Cell)
    {propFaces : forall q, IsHProp (proper q p)}
    (here : certificate inclusive U p)
    (classify : forall q, U q -> (q = p) + proper q p)
    (strict : forall q, proper q p -> rank q < rank p)
    (decide_face : forall q, Decidable (proper q p)) (X : Type0).
  Local Existing Instances propU propFaces.
  Local Notation W := (proper_region proper p).
  Local Notation incl := (include_faces proper inclusive weaken here).
  Local Notation mem := (certificate inclusive U).

  Local Definition decide_below (q : Cell) : Decidable (certificate inclusive W q)
    := certificate_decision inclusive W ident
         (fun a b h f => trans a b p h f) q (decide_face q).

  Local Definition earlier_cells k (rk : rank p = k)
    : forall q, rank q < k -> mem q -> certificate inclusive W q.
  Proof.
    intros q h u. destruct (classify q (u q (ident q))) as [e|f].
    - destruct e. destruct rk. destruct (lt_irrefl _ h).
    - exact (fun a v => trans a q p v f).
  Defined.

  Local Definition top_only k (rk : rank p = k)
    : forall q, rank q = k -> mem q -> q = p.
  Proof.
    intros q h u. destruct (classify q (u q (ident q))) as [e|f]; [exact e|].
    pose (l := strict q f). rewrite rk, h in l. exact (Empty_rec (lt_irrefl _ l)).
  Defined.

  Local Definition above_top k (smaller : rank p < k)
    : forall q, rank q = k -> mem q -> Empty.
  Proof.
    intros q h u. destruct (classify q (u q (ident q))) as [e|f].
    - destruct e. rewrite h in smaller. exact (lt_irrefl _ smaller).
    - pose (l := lt_trans (strict q f) smaller). rewrite h in l. exact (lt_irrefl _ l).
  Defined.

  Local Definition at_or_before (n k : nat) (h : n < S k) : (n = k) + (n < k).
  Proof.
    destruct (leq_dichotomy (S n) k) as [lt|le]; [exact (inr lt)|].
    left. exact (leq_antisym (leq_pred' h) (leq_pred' le)).
  Defined.

  Local Definition principal0 (h : rank p < 0%nat)
    : IsEquiv (@const0 Cell U X) := Empty_rec (not_lt_zero_r _ h).

  Local Ltac principal_step k res_all const_all restr prev_principal :=
    let M := fresh "M" in let same := fresh "same" in let earlier := fresh "earlier" in
    intro M; destruct (at_or_before _ _ M) as [same|earlier];
    [ let E := fresh "top_eval" in let R := fresh "res_equiv" in
      let res := constr:(res_all W U incl X) in
      assert (R : IsEquiv res);
      [ first [apply isequiv_contr_contr
              | exact (restr (same_lower_cells proper inclusive weaken rank
                  W U X (earlier_cells _ same))) ]
      | pose (E := @principal_top _ Cell rank mem
          (fun q => certificate_hprop inclusive U q) p _ same here
          (top_only _ same) _ _ X res R (const_all W X)
          (fun s q (_ : rank q = k) u => {x : X &
            res_all (proper_region proper q) U (include_faces proper inclusive weaken u) X s =
            const_all (proper_region proper q) X x}) (fun _ => equiv_idmap _));
        lazymatch goal with |- IsEquiv ?fn =>
          refine (@cancelL_isequiv _ _ _ E fn (equiv_isequiv E) _);
          change (IsEquiv (idmap : X -> X)); exact _
        end ]
    | lazymatch goal with |- IsEquiv ?fn =>
        refine (@cancelL_isequiv _ _ _ pr1 fn _ _);
        [ refine (@isequiv_pr1_contr _ _ _); intro s;
          exact (vacant_fields (fun q => rank q = k) mem (above_top k earlier) _)
        | exact (prev_principal earlier) ]
      end ].

  Definition principal1 : rank p < 1 ->
    IsEquiv (@const1 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 0%nat (@res0 Cell) (@const0 Cell)
      tt principal0.
  Qed.

  Definition principal2 : rank p < 2 ->
    IsEquiv (@const2 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 1%nat (@res1 Cell proper inclusive weaken rank) (@const1 Cell proper inclusive weaken rank)
      (relative_restriction1 proper inclusive weaken rank W U incl decide_below X) principal1.
  Qed.

  Definition principal3 : rank p < 3 ->
    IsEquiv (@const3 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 2%nat (@res2 Cell proper inclusive weaken rank) (@const2 Cell proper inclusive weaken rank)
      (relative_restriction2 proper inclusive weaken rank W U incl decide_below X) principal2.
  Qed.

  Definition principal4 : rank p < 4 ->
    IsEquiv (@const4 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 3%nat (@res3 Cell proper inclusive weaken rank) (@const3 Cell proper inclusive weaken rank)
      (relative_restriction3 proper inclusive weaken rank W U incl decide_below X) principal3.
  Qed.

  Definition principal5 : rank p < 5 ->
    IsEquiv (@const5 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 4%nat (@res4 Cell proper inclusive weaken rank) (@const4 Cell proper inclusive weaken rank)
      (relative_restriction4 proper inclusive weaken rank W U incl decide_below X) principal4.
  Qed.

  Definition principal6 : rank p < 6 ->
    IsEquiv (@const6 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 5%nat (@res5 Cell proper inclusive weaken rank) (@const5 Cell proper inclusive weaken rank)
      (relative_restriction5 proper inclusive weaken rank W U incl decide_below X) principal5.
  Qed.

  Definition principal7 : rank p < 7 ->
    IsEquiv (@const7 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 6%nat (@res6 Cell proper inclusive weaken rank) (@const6 Cell proper inclusive weaken rank)
      (relative_restriction6 proper inclusive weaken rank W U incl decide_below X) principal6.
  Qed.

  Definition principal8 : rank p < 8 ->
    IsEquiv (@const8 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 7%nat (@res7 Cell proper inclusive weaken rank) (@const7 Cell proper inclusive weaken rank)
      (relative_restriction7 proper inclusive weaken rank W U incl decide_below X) principal7.
  Qed.

  Definition principal9 : rank p < 9 ->
    IsEquiv (@const9 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 8%nat (@res8 Cell proper inclusive weaken rank) (@const8 Cell proper inclusive weaken rank)
      (relative_restriction8 proper inclusive weaken rank W U incl decide_below X) principal8.
  Qed.

  Definition principal10 : rank p < 10 ->
    IsEquiv (@const10 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 9%nat (@res9 Cell proper inclusive weaken rank) (@const9 Cell proper inclusive weaken rank)
      (relative_restriction9 proper inclusive weaken rank W U incl decide_below X) principal9.
  Qed.

  Definition principal11 : rank p < 11 ->
    IsEquiv (@const11 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 10%nat (@res10 Cell proper inclusive weaken rank) (@const10 Cell proper inclusive weaken rank)
      (relative_restriction10 proper inclusive weaken rank W U incl decide_below X) principal10.
  Qed.

  Definition principal12 : rank p < 12 ->
    IsEquiv (@const12 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 11%nat (@res11 Cell proper inclusive weaken rank) (@const11 Cell proper inclusive weaken rank)
      (relative_restriction11 proper inclusive weaken rank W U incl decide_below X) principal11.
  Qed.

  Definition principal13 : rank p < 13 ->
    IsEquiv (@const13 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 12%nat (@res12 Cell proper inclusive weaken rank) (@const12 Cell proper inclusive weaken rank)
      (relative_restriction12 proper inclusive weaken rank W U incl decide_below X) principal12.
  Qed.

  Definition principal14 : rank p < 14 ->
    IsEquiv (@const14 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 13%nat (@res13 Cell proper inclusive weaken rank) (@const13 Cell proper inclusive weaken rank)
      (relative_restriction13 proper inclusive weaken rank W U incl decide_below X) principal13.
  Qed.

  Definition principal15 : rank p < 15 ->
    IsEquiv (@const15 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 14%nat (@res14 Cell proper inclusive weaken rank) (@const14 Cell proper inclusive weaken rank)
      (relative_restriction14 proper inclusive weaken rank W U incl decide_below X) principal14.
  Qed.

  Definition principal16 : rank p < 16 ->
    IsEquiv (@const16 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 15%nat (@res15 Cell proper inclusive weaken rank) (@const15 Cell proper inclusive weaken rank)
      (relative_restriction15 proper inclusive weaken rank W U incl decide_below X) principal15.
  Qed.

  Definition principal17 : rank p < 17 ->
    IsEquiv (@const17 Cell proper inclusive weaken rank U X).
  Proof.
    principal_step 16%nat (@res16 Cell proper inclusive weaken rank) (@const16 Cell proper inclusive weaken rank)
      (relative_restriction16 proper inclusive weaken rank W U incl decide_below X) principal16.
  Qed.

End Principal.

