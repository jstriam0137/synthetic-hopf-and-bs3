(** The critical suspension and the attaching-map part of the kernel calculation.
    Group elements are pointed set truncations of iterated loop spaces. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Limits.Pullback
  Colimits.Pushout Spaces.Spheres Spaces.Nat.Core Homotopy.BlakersMassey
  Homotopy.HomotopyGroup Homotopy.ExactSequence Homotopy.Suspension.
From HoTT.WildCat Require Import Core Equiv.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Suspension.
  Context `{Univalence}.
  Definition critical_index (k : nat) :
    (nat_to_trunc_index k +2+ nat_to_trunc_index k)%trunc =
      nat_to_trunc_index (k+k.+2).
  Proof.
    assert (add : forall a b : nat, (nat_to_trunc_index a +2+ nat_to_trunc_index b)%trunc =
          nat_to_trunc_index (a + b.+2)).
    { induction a; intro b; [reflexivity | exact (ap trunc_S (IHa b))]. }
    apply add.
  Defined.

  Definition critical_suspension (k : nat) :
    pPi (S (k+k.+2)) (psphere k.+2) ->* pPi (S (S (k+k.+2))) (psphere k.+3) :=
    (pi_loops (S (k+k.+2)) (psphere k.+3))^-1* o*
      fmap (pPi (S (k+k.+2))) (loop_susp_unit (psphere k.+2)).

  Definition critical_suspension_surjective (k : nat) :
    IsSurjection (critical_suspension k).
  Proof.
    unfold critical_suspension.
    refine (@conn_map_compose (Tr (-1)) _ _ _ _ _ _ _).
    - apply issurj_pi_connmap. rewrite <- critical_index.
      exact (@conn_map_loop_susp_unit _ k (psphere k.+2) (isconnected_sn k)).
  Defined.

  Section Attachment.
    Context {A B : pType} (f : A ->* B).
    Local Notation C := ([Pushout (const_tt A) f, pushl tt] : pType).
    Definition attach_bottom : B ->* C :=
      Build_pMap pushr ((ap pushr (point_eq f))^ @ (pglue (point A))^).

    Definition attach_null : IsComplex f attach_bottom.
    Proof.
      snapply Build_pHomotopy.
      - intro a; exact (pglue a)^.
      - cbn. rewrite concat_p1, concat_p_pp, concat_pV, concat_1p. reflexivity.
    Defined.

    Definition attach_gap := cxfib attach_null.

    Definition attach_gap_connected (k : nat) (ca : IsConnected (Tr k.+1) A)
      (cb : IsConnected (Tr 1) B) : IsConnMap (Tr k.+1) attach_gap.
    Proof.
      assert (down : forall n : nat, IsConnected (Tr n) A -> IsConnected (Tr 0) A).
      { induction n as [|n ih]; intro c; [exact c | exact (ih (@isconnected_pred n A c))]. }
      pose (bf := @isconnmap_isconnected _ 0 A B (down (S k) ca) cb f).
      pose (cg := @conn_map_to_unit_isconnected (Tr k.+1) A ca).
      refine (@conn_map_compose (Tr k.+1) _ _ _
        (pullback_corec (pglue (f:=const_tt A) (g:=f)))
        (equiv_pullback_unit_hfiber' _ _) _ _).
      - exact (@blakers_massey_po _ k 0 _ _ _ (const_tt A) f cg bf).
    Defined.

    Definition attachment_kernel_lift (k : nat) (ca : IsConnected (Tr k.+1) A)
      (cb : IsConnected (Tr 1) B) (x : pPi k.+2 B)
      (vanishes : fmap (pPi k.+2) attach_bottom x = point _) :
      merely (hfiber (fmap (pPi k.+2) f) x).
    Proof.
      pose (n := S (S k)).
      pose (F := pfiber attach_bottom).
      pose (i := pfib attach_bottom).
      pose (ie := @isexact_iterated_loops F B C i attach_bottom
                    (isexact_pfib attach_bottom) n).
      pose (te := @isexact_ptr_purely _ (-1) _ _ _ _ _ ie).
      pose (lift := @isexact_preimage (Tr (-1)) _ _ _ _ _ te x vanishes).
      refine (Trunc_rec _ lift). intros [y q].
      pose (onto := @issurj_pi_connmap _ (S k) A F attach_gap (attach_gap_connected k ca cb)).
      refine (Trunc_rec _ (center (Tr (-1) (hfiber (fmap (pPi n) attach_gap) y)))).
      intros [z r].
      refine (tr (z; _ @ ap (fmap (pPi n) i) r @ q)).
      refine ((fmap2 (pPi n) (pfib_cxfib attach_null) z)^ @ _).
      exact (fmap_comp (pPi n) attach_gap i z).
    Defined.
  End Attachment.
End Suspension.
