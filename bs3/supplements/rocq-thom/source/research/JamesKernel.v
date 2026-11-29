(** The critical kernel via excision for the defining pushout of the second James stage. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Limits.Pullback
  Colimits.Pushout Spaces.Spheres Spaces.Nat.Core Homotopy.Wedge Homotopy.BlakersMassey
  Homotopy.HomotopyGroup Homotopy.ExactSequence Homotopy.Suspension.
From HoTT.WildCat Require Import Core Equiv.
From JamesStage Require Import JamesTwo.
From HopfResearch Require Import SuspensionKernel.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section FiberExcision.
  Context `{Univalence} (m : trunc_index) {A B C D : Type}
    {f : A -> B} {g : C -> D} {h : A -> C} {t : B -> D}
    (p : t o f == g o h)
    (exc : IsConnMap (Tr m) (pullback_corec p)).
  Definition fiber_excision (b : B) : IsConnMap (Tr m) (functor_hfiber p b).
  Proof.
    intros [c q].
    refine (transport (fun v => IsConnected (Tr m) (hfiber (functor_hfiber p b) (c;v)))
              (inv_V q) _).
    exact (isconnected_equiv (Tr m) _ (hfiber_pullback_corec p b c q^) (exc _)).
  Defined.
  Definition fiber_excision_at (b : B) {d : D} (q : t b = d) :
    IsConnMap (Tr m) (functor_hfiber2 p q).
  Proof.
    destruct q.
    refine (conn_map_homotopic (Tr m) (functor_hfiber p b) _ _ (fiber_excision b)).
    intros [a u]. apply (ap (fun v => (h a;v) : hfiber g (t b))).
    exact (concat_p1 _)^.
  Defined.
End FiberExcision.

Section Kernel.
  Context `{Univalence} (A : pType).
  Definition j2_above : (A * A) ->* j2_pointed A :=
    Build_pMap pushl (word_right (point A)).
  Definition j2_square : j2_above o* wedge_incl A A ==* j2_bottom A o* jfold A.
  Proof.
    snapply Build_pHomotopy.
    - exact (pglue (f:=wedge_incl A A) (g:=jfold A)).
    - cbn. rewrite !concat_1p, !concat_p1.
      reflexivity.
  Defined.
  Definition j2_gap := functor_pfiber j2_square.
  Definition j2_gap_connected (m : nat) (wc : IsConnMap (Tr m) (wedge_incl A A))
    (ac : IsConnected (Tr 1) A) : IsConnMap (Tr m) j2_gap.
  Proof.
    pose (wa := @isconnected_wedge _ 0 A A (@isconnected_pred 0 A ac)
                 (@isconnected_pred 0 A ac)).
    pose (fc := @isconnmap_isconnected _ 0 _ _ wa ac (jfold A)).
    exact (fiber_excision_at m j2_square
       (@blakers_massey_po' _ m (-1) _ _ _ (wedge_incl A A) (jfold A) wc fc)
       (point A,point A) (point_eq j2_above)).
  Defined.
End Kernel.

Section Critical.
  Context `{Univalence} (k : nat).
  Local Notation A := (psphere@{Set} k.+2).
  Local Notation r := ((k+k.+2)%nat).
  Local Notation n := (S r).
  Local Notation P := (pPi@{Set _} n).

  Definition james_boundary : pfiber (wedge_incl A A) ->* A :=
    jfold A o* pfib (wedge_incl A A).
  Definition james_boundary_square :
    james_boundary ==* pfib (j2_bottom A) o* j2_gap A :=
    square_functor_pfiber (j2_square A).

  Definition james_sphere_gap_connected : IsConnMap (Tr r) (j2_gap A).
  Proof.
    apply j2_gap_connected.
    - rewrite <- critical_index.
      exact (@conn_map_wedge_incl _ k k A A (isconnected_sn k) (isconnected_sn k)).
    - assert (down : forall (a : nat) (X : Type), IsConnected (Tr a.+1) X -> IsConnected (Tr 1) X).
      { induction a as [|a ih]; intros X c; [exact c | exact (ih X (@isconnected_pred a.+1 X c))]. }
      exact (down k _ (isconnected_sn k)).
  Defined.

  Definition critical_factor (x : P A) :
    critical_suspension k x =
    (pi_loops n (psphere k.+3))^-1* (fmap P (j2_loop A) (fmap P (j2_bottom A) x)).
  Proof.
    apply (ap ((pi_loops n (psphere k.+3))^-1* : _ ->* _)).
    exact ((fmap2 P (j2_loop_bottom A) x)^ @ fmap_comp P (j2_bottom A) (j2_loop A) x).
  Defined.

  Definition critical_vanish_bottom (x : P A) (v : critical_suspension k x = point _) :
    fmap P (j2_bottom A) x = point _.
  Proof.
    pose (l := fmap P (j2_loop A)).
    pose (e := (pi_loops n (psphere k.+3))^-1*).
    apply (@equiv_inj _ _ l (j2_sphere_pi k)).
    apply (@equiv_inj _ _ e _).
    exact ((critical_factor x)^ @ v @ (point_eq (e o* l))^).
  Defined.

  Definition critical_kernel_boundary (x : P A) (v : critical_suspension k x = point _) :
    merely (hfiber (fmap P james_boundary) x).
  Proof.
    pose (i := pfib (j2_bottom A)).
    pose (ie := @isexact_iterated_loops _ _ _ i (j2_bottom A) (isexact_pfib (j2_bottom A)) n).
    pose (te := @isexact_ptr_purely _ (-1) _ _ _ _ _ ie).
    refine (Trunc_rec _ (@isexact_preimage (Tr (-1)) _ _ _ _ _ te x (critical_vanish_bottom x v))).
    intros [y p].
    pose (onto := @issurj_pi_connmap _ r _ _ (j2_gap A) james_sphere_gap_connected).
    refine (Trunc_rec _ (center (Tr (-1) (hfiber (fmap P (j2_gap A)) y)))).
    intros [z q]. refine (tr (z; _ @ ap (fmap P i) q @ p)).
    exact (fmap2 P james_boundary_square z @ fmap_comp P (j2_gap A) i z).
  Defined.

  Definition critical_boundary_vanish (z : P (pfiber (wedge_incl A A))) :
    critical_suspension k (fmap P james_boundary z) = point _.
  Proof.
    pose (b := j2_bottom A). pose (l := fmap P (j2_loop A)).
    pose (e := (pi_loops n (psphere k.+3))^-1*).
    refine (critical_factor _ @ _ @ point_eq (e o* l)).
    apply (ap (e o l)).
    refine (ap (fmap P b) (fmap2 P james_boundary_square z @
              fmap_comp P (j2_gap A) (pfib b) z) @ _).
    exact (iscomplex_ptr 0 _ _ (iscomplex_iterated_loops (pfib b) b (iscomplex_pfib b) n)
            (fmap P (j2_gap A) z)).
  Defined.
End Critical.
