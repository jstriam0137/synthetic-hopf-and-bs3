(** Additivity of the Thom isomorphism on representatives. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpace.Coherent Homotopy.HSpace.Moduli Homotopy.HSpace.Pointwise.
Require Import ThomCup ThomOrientation ThomIsomorphism.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section Additivity.
  Context `{Univalence}.

  Local Definition rigid_product (i : trunc_index) (X : pType)
    (c : IsConnected (Tr i.+1) X) (c0 : IsConnected (Tr 0) X)
    (t : IsTrunc i.+2 X) (P Q : IsCohHSpace X)
    : @hspace_op X (@ishspace_cohhspace _ P) ==
      @hspace_op X (@ishspace_cohhspace _ Q).
  Proof.
    destruct P as [[m l r] cm], Q as [[n l' r'] cn].
    change (l (point X) = r (point X)) in cm.
    change (l' (point X) = r' (point X)) in cn.
    intro x. apply path_forall. intro y.
    refine ((isconn_wedge_incl (m := -1) (n := i) (point X) (point X)
      (fun u v => m u v = n u v) (fun v => l v @ (l' v)^)
      (fun u => r u @ (r' u)^) (ap011 (fun p q => p @ q^) cm cn)).1 x y).
  Defined.

  Definition rigid_equivalence_additive (i : trunc_index) {X Y : pType}
    (c : IsConnected (Tr i.+1) X) (c0 : IsConnected (Tr 0) X)
    (t : IsTrunc i.+2 X) (P : IsCohHSpace X) (Q : IsCohHSpace Y)
    (f : X <~>* Y) (x y : X)
    : f (@hspace_op _ (@ishspace_cohhspace _ P) x y) = @hspace_op _ (@ishspace_cohhspace _ Q) (f x) (f y).
  Proof.
    pose (Q' := @iscohhspace_equiv_cohhspace _ _ Q f).
    exact (ap f (ap10 (rigid_product i X c c0 t P Q' x) y) @ eisretr f _).
  Defined.

  Definition rigid_map_additive (i : trunc_index) {X Y : pType}
    (c : IsConnected (Tr i.+1) X) (c0 : IsConnected (Tr 0) X)
    (t : IsTrunc i.+2 Y) (P : IsCohHSpace X) (Q : IsCohHSpace Y)
    (f : X ->* Y) (x y : X)
    : f (@hspace_op _ (@ishspace_cohhspace _ P) x y) = @hspace_op _ (@ishspace_cohhspace _ Q) (f x) (f y).
  Proof.
    destruct X as [X x0], Y as [Y y0], f as [f fp]. cbn in fp.
    change (X -> Y) in f. change (IsTrunc i.+2 Y) in t.
    change (f (@hspace_op _ (@ishspace_cohhspace _ P) x y) = @hspace_op _ (@ishspace_cohhspace _ Q) (f x) (f y)).
    revert Q. destruct fp; intro Q.
    destruct P as [[m l r] cm], Q as [[n l' r'] cn].
    change (l x0 = r x0) in cm. change (l' (f x0) = r' (f x0)) in cn.
    refine ((isconn_wedge_incl (m := -1) (n := i) x0 x0
      (fun u v => f (m u v) = n (f u) (f v)) (fun v => ap f (l v) @ (l' (f v))^)
      (fun u => ap f (r u) @ (r' (f u))^) (ap011 (fun p q => ap f p @ q^) cm cn)).1 x y).
  Defined.

  Definition thom_fibre_inclusion {A B : Type} (p : A -> B) (b : B)
    : [Susp (hfiber p b), North] ->* cone_pointed p.
  Proof.
    refine (Build_pMap (Susp_rec (pushl tt) (pushr b) _) 1).
    intros [a r]. exact (pglue a @ ap pushr r).
  Defined.

  Definition restriction_assemble {A B : Type} (p : A -> B) (Y : pType)
    (u : forall b, fibre_representatives Y (hfiber p b)) (b : B)
    : assemble_thom_representative p u o* thom_fibre_inclusion p b = u b.
  Proof.
    apply path_pforall. srapply Build_pHomotopy.
    - snapply Susp_ind_FlFr.
      + exact (point_eq (u b))^.
      + reflexivity.
      + intros [a r]. destruct r.
        change (ap (fun z => assemble_thom_representative p u (thom_fibre_inclusion p (p a) z)) (merid (a;1)) @ 1 = (point_eq (u (p a)))^ @ ap (u (p a)) (merid (a;1))).
        rewrite (ap_compose (thom_fibre_inclusion p (p a)) (assemble_thom_representative p u)).
        unfold thom_fibre_inclusion. cbn beta. rewrite Susp_rec_beta_merid, concat_p1, concat_p1.
        exact (Pushout_rec_beta_pglue Y (fun _ : Unit => point Y) (fun b => u b South)
          (fun a0 => (point_eq (u (p a0)))^ @ ap (u (p a0)) (merid (a0;1))) a).
    - symmetry; apply concat_1p.
  Defined.

  Definition equiv_thom_restriction {A B : Type} (p : A -> B) (Y : pType) :
    (cone_pointed p ->* Y) <~> (forall b, fibre_representatives Y (hfiber p b)).
  Proof.
    refine (equiv_homotopic_inverse (equiv_assemble_thom p Y)^-1%equiv
      (g := assemble_thom_representative p) _ (fun _ => 1)).
    intro g. symmetry. refine (_ @ (ap (fun u b => u o* thom_fibre_inclusion p b)
      (eisretr (equiv_assemble_thom p Y) g))).
    apply path_forall; intro b. symmetry; apply restriction_assemble.
  Defined.

  Definition pointed_function_add (Q : pType) (C : IsCohHSpace Q) (X : pType)
    : IsCohHSpace (X ->** Q) :=
    Build_IsCohHSpace _ (@ishspace_pmap _ Q X _ (@iscoherent_cohhspace Q C))
      (@iscoherent_hspace_pmap _ Q X _ (@iscoherent_cohhspace Q C)).

  Local Definition pmul {Q : pType} (C : IsCohHSpace Q) {X : pType} :=
    @hspace_op _ (@ishspace_cohhspace _ (pointed_function_add Q C X)).

  Definition restrict_pointwise_add {Q X X' : pType} (C : IsCohHSpace Q)
    (f g : X ->* Q) (l : X' ->* X)
    : pmul C f g o* l = pmul C (f o* l) (g o* l).
  Proof.
    apply path_pforall; srapply Build_pHomotopy.
    - intro x; reflexivity.
    - pelim l f g; cbn. hott_simpl.
  Defined.

  Definition thom_preserves_addition (i : trunc_index) {A B : Type} (p : A -> B)
    {X Y Z : pType} (P : IsCohHSpace X) (Q : IsCohHSpace Z)
    (c : IsConnected (Tr i.+1) X) (c0 : IsConnected (Tr 0) X) (t : IsTrunc i.+2 X)
    (m : X -> Y ->* Z) (u : forall b, fibre_representatives Y (hfiber p b))
    (local_equiv : forall b, IsEquiv (thom_fibre_action p m u b))
    (local_zero : forall b, thom_fibre_action p m u b (point X) = pconst)
    (a b : B -> X)
    : cofiber_cup_action p m (fun s => @hspace_op _ (@ishspace_cohhspace _ P) (a s) (b s))
        (assemble_thom_representative p u) =
      pmul Q (cofiber_cup_action p m a (assemble_thom_representative p u))
        (cofiber_cup_action p m b (assemble_thom_representative p u)).
  Proof.
    rewrite <- !assemble_thom_action.
    apply (equiv_inj (equiv_thom_restriction p Z)).
    apply path_forall; intro s.
    match goal with |- ?F ?g s = ?F ?h s =>
      change (g o* thom_fibre_inclusion p s = h o* thom_fibre_inclusion p s) end.
    rewrite restriction_assemble, restrict_pointwise_add, !restriction_assemble.
    pose (f := @Build_pEquiv' X ([Susp (hfiber p s), North] ->** Z)
      (Build_Equiv _ _ _ (local_equiv s)) (local_zero s)).
    exact (rigid_equivalence_additive i c c0 t P (pointed_function_add Z Q _) f (a s) (b s)).
  Defined.
End Additivity.
