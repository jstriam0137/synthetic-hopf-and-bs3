(** Sphere mapping spaces and the action of H-space power maps on homotopy groups. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Int Spaces.Spheres
  Spaces.Nat.Core Homotopy.HSpace.Core Homotopy.HomotopyGroup Algebra.Groups.Group.
From HoTT.WildCat Require Import Core Equiv PointedCat.
From HopfResearch Require Import SphereDegree.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** Pointwise multiplication computes the group law on π in every
    positive degree, without any condition on the two unit paths. *)
Local Definition iterated_constant (n : nat) {X Y : pType} :
  fmap (iterated_loops n) (@pconst X Y) ==* pconst.
Proof.
  induction n as [|n h].
  - reflexivity.
  - exact (fmap2 loops h @* fmap_loops_pconst).
Defined.

Local Definition pi_constant (n : nat) {X Y : pType} (z : Pi n.+1 X) :
  fmap (pPi n.+1) (@pconst X Y) z = point _ :=
  fmap2 (pTr 0) (@iterated_constant n.+1 X Y) z @ ptr_functor_pconst 0 z.

Section Pair.
  Context (n : nat) {X Y Z : pType} (z : Pi n.+1 X).
  Local Notation P := (pPi n.+1).
  Local Notation YZ := ([(Y * Z)%type, ispointed_prod]).

  Local Definition project_left (f : X ->* Y) (g : X ->* Z) :
    fmap P pfst (fmap P (pprod_corec X f g) z) = fmap P f z :=
    (fmap_comp P (pprod_corec X f g) pfst z)^ @ fmap2 P (pprod_corec_beta_fst X f g) z.

  Local Definition project_right (f : X ->* Y) (g : X ->* Z) :
    fmap P psnd (fmap P (pprod_corec X f g) z) = fmap P g z :=
    (fmap_comp P (pprod_corec X f g) psnd z)^ @ fmap2 P (pprod_corec_beta_snd X f g) z.

  (** A class on the product splits into the product of the two axes. *)
  Local Definition split_pair (f : X ->* Y) (g : X ->* Z) :
    (fmap P (pprod_corec X f g) z : Pi n.+1 YZ) =
    (fmap P (pprod_corec X f pconst) z : Pi n.+1 YZ) *
    (fmap P (pprod_corec X pconst g) z : Pi n.+1 YZ).
  Proof.
    apply (equiv_inj (grp_iso_pi_prod Y Z (n:=n))).
    refine (_ @ (grp_homo_op (grp_iso_pi_prod Y Z (n:=n)) _ _)^).
    apply path_prod.
    - refine (project_left f g @ (grp_unit_r (fmap P f z : Pi n.+1 Y))^ @ _).
      exact (ap011 (@sg_op (Pi n.+1 Y) _) (project_left f pconst)^
        (project_left pconst g @ pi_constant n z)^).
    - refine (project_right f g @ (grp_unit_l (fmap P g z : Pi n.+1 Z))^ @ _).
      exact (ap011 (@sg_op (Pi n.+1 Z) _) (project_right f pconst @ pi_constant n z)^
        (project_right pconst g)^).
  Defined.
End Pair.

Section Multiplication.
  Context `{Funext} (n : nat) {X Y : pType} (m : IsHSpace Y).
  Local Notation P := (pPi n.+1).
  Local Notation op := (@hspace_op _ m).

  Local Definition multiply : [(Y * Y)%type, ispointed_prod] ->* Y :=
    Build_pMap (fun p => op (fst p) (snd p)) (@hspace_left_identity _ m (point Y)).

  Local Definition product_class (f g k : X ->* Y)
    (h : forall x, k x = op (f x) (g x)) (z : Pi n.+1 X) :
    fmap P k z = fmap P multiply (fmap P (pprod_corec X f g) z).
  Proof.
    refine (_ @ fmap_comp P (pprod_corec X f g) multiply z).
    exact (fmap2 P (@hspace_phomotopy_from_homotopy _ Y X m k
      (multiply o* pprod_corec X f g) h) z).
  Defined.

  Definition pi_pointwise (f g k : X ->* Y)
    (h : forall x, k x = op (f x) (g x)) (z : Pi n.+1 X) :
    (fmap P k z : Pi n.+1 Y) =
    (fmap P f z : Pi n.+1 Y) * (fmap P g z : Pi n.+1 Y).
  Proof.
    refine (product_class f g k h z @ ap (fmap P multiply) (split_pair n z f g) @ _).
    refine (grp_homo_op (fmap (Pi n.+1) multiply) _ _ @ _).
    exact (ap011 (@sg_op (Pi n.+1 Y) _)
      (product_class f pconst f (fun x => (@hspace_right_identity _ m (f x))^) z)^
      (product_class pconst g g (fun x => (@hspace_left_identity _ m (g x))^) z)^).
  Defined.
End Multiplication.

Definition pi3_pointwise `{Funext} {X Y : pType} (m : IsHSpace Y) :=
  @pi_pointwise _ 2 X Y m.

(** Power maps on connected H-spaces. Iterating left translation
    chooses a bracketing and also provides the negative powers.
    No associativity or coherence of the unit paths is required. *)
Section Powers.
  Context `{Univalence} {X : pType} (m : IsHSpace X) (c : IsConnected (Tr 0) X).

  Local Definition translate (x : X) : X <~> X :=
    Build_Equiv _ _ (hspace_op x) (@isequiv_hspace_left_op _ X m c x).

  Definition power_map (k : Int) : X ->* X.
  Proof.
    refine (Build_pMap (fun x : X => int_iter (translate x) k (point X)) _).
    refine (int_iter_invariant k (translate (point X)) (fun y => y = point X)
      _ _ (point X) 1).
    - intro y. exact (fun h => @hspace_left_identity _ m y @ h).
    - intros y h. apply (equiv_inj (translate (point X))).
      exact (eisretr _ y @ h @ (@hspace_left_identity _ m (point X))^).
  Defined.

  Local Definition power_step (k : Int) (n : nat) (z : Pi n.+1 X) :
    (fmap (pPi n.+1) (power_map (int_succ k)) z : Pi n.+1 X) =
    z * (fmap (pPi n.+1) (power_map k) z : Pi n.+1 X).
  Proof.
    refine (pi_pointwise n m pmap_idmap (power_map k) (power_map (int_succ k))
      (fun x => int_iter_succ_l (translate x) k (point X)) z @ _).
    exact (ap (fun a : Pi n.+1 X => a * _) (fmap_id (pPi n.+1) X z)).
  Defined.

  Definition power_map_pi (k : Int) (n : nat) (z : Pi n.+1 X) :
    fmap (pPi n.+1) (power_map k) z = grp_pow z k.
  Proof.
    induction k as [|j ih|j ih].
    - (* The constant map has idempotent image under pointwise multiplication. *)
      pose (p := power_map 0%int).
      pose (a := fmap (pPi n.+1) p z : Pi n.+1 X).
      refine ((grp_cancelL1 (z:=a))^-1 _).
      exact (pi_pointwise n m p p p (fun _ => (@hspace_left_identity _ m (point X))^) z)^.
    - refine (power_step j n z @ _ @ (grp_pow_succ j z)^).
      exact (ap (sg_op z) ih).
    - refine (_ @ (grp_pow_pred (- j)%int z)^).
      apply grp_moveL_Vg.
      refine ((power_step (int_pred (- j)%int) n z)^ @ _).
      rewrite int_pred_succ.
      exact ih.
  Defined.
End Powers.

(** The marked class of a positive-dimensional sphere detects
    pointed homotopy classes of maps into an arbitrary pointed type. *)
Section Detection.
  Context `{Univalence}.

  (** At each successor take the suspension adjoint first. This order
      makes naturality in the target follow from the adjunction. *)
  Local Fixpoint evaluate (n : nat) (X : pType@{Set}) :
    (psphere@{Set} n ->** X) <~>* iterated_loops n X :=
    match n return (psphere@{Set} n ->** X) <~>* iterated_loops n X with
    | O => pmap_from_psphere_iterated_loops 0 X
    | S m => (unfold_iterated_loops' m X)^-1* o*E
              (evaluate m (loops X) o*E loop_susp_adjoint (psphere m) X)
    end.

  Local Definition evaluate_natural (n : nat) {X Y : pType@{Set}}
    (f : psphere@{Set} n ->* X) (g : X ->* Y) :
    evaluate n Y (g o* f) = fmap (iterated_loops n) g (evaluate n X f).
  Proof.
    revert X Y f g. induction n as [|n ih]; intros X Y f g.
    - reflexivity.
    - pose (u := unfold_iterated_loops' n X).
      pose (v := unfold_iterated_loops' n Y).
      apply (equiv_inj v).
      refine (eisretr v _ @ _ @ (unfold_iterated_fmap_loops n g _)^).
      refine (ap (evaluate n (loops Y)) (path_pforall (loop_susp_adjoint_nat_r (psphere n) X Y f g)) @ _).
      refine (ih _ _ (loop_susp_adjoint (psphere n) X f) (fmap loops g) @ _).
      exact (ap (fmap (iterated_loops n) (fmap loops g)) (eisretr u _)^).
  Defined.

  Context (n : nat).
  Local Notation A := (psphere@{Set} n.+1).
  Local Notation P := (pPi n.+1).

  Definition sphere_identity : Pi n.+1 A :=
    tr (evaluate n.+1 A pmap_idmap).

  Context {Y : pType@{Set}}.
  Local Definition class_of (f : A ->* Y) :
    tr (evaluate n.+1 Y f) = fmap P f sphere_identity.
  Proof.
    apply (ap (@tr 0 (iterated_loops n.+1 Y))).
    refine (_ @ evaluate_natural n.+1 pmap_idmap f).
    exact (ap (evaluate n.+1 Y) (path_pforall (pmap_precompose_idmap f))^).
  Defined.

  Definition sphere_identity_detects (f g : A ->* Y)
    (h : fmap P f sphere_identity = fmap P g sphere_identity) :
    merely (f ==* g).
  Proof.
    pose (e := evaluate n.+1 Y).
    refine (Trunc_rec _ ((equiv_path_Tr (e f) (e g))^-1
      (class_of f @ h @ (class_of g)^))).
    intro q. exact (tr (phomotopy_path (equiv_inj e q))).
  Defined.

  Definition sphere_representative (x : Pi n.+1 Y) :
    merely (hfiber (fun f : A ->* Y => fmap P f sphere_identity) x).
  Proof.
    revert x. refine (Trunc_ind _ _). intro z.
    pose (e := evaluate n.+1 Y).
    exact (tr (e^-1 z; (class_of (e^-1 z))^ @ ap tr (eisretr e z))).
  Defined.

  (** It is enough to agree on the integral generator. No orientation
      comparison between the identity and the generator is needed. *)
  Definition sphere_detects (f g : A ->* Y)
    (h : fmap P f (sphere_generator n) = fmap P g (sphere_generator n)) :
    merely (f ==* g).
  Proof.
    apply sphere_identity_detects.
    pose (k := sphere_degree n sphere_identity).
    pose (p := sphere_degree_decomposition n sphere_identity).
    refine (ap (fmap P f) p^ @ _ @ ap (fmap P g) p).
    refine (grp_pow_natural (fmap (Pi n.+1) f) k (sphere_generator n) @ _).
    exact (ap (fun x : Pi n.+1 Y => grp_pow x k) h
      @ (grp_pow_natural (fmap (Pi n.+1) g) k (sphere_generator n))^).
  Defined.
End Detection.
