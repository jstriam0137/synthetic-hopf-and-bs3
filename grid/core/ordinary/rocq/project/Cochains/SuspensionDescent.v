(** A homotopy pullback of two equivalent copies of P over maps Z -> P
    models maps from the suspension. A shared reference P -> A identifies
    the image of every constant function. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
Local Open Scope path_scope.

Section SuspensionData.
  Context `{Funext} (Z P : Type).
  Local Definition cst (p : P) := fun _ : Z => p.
  Definition susp_pullback_data : (Susp Z -> P) <~> Pullback cst cst.
  Proof.
    refine (_ oE equiv_Susp_rec Z P).
    refine (equiv_functor_sigma_id (fun x => equiv_functor_sigma_id
      (fun y => equiv_path_forall (cst x) (cst y))) oE _).
    make_equiv.
  Defined.

  Definition susp_pullback_constant (p : P)
    : susp_pullback_data (fun _ => p) = (p;p;idpath).
  Proof.
    apply (path_sigma' _ 1), (path_sigma' _ 1).
    change (path_forall (cst p) (cst p) (fun z => ap (fun _ : Susp Z => p) (merid z)) = 1).
    refine (ap (path_forall _ _) _ @ path_forall_1 _).
    apply path_forall. intro z. apply ap_const.
  Defined.
End SuspensionData.

Section CylinderEnds.
  Context `{Funext} {Z P A L R I : Type}
    (l : A -> L) (r : A -> R) (i : L -> I) (j : R -> I)
    (s : i o l == j o r) (pull : IsPullback s).
  Context (reference : P -> A)
    (left_good : IsEquiv (l o reference)) (right_good : IsEquiv (r o reference))
    (overlap_model : (Z -> P) <~> I)
    (overlap_const : forall p, overlap_model (fun _ => p) = i (l (reference p))).

  Local Definition compare_ends : Pullback (fun p : P => fun _ : Z => p)
      (fun p : P => fun _ : Z => p) <~> Pullback i j :=
    equiv_pullback overlap_model (Build_Equiv _ _ _ left_good)
      (Build_Equiv _ _ _ right_good)
      (fun p => (overlap_const p)^)
      (fun p => (s (reference p))^ @ (overlap_const p)^).

  Local Definition compare_constant (p : P) :
    compare_ends (p;p;idpath) = pullback_corec s (reference p).
  Proof.
    apply (path_sigma' _ 1), (path_sigma' _ 1).
    change ((overlap_const p)^ @ (1 @ ((s (reference p))^ @ (overlap_const p)^)^)
             = s (reference p)).
    generalize (s (reference p)). generalize (overlap_const p).
    intros [] []. reflexivity.
  Defined.

  Definition suspension_descent_model : (Susp Z -> P) <~> A
    := (equiv_ispullback s pull)^-1%equiv oE compare_ends oE susp_pullback_data Z P.
  Definition suspension_descent_constant (p : P) :
    suspension_descent_model (fun _ => p) = reference p.
  Proof.
    refine (ap (equiv_ispullback s pull)^-1 _ @ eissect (equiv_ispullback s pull) _).
    exact (ap compare_ends (susp_pullback_constant Z P p) @ compare_constant p).
  Defined.
End CylinderEnds.
