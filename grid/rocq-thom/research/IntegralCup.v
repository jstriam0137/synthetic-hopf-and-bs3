(** Positive-degree integral cup pairings. Their normalization is tested on
    the canonical sphere map into K(Z,n), at the level of pointed functions. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Circle Spaces.Spheres
  Spaces.Int Algebra.AbGroups.Z Algebra.AbGroups.AbelianGroup Algebra.Groups.Group
  Spaces.Nat.Core Homotopy.Suspension Homotopy.ClassifyingSpace Homotopy.HomotopyGroup Homotopy.EMSpace.
From HoTT.WildCat Require Import Core Equiv.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section PositiveCup.
  Context `{Univalence}.
  Local Notation ZK n := (EilenbergMacLane abgroup_Z n).

  Definition integers_pi_circle : GroupIsomorphism abgroup_Z (Pi 1 pCircle).
  Proof.
    snapply Build_GroupIsomorphism'.
    - exact (equiv_tr 0 (loops pCircle) oE equiv_loopCircle_int^-1%equiv).
    - intros x y. exact (ap tr (loopexp_add loop x y)).
  Defined.

  Definition sphere_to_em_one : psphere 1 <~>* ZK 1 :=
    ((pequiv_pclassifyingspace_pi1 pCircle o*E
      pequiv_em_group_iso 1 integers_pi_circle)^-1*) o*E pequiv_S1_Circle.

  Fixpoint sphere_class (k : nat) : psphere (S k) ->* ZK (S k) :=
    match k with
    | O => sphere_to_em_one
    | S n => ptr o* (Build_pMap (functor_susp (fun x => sphere_class n x)) 1 :
                       psusp (psphere (S n)) ->* psusp (ZK (S n)))
    end.

  (** Restriction to the fundamental sphere is an equivalence for
      targets truncated in the same degree. *)
  Definition sphere_class_restriction (k : nat) (M : pType)
    (c : IsTrunc (S k) M) : (ZK (S k) ->** M) <~>* (psphere (S k) ->** M).
  Proof.
    revert M c; induction k as [|k prev]; intros M c.
    - exact (pequiv_pequiv_precompose sphere_to_em_one).
    - refine ((loop_susp_adjoint (psphere (S k)) M)^-1* o*E
        prev (loops M) _ o*E loop_susp_adjoint (ZK (S k)) M o*E _).
      apply pequiv_ptr_rec.
  Defined.

  Lemma sphere_class_restriction_beta (k : nat) (M : pType)
    (c : IsTrunc (S k) M) (f : ZK (S k) ->* M) :
    sphere_class_restriction k M c f = f o* sphere_class k.
  Proof.
    revert M c f; induction k as [|k prev]; intros M c f.
    - reflexivity.
    - set (g := f o* ptr : psusp (ZK (S k)) ->* M).
      set (h := loop_susp_adjoint (ZK (S k)) M g).
      change ((loop_susp_adjoint (psphere (S k)) M)^-1
        (sphere_class_restriction k (loops M) _ h) = f o* sphere_class (S k)).
      rewrite prev.
      refine (path_pforall (loop_susp_adjoint_nat_l _ _ _ h (sphere_class k)) @ _).
      refine (ap (fun u : psusp (ZK (S k)) ->* M => u o*
        (Build_pMap (functor_susp (fun x => sphere_class k x)) 1 :
          psusp (psphere (S k)) ->* psusp (ZK (S k))))
        (eissect (loop_susp_adjoint (ZK (S k)) M) g) @ _).
      exact (path_pforall (pmap_compose_assoc _ _ _)).
  Defined.
  Definition eval_path {A B : pType} {f g : A ->* B} (p : f = g) (x : A)
    : ap (fun u : A ->* B => u x) p = phomotopy_path p x.
  Proof. destruct p; reflexivity. Defined.

  Definition eval_pointed_ext {A B : pType} {f g : A ->* B} (h : f ==* g) (x : A)
    : ap (fun u : A ->* B => u x) (path_pforall h) = h x.
  Proof.
    refine (eval_path (path_pforall h) x @ _).
    refine (ap (fun t : f ==* g => t x) (_ @ eissect (equiv_path_pforall f g) h)).
    exact (ap10 path_equiv_path_pforall_phomotopy_path (path_pforall h)).
  Defined.

  Definition swap_value {A B C : pType} (f : A ->* (B ->** C)) (b : B) : A ->* C :=
    Build_pMap (fun a => f a b) (ap (fun g : B ->* C => g b) (point_eq f)).

  Definition eval_base_path {A B : pType} {g h : A ->* B} (p : g = h) :
    point_eq g = ap (fun u : A ->* B => u (point A)) p @ point_eq h.
  Proof. destruct p; apply inverse, concat_1p. Defined.

  Definition swap_at_point {A B C : pType} (f : A ->* (B ->** C)) :
    swap_value f (point B) ==* pconst.
  Proof.
    snapply Build_pHomotopy.
    - intro a; exact (point_eq (f a)).
    - exact (eval_base_path (point_eq f)).
  Defined.

  Definition swap {A B C : pType} (f : A ->* (B ->** C)) : B ->* (A ->** C) :=
    Build_pMap (swap_value f) (path_pforall (swap_at_point f)).

  Definition swap_twice_at {A B C : pType} (f : A ->* (B ->** C)) (a : A)
    : swap_value (swap f) a = f a.
  Proof.
    apply path_pforall; snapply Build_pHomotopy.
    1: intro z; reflexivity.
    cbn.
    rewrite (eval_pointed_ext (swap_at_point f) a).
    apply inverse, concat_pV.
  Defined.

  (** The degree-p Eilenberg–Mac Lane type is the q-fold loops of the
      degree-(q+p) type, with the suspension coordinate first. *)
  Definition lower_by_loops (q p : nat) :
    ZK p <~>* iterated_loops q (ZK (q + p)).
  Proof.
    induction q.
    - reflexivity.
    - refine ((unfold_iterated_loops' _ _)^-1* o*E _ o*E IHq).
      exact (emap (iterated_loops q) (pequiv_loops_em_em abgroup_Z (q+p))).
  Defined.

  Definition fibre_cup_coordinate (q p : nat) :
    ZK p <~>* (psphere q ->** ZK (q+p)) :=
    (pmap_from_psphere_iterated_loops q (ZK (q+p)))^-1* o*E lower_by_loops q p.

  Section Pairing.
    Context (k p : nat).
    Local Notation q := (S k).
    Local Notation T := (ZK (q+p)).
    Context (level : IsTrunc q (ZK p ->* T)).
    Local Definition extension := sphere_class_restriction k (ZK p ->** T) level.
    Local Definition universal := extension^-1 (swap (fibre_cup_coordinate q p)).
    Definition integral_cup (x : ZK p) : ZK q ->* T := swap_value universal x.

    Definition integral_cup_on_sphere (x : ZK p) :
      integral_cup x o* sphere_class k = fibre_cup_coordinate q p x.
    Proof.
      pose (p1 := (sphere_class_restriction_beta k (ZK p ->** T) level universal)^
                    @ eisretr extension (swap (fibre_cup_coordinate q p))).
      refine (_ @ ap (fun u => swap_value u x) p1 @ swap_twice_at (fibre_cup_coordinate q p) x).
      apply path_pforall; snapply Build_pHomotopy.
      1: intro z; reflexivity.
      change (1%path =
        (ap (fun a => universal a x) (point_eq (sphere_class k)) @
         ap (fun g : ZK p ->* T => g x) (point_eq universal)) @
        (ap (fun g : ZK p ->* T => g x)
          (ap universal (point_eq (sphere_class k)) @ point_eq universal))^).
      rewrite ap_pp, <- (ap_compose universal (fun g : ZK p ->* T => g x)).
      apply inverse, concat_pV.
    Defined.

    Definition isequiv_integral_cup_on_sphere :
      IsEquiv (fun x : ZK p => integral_cup x o* sphere_class k) :=
      isequiv_homotopic (fibre_cup_coordinate q p) (fun x => (integral_cup_on_sphere x)^).
  End Pairing.
End PositiveCup.
