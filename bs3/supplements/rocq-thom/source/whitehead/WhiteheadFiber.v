(** The universal Whitehead attaching map as the fibre of the wedge inclusion. *)
From HoTT Require Import Basics Types Pointed HFiber Colimits.Pushout Homotopy.Wedge
  Homotopy.Join.Core Homotopy.Suspension.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section WedgeFiber.
  Context {X Y : pType}.

  Definition left_paths (z : X * Y) := point Y = snd z.
  Definition right_paths (z : X * Y) := point X = fst z.
  Definition boundary_paths (z : X * Y) := (left_paths z * right_paths z)%type.
  Definition join_family (z : X * Y) := Join (left_paths z) (right_paths z).

  Local Definition left_chart : sig left_paths <~> X.
  Proof.
    refine (equiv_adjointify (fun z => fst z.1) (fun x => ((x, point Y); 1)) _ _).
    - reflexivity.
    - intros [[x y] p]. change (point Y = y) in p. destruct p; reflexivity.
  Defined.

  Local Definition right_chart : sig right_paths <~> Y.
  Proof.
    refine (equiv_adjointify (fun z => snd z.1) (fun y => ((point X, y); 1)) _ _).
    - reflexivity.
    - intros [[x y] p]. change (point X = x) in p. destruct p; reflexivity.
  Defined.

  Local Definition common_chart : sig boundary_paths <~> Unit.
  Proof.
    refine (equiv_adjointify (const_tt _) (fun u => ((point X, point Y); (1,1))) _ _).
    - intros []; reflexivity.
    - intros [[x y] [p q]]. change (point Y = y) in p. change (point X = x) in q. destruct p, q; reflexivity.
  Defined.

  Local Definition gl (z : X * Y) : boundary_paths z -> left_paths z := fst.
  Local Definition gr (z : X * Y) : boundary_paths z -> right_paths z := snd.

  Local Definition flatten_join := equiv_sigma_pushout boundary_paths left_paths right_paths gl gr.

  Local Definition chart : Pushout (functor_sigma idmap gl) (functor_sigma idmap gr)
      <~> Wedge X Y :=
    equiv_pushout (f := functor_sigma idmap gl) (g := functor_sigma idmap gr)
      (f' := fun _ : Unit => point X) (g' := fun _ : Unit => point Y)
      common_chart left_chart right_chart
      (fun z => (snd z.2)^) (fun z => (fst z.2)^).

  Definition wedge_total : sig join_family <~> Wedge X Y := chart oE flatten_join.

  Definition whitehead_join (z : X * Y) (v : join_family z) : Wedge X Y :=
    wedge_total (z;v).

  Definition whitehead_join_beta (z : X * Y) (p : left_paths z) (q : right_paths z) :
    ap (whitehead_join z) (jglue p q)
      = ap wedge_inl q^ @ wglue @ ap wedge_inr p^ ^.
  Proof.
    unfold whitehead_join, wedge_total.
    refine (ap_compose (fun v => flatten_join (z;v)) chart (jglue p q) @ _).
    change (ap chart (ap (Pushout_rec _ (fun l => pushl (z;l))
      (fun r => pushr (z;r)) (fun b => pglue (z;b))) (jglue p q))
      = ap wedge_inl q^ @ wglue @ ap wedge_inr p^ ^).
    refine (ap (ap chart) (@Pushout_rec_beta_pglue _ _ _ (gl z) (gr z) _
      (fun l => pushl (z;l)) (fun r => pushr (z;r))
      (fun b => pglue (z;b)) (p,q)) @ _).
    exact (equiv_pushout_pglue (f := functor_sigma idmap gl) (g := functor_sigma idmap gr)
      (f' := fun _ : Unit => point X) (g' := fun _ : Unit => point Y)
      common_chart left_chart right_chart (fun v => (snd v.2)^) (fun v => (fst v.2)^)
      (z;(p,q))).
  Defined.

  Definition wedge_total_over (z : X * Y)
    : forall u : join_family z, wedge_incl X Y (whitehead_join z u) = z.
  Proof.
    destruct z as [x y].
    snapply Join_ind.
    - intro p. exact (path_prod' 1 p).
    - intro q. exact (path_prod' q 1).
    - intros p q. change (point Y = y) in p. change (point X = x) in q. destruct p, q.
      refine (transport_paths_Fl (f:=wedge_incl X Y o whitehead_join (point X,point Y)) _ _ @ _).
      rewrite (ap_compose (whitehead_join _) (wedge_incl X Y)), whitehead_join_beta.
      rewrite !concat_1p, !concat_p1, wedge_incl_beta_wglue.
      reflexivity.
  Defined.
  Definition join_wedge_fiber (z : X * Y)
    : join_family z <~> hfiber (wedge_incl X Y) z :=
    equiv_functor_sigma' (P:=fun t : sig join_family => t.1 = z)
      (Q:=fun w : Wedge X Y => wedge_incl X Y w = z) wedge_total
      (fun t => equiv_concat_l (wedge_total_over t.1 t.2) z)
      oE hfiber_fibration z join_family.

  Definition pointed_join_wedge_fiber
    : pjoin (loops Y) (loops X) <~>* pfiber (wedge_incl X Y) :=
    Build_pEquiv' (join_wedge_fiber (point X,point Y)) 1.

  Definition universal_whitehead : pjoin (loops Y) (loops X) ->* Wedge X Y :=
    Build_pMap (whitehead_join (point X,point Y)) 1.

  Definition join_wedge_fiber_projection
    : pfib (wedge_incl X Y) o* pointed_join_wedge_fiber ==* universal_whitehead.
  Proof. reflexivity. Defined.
End WedgeFiber.

