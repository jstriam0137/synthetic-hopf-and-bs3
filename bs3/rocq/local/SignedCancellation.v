From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Finite.Fin.
Require Import SignedFlags SignedAntipode.

Local Open Scope path_scope.

Local Definition coordinates_natural `{Univalence} (Y Z : Type) (e:Y<~>Z)
  (y:Y) (u:idpath y=idpath y) :
  e o (signed_antipode_coordinates Y).1 (y;u) =
    (signed_antipode_coordinates Z).1 (e y;ap (ap e) u).
Proof.
  revert Z e. snapply equiv_induction. cbn beta.
  apply (ap (fun p => (signed_antipode_coordinates Y).1 (y;p))). symmetry.
  refine (ap_homotopic_id (@ap_idmap Y y y) u @ _). cbn. hott_simpl.
Defined.

Local Definition split_horizontal {A} {x y z:A} {p p':x=y}{q q':y=z}
 (h:p=p') (k:q=q') : h @@ k = whiskerR h q @ whiskerL p' k.
Proof. destruct h,k. reflexivity. Defined.

Local Definition invert_two {A:Type} {x:A} (u:idpath x=idpath x) : ap inverse u = u^.
Proof.
  apply moveL_1V.
  refine ((whiskerR_p1_1 (inverse2 u) @@ whiskerL_1p_1 u)^ @ _).
  refine ((split_horizontal (inverse2 u) u)^ @ _).
  refine ((concat_p1 _)^ @ concat_Vp_inverse2 1 1 u).
Defined.

Local Definition invert_three {A:Type} {x:A} (u:idpath (idpath x)=idpath (idpath x)) :
  ap (ap inverse) u = u^.
Proof.
  refine (_ @ invert_two u).
  refine ((concat_p1 _)^ @ _ @ concat_1p _).
  exact (concat_Ap (@invert_two A x) u).
Defined.

Definition standard_loop_norm `{Univalence} (V:pType) (c:IsConnected 0 (loops V))
  (f:signed_axis_sphere (Fin 3) (fun _=>Bool) -> loops V) :
  merely (forall x, f (signed_axis_antipode _ _ (SignedAntipode.bool_signs (Fin 3)) x) = (f x)^).
Proof.
  revert f. equiv_intro (signed_antipode_coordinates (loops V)).1 z.
  destruct z as [y u].
  pose proof (merely_path_is0connected (loops V) (point (loops V)) y) as q.
  strip_truncations. destruct q. apply tr.
  pose (e := signed_antipode_coordinates (loops V)).
  pose (inv := equiv_path_inverse (point V) (point V)).
  pose (n := coordinates_natural _ _ inv (point (loops V)) u).
  pose (r := e.2 (point (loops V)) u).
  intro x. refine (ap10 r x @ _ @ (ap10 n x)^).
  refine (ap (fun l => e.1 (point (loops V); l) x) _).
  exact (invert_three u)^.
Defined.

Definition signed_loop_norm `{Univalence} (I:Type) (L:I->Type)
  (h:forall i, merely (L i<~>Bool))
  (chart:merely ((I;L)=@exist Type (fun J => J->Type) (Fin 3) (fun _=>Bool)))
  (V:pType) (c:IsConnected 0 (loops V)) (f:signed_axis_sphere I L->loops V) :
  merely (forall x, f (signed_axis_antipode I L h x) = (f x)^).
Proof.
  strip_truncations.
  pose (P:=fun s:{J:Type & J->Type} => forall (t:forall i,merely (s.2 i <~> Bool))
    (g:signed_axis_sphere s.1 s.2->loops V), merely (forall x,g (signed_axis_antipode s.1 s.2 t x)=(g x)^)).
  refine ((transport P chart^ _) h f).
  intros t g. pose proof (path_ishprop t (SignedAntipode.bool_signs (Fin 3))) as et.
  rewrite et. exact (standard_loop_norm V c g).
Defined.
