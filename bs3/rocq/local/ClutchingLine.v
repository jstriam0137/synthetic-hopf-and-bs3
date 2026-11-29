From HoTT Require Import Basics Types Pointed.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Join Suspension.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module ClutchingLine.
Section Line.
  Context {A B:pType}(e:A <~>* loops B).
  Let P: B->Type := fun b=>point B=b.
  Let nodes:=sig P.
  Let edges:={b:B & (P b * P b)%type}.
  Let source: edges->nodes:=functor_sigma idmap (fun _=>fst).
  Let target: edges->nodes:=functor_sigma idmap (fun _=>snd).
  Let flat:=Pushout source target.
  Let projective:={b:B & Join (P b) (P b)}.

  Local Definition node:Unit <~> nodes.
  Proof.
    refine (equiv_adjointify (fun _=>(point B;1)) (fun _=>tt) _ _).
    - intros [b p]. destruct p. reflexivity.
    - intros []. reflexivity.
  Defined.

  Local Definition edge:A <~> edges.
  Proof.
    refine (equiv_adjointify
      (fun a:A=>@exist _ (fun b:B=>(P b*P b)%type) (point B) ((e a)^,1))
      (fun t:edges=>(pointed_equiv_equiv e)^-1 (snd t.2 @ (fst t.2)^)) _ _).
    - intros [b [p q]]. unfold P in q. destruct q.
      apply (ap (fun r:point B=point B=>@exist _ (fun b:B=>(P b*P b)%type) (point B) (r,1))).
      exact (ap inverse (eisretr (pointed_equiv_equiv e) (1@p^)) @
             ap inverse (concat_1p p^) @ inv_V p).
    - intro a. refine (ap (pointed_equiv_equiv e)^-1 _ @ eissect (pointed_equiv_equiv e) a).
      exact (concat_1p ((e a)^)^ @ inv_V (e a)).
  Defined.

  Local Definition left_endpoint (a:A):node tt=source (edge a).
  Proof.
    apply (path_sigma' P (e a)^).
    exact (transport_paths_r (e a)^ 1 @ concat_1p (e a)^).
  Defined.

  Local Definition flatten:projective <~> flat:=
    equiv_sigma_pushout (fun b=>(P b*P b)%type) P P (fun _=>fst) (fun _=>snd).
  Local Definition diagonal_span:psusp A <~> flat :=
    @equiv_pushout _ _ _ (const_tt A) (const_tt A) _ _ _ source target
      edge node node left_endpoint (fun _=>1).

  Definition line:psusp A <~> projective:= flatten^-1 oE diagonal_span.
  Let flat_base:flat->B:=fun z=>(flatten^-1 z).1.

  Local Definition flat_edge (t:edges):ap flat_base (pglue t)=1.
  Proof.
    unfold flat_base. rewrite ap_compose'.
    refine (ap (ap pr1) _ @ _).
    1: apply Pushout_rec_beta_pglue.
    apply ap_pr1_path_sigma.
  Defined.

  Definition meridian (a:A):ap (fun z=>(line z).1) (merid a)=(e a)^.
  Proof.
    refine (ap_compose diagonal_span flat_base (merid a) @ _).
    refine (ap (ap flat_base)
      (@equiv_pushout_pglue _ _ _ (const_tt A) (const_tt A) _ _ _ source target
        edge node node left_endpoint (fun _=>1) a) @ _).
    rewrite !ap_pp, flat_edge. cbn.
    refine (concat_p1 _ @ concat_p1 _ @ _).
    refine ((ap_compose pushl flat_base (left_endpoint a))^ @ _).
    change (ap (@pr1 B P) (left_endpoint a)=(e a)^).
    apply ap_pr1_path_sigma.
  Defined.

  Definition over:forall z, (line z).1=Susp_rec (point B) (point B) (fun a=>(e a)^) z.
  Proof.
    snapply Susp_ind.
    1,2: exact 1.
    intro a. rewrite transport_paths_FlFr, (meridian a), (Susp_rec_beta_merid a).
    exact (whiskerR (concat_p1 _) _ @ concat_Vp _).
  Defined.
End Line.
End ClutchingLine.
