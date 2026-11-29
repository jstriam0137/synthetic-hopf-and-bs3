From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import HSpace Hopf Suspension Cofiber.
Require AssociativeHopf.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module HopfPlaneClutching.

Section Extension.
  Context `{Univalence} (A:pType) `{IsHSpace A} `{forall a:A,IsEquiv (a *.)}.
  Let P:=hopf_construction A.
  Let projection:=@pr1 (psusp A) P.
  Context (Q:Cofiber projection->Type)
    (along_line:forall b,P b <~> Q (cofib projection b))
    (at_vertex:Q (cf_apex projection) <~> A).

  Definition frame (b:psusp A)(x:P b):[P b,x] <~>* A.
  Proof.
    pose (v:=at_vertex oE equiv_transport Q (cfglue projection (b;x)) oE along_line b).
    refine ((pequiv_hspace_left_op (v x))^-1* o*E _).
    exact (@Build_pEquiv' [P b,x] [A,v x] v 1).
  Defined.

  Definition associator:Associative (@hspace_op A _):=
    AssociativeHopf.associativity_from_hopf_charts A frame.
End Extension.

Section Classifier.
  Context `{Univalence} {A B:pType} `{IsHSpace A} `{forall a:A,IsEquiv (a *.)}.
  Context (e:A <~>* loops B) (product:forall a x,e(a*x)=e a@e x).

  Definition classifier:psusp A -> B:=Susp_rec (point B) (point B) (fun a=>(e a)^).
  Definition paths (z:psusp A):=point B=classifier z.

  Local Definition along_path {z w:psusp A}(p:z=w)(u:paths z):
    transport paths p u=u@ap classifier p.
  Proof. destruct p. exact (concat_p1 u)^. Defined.

  Local Definition transport_functions {X:Type}(P Q:X->Type){x y:X}(p:x=y)
    (f:P x->Q x)(g:P y->Q y)
    (natural:forall u,transport Q p (f u)=g(transport P p u)):
    transport (fun z=>P z->Q z) p f=g.
  Proof. destruct p. exact (path_forall f g natural). Defined.

  Definition clutch (b:psusp A):hopf_construction A b -> paths b.
  Proof.
    revert b. snapply Susp_ind.
    1,2: exact (fun x=>(e x)^).
    intro a. apply transport_functions. intro x.
    refine (along_path (merid a) (e x)^ @ _).
    change ((e x)^ @ ap (Susp_rec (point B) (point B) (fun a:A=>(e a)^)) (merid a)
           = (e(transport (hopf_construction A) (merid a) x))^).
    rewrite Susp_rec_beta_merid, transport_hopf_construction.
    exact ((ap inverse (product a x) @ inv_pp (e a) (e x))^).
  Defined.

  Definition read (b:psusp A):hopf_construction A b <~> paths b.
  Proof.
    refine (Build_Equiv _ _ (clutch b) _). revert b. snapply Susp_ind.
    1,2: exact (equiv_isequiv (equiv_path_inverse _ _ oE pointed_equiv_equiv e)).
    intro a. apply path_ishprop.
  Defined.
End Classifier.
End HopfPlaneClutching.
