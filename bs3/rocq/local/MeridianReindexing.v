From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MixedPolarMeridian.
Local Open Scope path_scope.
Module MeridianReindexing.
Local Notation path:=MixedPolarMeridian.MixedPolarMeridian.path.
Local Definition cancel {X:Type}(g:X->X)(h:g==idmap){x y:X}(p:x=y):
 (h x)^ @ ap g p=p @ (h y)^.
Proof. destruct p. exact (concat_p1 _ @ (concat_1p _)^). Defined.
Section Image.
Context `{Univalence}{N D Q:Type}(v:D->Q).
Definition image {R:Type}(g:Q<~>R):
 {rim:forall z:Join N D,functor_join idmap (g o v) z=
   functor_join (idmap:N->N) g (functor_join idmap v z) &
 (((forall n,rim(joinl n)=1)*(forall d,rim(joinr d)=1))*
  (forall q (m:forall d,v d=q) z,rim z @ ap (functor_join (idmap:N->N) g) (path v q m z)=
   path (g o v) (g q) (fun d=>ap g (m d)) z))%type}.
Proof.
 induction R,g using equiv_induction.
 exists (fun z=>(functor_join_idmap (functor_join (idmap:N->N) v z))^).
 split;[split;reflexivity|]. intros q m z.
 refine (cancel (functor_join (idmap:N->N) (idmap:Q->Q)) functor_join_idmap (path v q m z) @ concat_p1 _ @ _).
 exact (ap (fun t=>path v q t z) (path_forall _ _ (fun d=>(ap_idmap (m d))^))).
Defined.
End Image.
Local Definition over_const {X Y:Type}(f:X->Y)(q:Y)(h:forall z,f z=q){x y:X}(p:x=y):
 ap f p @ h y=h x.
Proof. destruct p. apply concat_1p. Defined.
Section Source.
Context `{Univalence}{N D E Q:Type}(v:E->Q)(e:D<~>E).
Definition source:
 {rim:forall z:Join N D,functor_join (idmap:N->N) v (functor_join idmap e z)=
   functor_join idmap (v o e) z &
 (((forall n,rim(joinl n)=1)*(forall d,rim(joinr d)=1))*
  (forall q (m:forall d,v d=q) z,rim z @ path (v o e) q (m o e) z=
   path v q m (functor_join (idmap:N->N) e z)))%type}.
Proof.
 revert v. induction E,e using equiv_induction. intro v.
 exists (fun z=>ap (functor_join (idmap:N->N) v) (functor_join_idmap z)).
 split;[split;reflexivity|]. intros q m z.
 exact (over_const (functor_join (idmap:N->N) v) (joinr q) (path v q m) (functor_join_idmap z)).
Defined.
End Source.
End MeridianReindexing.
