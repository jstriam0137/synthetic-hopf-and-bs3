From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MarkedCoordinateMaps.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedJoinChanges.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Definition nested {N A D:Type}:Join N (Join A D)->Join N (Join A D):=functor_join idmap (functor_join idmap idmap).
Definition nested_identity {N A D:Type}(z:Join N (Join A D)):nested z=z:=
 functor2_join (fun _=>1) (functor_join_idmap) z @ functor_join_idmap z.
Definition natural {A:Type}(f:A->A)(h:f==idmap){x y:A}(p:x=y):
 h x @ p=ap f p @ h y.
Proof. destruct p. exact (concat_p1 _ @ (concat_1p _)^). Defined.
Section Marks.
Context `{Funext}{X A D:Type}{src:Bool->X}.
Definition left (m:M.maps src (@joinl Bool (Join A D))):M.post nested m=m.
Proof. apply M.to_path. exists (fun x=>nested_identity (m.1 x)). intro b.
 exact (natural nested nested_identity (m.2 b) @ concat_p1 _).
Defined.
Definition right (m:M.maps src (fun b=>@joinr A (Join Bool D) (joinl b))):M.post nested m=m.
Proof. apply M.to_path. exists (fun x=>nested_identity (m.1 x)). intro b.
 exact (natural nested nested_identity (m.2 b) @ concat_p1 _).
Defined.
End Marks.
Section Exchange.
Context `{Funext}{X D:Type}{src:Bool->X}.
Let z:=@joinl Bool (Join D D).
Let flip:=equiv_functor_join (equiv_idmap:Bool<~>Bool) (equiv_join_sym D D).
Definition twice (x:Join Bool (Join D D)):flip (flip x)=x:=
 (functor_join_compose (idmap:Bool->Bool) (join_sym D D) idmap (join_sym D D) x)^
 @ functor2_join (fun _=>1) (join_sym_inv D D) x @ functor_join_idmap x.
Let double (m:M.maps src z):M.post flip (M.post flip m)=m.
Proof. refine (M.postcompose flip flip m @ _). apply M.to_path.
 exists (fun x=>twice (m.1 x)). intro b.
 exact (natural (flip o flip) twice (m.2 b) @ concat_p1 _).
Defined.
Definition switch (m:M.maps src z):M.post flip m=M.pull z flip m:=
 (M.pull_post flip (M.post flip m))^ @ ap (M.pull z flip) (double m).
End Exchange.
Section Axial.
Context `{Univalence}{X A:Type}{src:Bool->X}.
Let sdst:=fun b=>@joinr A (Join Bool A) (joinl b).
Definition square_change : forall (D:Type)(e:A<~>D)(m:M.maps src sdst),
 M.pull (@joinl Bool (Join D D)) (equiv_trijoin_twist Bool D D)
 (M.post (functor_join e (functor_join (idmap:Bool->Bool) e)) m)
 =
 M.post (functor_join (idmap:Bool->Bool) (functor_join e (idmap:D->D)))
 (M.post (functor_join (idmap:Bool->Bool) (functor_join (idmap:A->A) e))
 (M.pull (@joinl Bool (Join A A)) (equiv_trijoin_twist Bool A A) m)).
Proof.
 snapply equiv_induction. intro m.
 lazymatch goal with |- @M.pull _ _ _ _ _ ?fold _ = _=>pose (t:=fold) end.
 pose (p:=@right _ X A A src m).
 pose (q:=ap (@M.pull X (Join Bool (Join A A)) (Join A (Join Bool A)) src (@joinl Bool (Join A A)) t) p).
 pose (m0:=@M.pull X (Join Bool (Join A A)) (Join A (Join Bool A)) src (@joinl Bool (Join A A)) t m).
 pose (z:=@left _ X A A src m0).
 pose (zz:=@left _ X A A src (M.post nested m0)).
 Local Opaque M.post M.pull equiv_trijoin_twist.
 pose (out:=q @ (zz @ z)^).
 let h:=type of out in let g:=match goal with |- ?g=>g end in
 let u:=eval cbv beta iota zeta delta [q p t m0 zz z nested sdst equiv_idmap equiv_fun] in h in
 let v:=eval cbv beta iota zeta delta [equiv_idmap equiv_fun sdst] in g in
 let rec align x y:=lazymatch x with ?f ?a=>lazymatch y with ?k ?b=>align f k;align a b|_=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end in
 align u v.
 exact out.
Defined.
End Axial.
End MarkedJoinChanges.
