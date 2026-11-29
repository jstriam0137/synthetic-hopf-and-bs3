From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MarkedCoordinateMaps.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedAngularReading.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Definition read {X P A C:Type}{src:Bool->X}(j:Join Bool A<~>C)
 (m:M.maps src (fun b=>@joinr P C (j(joinl b)))):
 M.maps src (fun b=>@joinr P (Join Bool A) (joinl b)):=
 (functor_join (idmap:P->P) j^-1 o m.1;
  fun b=>ap (functor_join (idmap:P->P) j^-1) (m.2 b) @ ap joinr (eissect j (joinl b))).
Local Definition move_ray {X Y P:Type}(f:X->Y){x z:X}(p:x=z):
 ap (functor_join (idmap:P->P) f) (ap joinr p)=ap joinr (ap f p).
Proof. destruct p. reflexivity. Defined.
Section Maps.
Context `{Funext}{X P A D C:Type}{src:Bool->X}(e:A<~>D)(j:Join Bool D<~>C).
Let k:=equiv_functor_join (equiv_idmap:Bool<~>Bool) e.
Let flat:=functor_join (idmap:P->P) (j oE k)^-1.
Let inner:=functor_join (idmap:P->P) j^-1.
Let outer:=functor_join (idmap:P->P) k^-1.
Let comp (x:Join P C):flat x=outer(inner x):=
 functor_join_compose (idmap:P->P) j^-1 (idmap:P->P) k^-1 x.
Definition section_normal (b:Bool):eissect k (joinl b)=1:=1.
Let marked_comp (b:Bool){x:Join P C}(p:x=joinr(j(joinl b))):
 comp x @ ap outer (ap inner p @ ap joinr (eissect j (joinl b)))=
 ap flat p @ ap joinr (eissect (j oE k) (joinl b)).
Proof.
 revert x p. refine (paths_ind_r _ _ _).
 change (1 @ ap outer (1 @ ap joinr (eissect j (joinl b)))=
    1 @ ap (@joinr P (Join Bool A)) (ap k^-1 (eissect j (joinl b)) @ eissect k (joinl b))).
 rewrite !concat_1p,section_normal,concat_p1.
 match goal with |- ?g=>idtac "angular endpoint" g end.
 exact (@move_ray (Join Bool D) (Join Bool A) P k^-1 _ _ (eissect j (joinl b))).
Defined.
Definition compose (m:M.maps src (fun b=>@joinr P C (j(joinl b)))):
 read (j oE k) m=M.post outer (read j m).
Proof. apply M.to_path. exists (fun x=>comp (m.1 x)). intro b. exact (marked_comp b (m.2 b)). Defined.
End Maps.
End MarkedAngularReading.
