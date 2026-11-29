(** A cap in the equatorial circle can be read first in the cone and
    then in the sphere.  The only compatibility required is the cube
    comparing the two readings of its boundary square. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
From Octonionic Require Import BRDiamondNaturality.
Require CDRelativeSquareMap.
Local Open Scope path_scope.
Module CDNormalizerPoleCapTransport.
Section Cap.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z)(h:X->Z)(comp:forall x,g(f x)=h x).
Context {n:X}{m:Y}{t:Z}(left:f n=m)(right:g m=t)(direct:h n=t)
  (cap_comp:comp n @ direct=ap g left @ right).
Definition computes {x:X}{y:Y}{z:Z}(cap:x = n)(land:f x=y)(finish:h x=z)
  (image:g y=z)(cube:ap g land @ image=comp x @ finish)
  (local:y=m)(chosen:land @ local=ap f cap @ left):
  image^ @ (ap g local @ right)=finish^ @ (ap h cap @ direct).
Proof.
  destruct cap,land,finish. cbn [ap] in *.
  refine (ap (fun w=>image^ @ (ap g w @ right))
    ((concat_1p local)^ @ chosen @ concat_1p left) @ _).
  refine (ap (fun w=>w^ @ (ap g left @ right))
    ((concat_1p image)^ @ cube @ concat_p1 _) @ _).
  rewrite <-cap_comp. hott_simpl.
Defined.
End Cap.
Section Oriented.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y z:X}(p:x=y)(q:z=y).
Context {p' q' p'' q''}(a:ap f p=p')(b:ap f q=q')
  (c:ap g p'=p'')(d:ap g q'=q'').
Let jp:=ap_compose f g p @ ap (ap g) a @ c.
Let jq:=ap_compose f g q @ ap (ap g) b @ d.
Definition vertical:=@computes _ _ _
  (map_oriented_square f a b a b) (map_oriented_square g c d c d)
  (map_oriented_square (g o f) jp jq jp jq)
  (CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b a b c d c d)
  _ _ _ (map_vertical_cap f a b) (map_vertical_cap g c d)
  (map_vertical_cap (g o f) jp jq)
  (CDRelativeSquareMap.CDRelativeSquareMap.compose_vertical f g a b c d).
End Oriented.
Section Horizontal.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y z:X}(p:x=y)(q:x=z).
Context {p' q' p'' q''}(a:ap f p=p')(b:ap f q=q')
  (c:ap g p'=p'')(d:ap g q'=q'').
Let jp:=ap_compose f g p @ ap (ap g) a @ c.
Let jq:=ap_compose f g q @ ap (ap g) b @ d.
Definition horizontal:=@computes _ _ _
  (map_oriented_square f a b b a) (map_oriented_square g c d d c)
  (map_oriented_square (g o f) jp jq jq jp)
  (CDRelativeSquareMap.CDRelativeSquareMap.compose f g a b b a c d d c)
  _ _ _ (map_horizontal_cap f a b) (map_horizontal_cap g c d)
  (map_horizontal_cap (g o f) jp jq)
  (CDRelativeSquareMap.CDRelativeSquareMap.compose_horizontal f g a b c d).
End Horizontal.
End CDNormalizerPoleCapTransport.
