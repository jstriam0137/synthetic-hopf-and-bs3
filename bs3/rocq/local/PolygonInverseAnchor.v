From HoTT Require Import Basics Types.
Local Open Scope path_scope.
Module PolygonInverseAnchor.

(** Evaluate the comparison made from a computed left inverse at points in
    the image of the forward polygon chart. *)
Definition from_reconstruction {A B:Type}(j:A<~>B)(read:B->A)
 (h:read o j==idmap)(b:B) : j^-1 b=read b :=
 (h (j^-1 b))^ @ ap read (eisretr j b).
Definition at_point {A B:Type}(j:A<~>B)(read:B->A)(h:read o j==idmap)(x:A):
 from_reconstruction j read h (j x) @ h x=eissect j x.
Proof.
 unfold from_reconstruction. rewrite (eisadj j x), <- (ap_compose j read).
 rewrite concat_pp_p, (concat_Ap h (eissect j x)), concat_V_pp, ap_idmap. reflexivity.
Defined.
(** Relabel the transverse rays after reading a polygon back through a
    composite chart. The basepoint gauges are the sections of the original
    polygon and relabeling equivalences. *)
Definition relabel {A B C:Type}(j:B<~>C)(k:A<~>B)(x:A):
 ap k (eissect (j oE k) x) = eisretr k (j^-1(j(k x))) @ eissect j (k x).
Proof.
 change (ap k (ap k^-1 (eissect j (k x)) @ eissect k x) = eisretr k (j^-1(j(k x))) @ eissect j (k x)).
 rewrite ap_pp, <- ap_compose, <- (eisadj k x).
 exact (concat_Ap (eisretr k) (eissect j (k x)) @ whiskerL _ (ap_idmap _)).
Defined.
Definition extracted {A B:Type}(j:A<~>B)(read:B->A)(h:read o j==idmap)(x:A)
 {y:A}(a:read(j x)=y)(r:y=x)(beta:h x=a@r):
 (from_reconstruction j read h (j x) @ a) @ r=eissect j x :=
 concat_pp_p _ _ _ @ whiskerL _ beta^ @ at_point j read h x.
End PolygonInverseAnchor.
