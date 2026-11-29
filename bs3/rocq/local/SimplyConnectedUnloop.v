From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Hopf.
From HoTT.WildCat Require Import Core.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** The suspension of the loop space maps 2-connectedly to a simply
    connected space. This lets us integrate pointed loop maps into 2-types. *)
Section Integration.
Context `{Univalence}(X Y:pType)(cx:IsConnected (Tr 1) X)(hy:IsTrunc 2 Y).
Let C:=loop_susp_counit X.
Let c:IsConnMap (Tr 2) C:=@conn_map_loop_susp_counit _ 0 X cx.
Let adj:=loop_susp_adjoint (loops X) Y.
Definition unloop (h:loops X->*loops Y):{f:X->*Y & fmap loops f=h}.
Proof.
 pose (k:=adj^-1 h).
 pose (e:=@equiv_o_conn_map (Tr 2) _ _ _ C c (fun _=>Y) (fun _=>hy)).
 pose (g:=e^-1 k). pose (r:=apD10 (eisretr e k)).
 pose (f:=Build_pMap g (r (point(psusp(loops X))) @ point_eq k):X->*Y).
 assert (sec:f o* C=k).
 { apply path_pforall. snapply Build_pHomotopy.
   - exact r.
   - pose (v:=r (point(psusp(loops X)))). pose (s:=point_eq k).
     change (v=(1 @ (v @ s)) @ s^).
     exact ((concat_pp_V v s)^ @ ap (fun t=>t @ s^) (concat_1p (v @ s))^). }
 exists f.
 assert (nat:adj (f o* C)=fmap loops f).
 { apply path_pforall. lhs' exact (loop_susp_adjoint_nat_r (loops X) X Y C f).
   lhs' exact (pmap_postwhisker _ (loop_susp_triangle1 X)).
   apply pmap_precompose_idmap. }
 exact (nat^ @ ap adj sec @ eisretr adj h).
Defined.
End Integration.
