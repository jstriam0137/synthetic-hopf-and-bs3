From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq Pushout.
Require Import FlagCells.
Require FlagDrawingBack FlagGraphRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedDrawingRelabel.
Local Notation point:=ColoredCaps.ColoredCaps.flag_point.
Local Notation forward:=FlagDrawingBack.FlagDrawingBack.forward_point.
Local Notation back:=FlagDrawingBack.FlagDrawingBack.back_point.
Local Notation lift:=FlagDrawingBack.FlagDrawingBack.lift.
Definition node {K P:FlagPresentation}(p:K=P)(v:flag_vertex K)(w:flag_vertex P)
 (q:transport flag_vertex p v=w):=
 FlagGraphRelabel.FlagGraphRelabel.at_point p v @ ap (@coeq _ _ (flag_src P) (flag_tgt P)) q.
Definition node_image {K P:FlagPresentation}(p:K=P){Y:Type}(draw:flag_realization P->Y)
 (v:flag_vertex K)(w:flag_vertex P)(q:transport flag_vertex p v=w):
 ap draw (FlagDrawingRelabel.FlagDrawingRelabel.graph_point p (coeq v)) @
 ap (draw o (pushl' (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle.Circle))) (node p v w q)=
 ap draw (forward p v w q).
Proof. destruct p,q. reflexivity. Defined.
Section Mark.
Context {K P:FlagPresentation}(p:K=P){Z Y:Type}(draw:flag_realization P->Y)
 (flat:flag_realization K->Z)(post:Z->Y)(middle:flag_realization K->Y)
 (h:draw o equiv_path _ _ (ap flag_realization p)==middle)(j:middle==post o flat).
Let both:=fun x=>h x @ j x.
Definition compare:=lift p (post o flat) draw both.
Definition at_node (v:flag_vertex K)(w:flag_vertex P)(q:transport flag_vertex p v=w)
 (t:draw(point P w)=middle(point K v))
 (a:h(point K v)=ap draw (forward p v w q) @ t):
 compare(point P w) @ ap post (ap flat (back p v w q)) = t @ j(point K v).
Proof.
 refine (whiskerL _ (ap_compose flat post _)^ @
   FlagDrawingBack.FlagDrawingBack.at_point p (post o flat) draw both v w q @ _).
 unfold both. rewrite a,concat_pp_p,ap_V. apply concat_V_pp.
Defined.
End Mark.
End MarkedDrawingRelabel.
