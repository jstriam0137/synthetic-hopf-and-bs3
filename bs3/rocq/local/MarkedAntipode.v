From HoTT Require Import Basics Types Truncations Colimits.Coeq Colimits.Pushout.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags SignedAntipode ChartMonodromy FlagCells.
Require PolarCapAnchor CommonAntipodalNode.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedAntipode.
Module C:=CommonAntipodalNode.CommonAntipodalNode.
Module P:=PolarCapAnchor.PolarCapAnchor.
Module N:=C.N.
Section Cells.
Context `{Univalence}{I:Set}.
Let verts:=(fun l:I->Set=>flag_vertex (signed_axis_presentation I l)).
Definition draw (l:I->Set)(v:verts l):signed_axis_sphere I l :=pushl(coeq v).
Context {D:Type}(U:D->I->BAut Bool).
Let labels:=fun d i=>(U d i).1.
Context (d:D)(q:d=d)(uq:forall i,ap (fun x=>U x i) q=switch_path(U d i))
 (h:forall i,merely(labels d i<~>Bool)).
Let p:=sign_reversal_path I (labels d) h.
Let rev:=ChartMonodromy.reversal U d q uq h.
Context (Z:D->Type)(under:forall t,Z t->verts(labels t)).
Let v:=fun t z=>draw (labels t) (under t z).
Definition common (w:verts(labels d)):=N.moving draw p w.
Definition cell (z:Z d):transport verts p (under d z)=under d (transport Z q z):=
 C.index labels verts Z under q p rev z.
Definition on_source (z:Z d):P.moved U d q uq h Z v z =
 common (under d z) @ ap (draw (labels d)) (cell z):=
 C.coherent labels verts (signed_axis_sphere I) draw Z under q p rev z.
End Cells.
End MarkedAntipode.
