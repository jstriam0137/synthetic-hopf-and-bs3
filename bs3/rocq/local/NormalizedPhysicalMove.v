From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Universes Require Import BAut.
Require Import FlagCells SignedFlags SignedAntipode ChartMonodromy.
Require MarkedAntipode SharedSourceArc.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalizedPhysicalMove.
Local Notation draw:=MarkedAntipode.MarkedAntipode.draw.
Local Notation path:=SharedSourceArc.SharedSourceArc.path.
Local Notation same:=SharedSourceArc.SharedSourceArc.same.
Section Reindex.
Context `{Univalence}{I:Set}{D:Type}(U:D->I->BAut@{Set _} Bool)(d:D)(q:d=d)
 (uq:forall i,ap (fun t=>U t i) q=switch_path(U d i))(h:forall i,merely((U d i).1<~>Bool)).
Let L:=fun t i=>(U t i).1.
Let p:=sign_reversal_path I (L d) h.
Let verts:=fun s:I->Set=>flag_vertex(signed_axis_presentation I s).
Let sphere:=(fun s:I->Set=>signed_axis_sphere I s).
Let dr:=@draw I.
Context (Z:D->Type)(under:forall t,Z t->verts(L t))(z:Z d).
Let point:=fun t w=>dr (L t) (under t w).
Let z':=transport Z q z.
Let cell:=MarkedAntipode.MarkedAntipode.cell U d q uq h Z under z.
Let rev:=transport sphere p.
Let step:=PolarCapAnchor.PolarCapAnchor.moved U d q uq h Z point z.
Context {x y:verts(L d)}(ex:under d z=x)(ey:under d z'=y).
Definition reindex:transport verts p x=y:= (ap (transport verts p) ex^ @ cell) @ ey.
Definition common (t:transport verts p x=y):rev (dr (L d) x)=dr (L d) y:=path verts sphere dr p x y t.
Definition between (sv:IsHSet(verts(L d)))(t:transport verts p x=y):
 (ap rev (ap (dr (L d)) ex)^ @ step) @ ap (dr (L d)) ey=common t.
Proof.
 refine(ap (fun s=>(ap rev (ap (dr (L d)) ex)^ @ s) @ ap (dr (L d)) ey)
 (MarkedAntipode.MarkedAntipode.on_source U d q uq h Z under z) @ _).
 exact(same verts sphere dr p sv ex ey cell t).
Defined.
End Reindex.
End NormalizedPhysicalMove.
