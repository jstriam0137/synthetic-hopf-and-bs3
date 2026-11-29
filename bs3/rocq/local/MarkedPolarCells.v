From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MarkedCoordinateMaps TrijoinNormalSection.
Local Open Scope path_scope.
Module MarkedPolarCells.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation post:=MarkedCoordinateMaps.MarkedCoordinateMaps.post.
Local Notation pull:=MarkedCoordinateMaps.MarkedCoordinateMaps.pull.
Section Mixed.
Context {X N A D Y:Type}(src:Bool->X)(n:Bool->N).
Local Notation turn := (equiv_trijoin_twist N A D).
Local Notation target:=(fun b=>@joinl N (Join A D) (n b)).
Context (change:Join N (Join A D)->Y)(m:maps src (turn o target)).
Definition cell:=post change (pull target turn m).
Definition at_normal (b:Bool):cell.2 b=ap (change o turn^-1) (m.2 b).
Proof.
 change (ap change (ap turn^-1 (m.2 b) @ 1)=ap (change o turn^-1) (m.2 b)).
 exact (ap (ap change) (concat_p1 _) @ (ap_compose turn^-1 change _)^).
Defined.
End Mixed.
Section Compare.
Context {X Y:Type}{src:Bool->X}{dst:Bool->Y}(f g h:maps src dst).
Definition through (p:compare h f)(q:compare h g):compare f g.
Proof.
 exists (fun x=>(p.1 x)^ @ q.1 x). intro b.
 exact (concat_pp_p _ _ _ @ whiskerL _ (q.2 b) @ whiskerL _ (p.2 b)^ @ concat_V_pp _ _).
Defined.
End Compare.
End MarkedPolarCells.
