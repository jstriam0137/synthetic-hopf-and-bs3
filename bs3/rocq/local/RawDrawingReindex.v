From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require CapExplicitFlags RawPolarDrawing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RawDrawingReindex.
Module G:=CapGluing.CapGluing.
Section Sort.
Context {S V E:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)(F:S->Type)
 (u v w:forall s,F s->E+D s)
 (p:forall s t,G.start l (a s) (u s t)=G.start l (a s) (w s t))
 (q:forall s t,G.finish r (b s) (u s t)=G.start l (a s) (v s t))
 (h:forall s t,G.finish r (b s) (v s t)=G.finish r (b s) (w s t)).
Local Notation K:=(G.total_presentation l r X D a b F u v w p q h).
Local Notation bd:=(G.cap_boundary l r X D a b F u v w p q h).
Local Notation path:=(G.boundary_image l r X D a b F u v w p q h).
Let left (z:{s:S & F s*Circle}%type):=G.include_cap_graph l r X D a b z.1 (bd z.1 z.2).
Let right:=functor_sigma idmap (fun s=>@fst (F s) Circle).
Local Notation index:=(CapExplicitFlags.CapExplicitFlags.reindex l r X D a b F u v w p q h).
Local Notation disk:=(@fst (flag_triangle K) Circle).
Definition arc (t:flag_triangle K)(z:Circle):
 @pushl _ _ _ left right (FlagCells.boundary_loop K (t,z))=pushr t:=
 ap (pushl' left right) (path t.1 t.2 z) @ pglue' left right (t.1;(t.2,z)).
Definition beta (t:flag_triangle K)(z:Circle):
 ap index (pglue' (FlagCells.boundary_loop K) disk (t,z)) @ 1=1 @ arc t z.
Proof.
 destruct t as [s t]. rewrite concat_p1,concat_1p. unfold arc.
 refine (@equiv_pushout_pglue _ _ _ (FlagCells.boundary_loop K) disk _ _ _ left right
   (G.disks_and_circles F) equiv_idmap equiv_idmap
   (fun tz=>path (fst tz).1 (fst tz).2 (snd tz)) (fun _=>1) ((s;t),z) @ _).
 apply concat_p1.
Defined.
Context {Y:Type}(f:G.unsorted l r X D a b->Y)(center:S->Y)
 (radial:forall s z,f(G.include_cap_graph l r X D a b s z)=center s).
Let drawing:=RawPolarDrawing.RawPolarDrawing.drawing l r X D a b F bd f center radial.
Definition evaluates (t:flag_triangle K)(z:Circle):ap drawing (arc t z)=
  ap f (path t.1 t.2 z) @ radial t.1 (bd t.1 (t.2,z)).
Proof.
 unfold arc. rewrite ap_pp. apply concat2.
 - exact (ap_compose (pushl' left right) drawing (path t.1 t.2 z))^.
 - exact (@Pushout_rec_beta_pglue _ _ _ left right _ f (fun i=>center i.1)
        (fun i=>radial i.1 (bd i.1 i.2)) (t.1;(t.2,z))).
Defined.
End Sort.
End RawDrawingReindex.
