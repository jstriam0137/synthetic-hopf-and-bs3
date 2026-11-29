From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require RawPolarDrawing SortedRimGeometry RegionalRimTransfer.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RawChartFromRim.
Module G:=CapGluing.CapGluing.
Module R:=CapGraphEdges.CapGraphEdges.
Module C:=CapCellChart.CapCellChart.
Module Rim:=SortedRimGeometry.SortedRimGeometry.
Module Reg:=RegionalPolarChart.RegionalPolarChart.
Module Transfer:=RegionalRimTransfer.RegionalRimTransfer.
Section Chart.
Context {S V E Y:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s).
Local Notation I:=(G.include_cap_graph l r X D a b).
Local Notation B:=(G.Fcap l r X D a b).
Local Notation j:=(G.cap_equator l r X D a b).
Local Notation local_graph:=(G.unsorted_cap l r X D a b).
Let split:=@Build_Equiv _ _ (R.read_graph l r X D a b) (C.read_equiv l r X D a b).
Let local (s:S):=G.filter_graph l r (a s) (b s).
Local Notation region:=(R.read_cap l r X D a b).
Local Notation rim:=(Rim.rim l r X D a b).
Let part (s:S):=G.embed_equator l r (a s) (b s).
Local Notation outside:=(Rim.outside l r X D a b).
Local Notation inside:=(Rim.inside l r X D a b).
Local Notation included:=(Rim.included l r X D a b).
Context (one:IsTrunc 1 (G.unsorted l r X D a b)).
Let square:=Rim.seam l r X D a b (@istrunc_equiv_istrunc _ _ split 1 one).
Context (post:Join S (Coeq l r)->Y)(f:G.unsorted l r X D a b->Y)
 (radial:forall s z,f(I s z)=post(joinl s))
 (h:forall q,f(rim q)=post(joinr q))
 (m:forall s q,ap f (included s q)^ @ radial s (part s q)
              =h q @ ap post (jglue s q)^).
Let angular:=Transfer.angular B j split post f rim outside h.
Let meridian:=Transfer.meridian B j local_graph split local I region post f radial
      rim part outside inside included square h m.
Local Notation Hgraph:=(Reg.on_graph B j local_graph split local I region post f radial angular meridian).
Definition graph_on_rim (q:Coeq l r):
 Hgraph (rim q) @ ap post (ap (C.cone B j) (outside q))=h q.
Proof.
 pose (on_parts:=Reg.compare B j post (f o split^-1) angular
    (Reg.radius B j local_graph split local I region post f radial) meridian).
 change (((ap f (eissect split (rim q)))^ @ on_parts(split(rim q))) @
   ap post (ap (C.cone B j) (outside q))=h q).
 rewrite <- (ap_compose (C.cone B j) post (outside q)),concat_pp_p.
 rewrite <- (concat_Ap on_parts (outside q)),concat_p_pp.
 apply concat_p_Vp.
Defined.
Context (F:S->Type)(bd:forall s,F s*Circle->local_graph s).
Definition with_centers (center:S->Y)(rs:forall s z,f(I s z)=center s)
 (at_pole:forall s,center s=post(joinl s))(joins:forall s z,rs s z @ at_pole s=radial s z):=
 RawPolarDrawing.RawPolarDrawing.compare l r X D a b F bd post f center rs Hgraph at_pole
 (fun s z=>joins s z @ (Reg.on_region B j local_graph split local I region post f radial angular meridian s z)^).
Definition compare:=RawPolarDrawing.RawPolarDrawing.compare l r X D a b F bd post f
 (fun s=>post(joinl s)) radial Hgraph (fun _=>1)
 (fun s z=>concat_p1 _ @ (Reg.on_region B j local_graph split local I region post f radial angular meridian s z)^).
End Chart.
End RawChartFromRim.
