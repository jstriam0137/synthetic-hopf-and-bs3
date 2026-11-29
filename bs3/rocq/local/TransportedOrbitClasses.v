From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Colimits Require Import Pushout.
Require Import ProjectivePlane.
Require SmallOrbitDiagram SmallOrbitExactness SmallModelProperties.
Local Open Scope pointed_scope.
Module TransportedOrbitClasses.
Module D:=SmallOrbitDiagram.SmallOrbitDiagram.
Module P:=D.P.
Module M:=SmallModelProperties.SmallModelProperties.
Module E:=SmallOrbitExactness.SmallOrbitExactness.
Section Transfer.
Context `{Univalence}{J U V T:Type}(u:J->U)(v:J->V)(j:J)(l:Pushout u v->real_projective_plane)(r:Pushout u v->T).
Let h:=l o pushl' u v. Let k:=r o pushl' u v. Let b:=pushl' u v (u j).
Let Jp:=[J,j]. Let Up:=[U,u j]. Let Vp:=[V,v j]. Let Lp:=[real_projective_plane,l b]. Let Tp:=[T,r b].
Context (sj:IsSmall@{Set _} J)(su:IsSmall@{Set _} U)(sv:IsSmall@{Set _} V)(sl:IsSmall@{Set _} real_projective_plane)(st:IsSmall@{Set _} T).
Context (cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)(cl:IsConnected(Tr 0)real_projective_plane)(ct:IsConnected(Tr 0)T)
  (tj:IsTrunc 1(Tr 2 J))(tu:IsTrunc 1(Tr 2 U))(tv:IsTrunc 1(Tr 2 V))(tt:IsTrunc 1(Tr 2 T)).
Let v':=P.small_map v j sj sv. Let h':=P.small_map h (u j) su sl. Let k':=P.small_map k (u j) su st.
Definition from_chart
 (c:D.charts (P.model Jp sj)(P.model Up su)(P.model Vp sv)(P.model Lp sl)(P.model Tp st) v' h' k')(A:AbGroup@{Set}):=
 @E.exactness H J U V T u v l r 
 (P.model Jp sj)(P.model Up su)(P.model Vp sv)(P.model Lp sl)(P.model Tp st)
 (@equiv_smalltype _ sj)(@equiv_smalltype _ su)(@equiv_smalltype _ sv)(@equiv_smalltype _ sl)(@equiv_smalltype _ st)
 v' h' k' (P.on_points v j sj sv)(P.on_points h (u j) su sl)(P.on_points k (u j) su st)
 (M.connected sj cj)(M.connected su cu)(M.connected sv cv)(M.connected sl cl)(M.connected st ct)
 (M.one sj tj)(M.one su tu)(M.one sv tv)(M.one st tt)
 (@D.js _ _ _ _ _ _ _ _ c)(@D.us _ _ _ _ _ _ _ _ c)(@D.vs _ _ _ _ _ _ _ _ c)(@D.ls _ _ _ _ _ _ _ _ c)(@D.ts _ _ _ _ _ _ _ _ c)
 (@D.diagonal_square _ _ _ _ _ _ _ _ c)(@D.axis_square _ _ _ _ _ _ _ _ c)(@D.forget_square _ _ _ _ _ _ _ _ c) A.
Definition from_large (c:D.K.group_coordinates u v j l r):=
 from_chart (D.transfer u v j l r sj su sv sl st c).
End Transfer.
End TransportedOrbitClasses.
