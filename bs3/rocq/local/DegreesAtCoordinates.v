From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import OrbitCohomology.
Require SmallCoordinateAssembly SizedDegreeAssembly.
Module DegreesAtCoordinates.
Local Notation coord:=LowerOrbitTests.LowerOrbitTests.group_coordinates.
Local Notation test:=SizedDegreeAssembly.SizedDegreeAssembly.test.
Local Notation coeff:=SmallLowerAssembly.SmallLowerAssembly.coeff.
Local Notation second:=SecondOrbitExactness.SecondOrbitExactness.exact_at.
Section Span.
Context `{Univalence}{J U V L W:Type}{u:J->U}{v:J->V}{j:J}{l:Pushout u v->L}{r:Pushout u v->W}.
Context (coordinates:merely(coord u v j l r)).
Let b:=pushl' u v (u j).
Definition upper_five (_:merely(coord u v j l r))(h:forall (l0:Pushout u v->L)(q:J)(a:Pushout u v),test l0 r a 5):test l r b 5:=h l j b.
Context (n3:forall (l0:Pushout u v->L)(a:Pushout u v)(A:AbGroup@{Set}),null_overlap_restrictions l0 r a(coeff A 3))
 (n4:forall (l0:Pushout u v->L)(a:Pushout u v),test l0 r a 4).
Context (cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)(cl:IsConnected(Tr 0)L)(cw:IsConnected(Tr 0)W)
 (low:LowerTestAssembly.LowerTestAssembly.diagonal_extension v).
Definition tests (h2:forall A:AbGroup@{Set},second u v l r(coeff A 3)):=
 SmallCoordinateAssembly.SmallCoordinateAssembly.tests b
 (SizedDegreeAssembly.SizedDegreeAssembly.tests n3 n4 cj cu cv cl cw low j l b) h2 coordinates.
End Span.
End DegreesAtCoordinates.
