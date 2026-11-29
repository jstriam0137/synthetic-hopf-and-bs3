From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import OrbitCohomology.
Require SmallLowerAssembly SizedDegreeAssembly.
Module SmallCoordinateAssembly.
Module L:=SmallLowerAssembly.SmallLowerAssembly.
Module D:=SizedDegreeAssembly.SizedDegreeAssembly.
Module K:=LowerOrbitTests.LowerOrbitTests.
Module E:=SecondOrbitExactness.SecondOrbitExactness.
Section Span.
Context `{Univalence}{J U V P X:Type}{u:J->U}{v:J->V}{j:J}{l:Pushout u v->P}{r:Pushout u v->X}.
Let chart:=K.group_coordinates u v j l r.
Let second:=forall A:AbGroup@{Set},E.exact_at u v l r (L.coeff A 3).
Definition exactness (build:chart->second)(c:merely chart):second:=
 fun A=>Trunc_rec (fun d=>build d A) c.
Context (b:Pushout u v).
Let suite:=prod(D.test l r b 2)(prod(D.test l r b 3)(D.test l r b 4)).
Definition tests (build:chart->second->suite)(h:second)(c:merely chart):suite:=
 Trunc_rec (fun d=>build d h) c.
End Span.
End SmallCoordinateAssembly.
