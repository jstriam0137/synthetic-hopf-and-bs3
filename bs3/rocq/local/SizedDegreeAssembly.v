From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import OrbitCohomology.
Require SmallLowerAssembly LowerTestAssembly.
Local Open Scope path_scope.
Module SizedDegreeAssembly.
Module L:=SmallLowerAssembly.SmallLowerAssembly.
Module K:=LowerOrbitTests.LowerOrbitTests.
Module E:=SecondOrbitExactness.SecondOrbitExactness.
Definition test {O P W:Type}(l:O->P)(r:O->W)(b:O)(n:nat):=
 forall A:AbGroup@{Set},prod(null_overlap_restrictions l r b(L.coeff A n))(loop_restrictions_surject l r(L.coeff A n)).
Section Tests.
Context `{Univalence}{J U V P W:Type}{u:J->U}{v:J->V}{r:Pushout u v->W}.
Context (n3:forall (l:Pushout u v->P)(b:Pushout u v)(A:AbGroup@{Set}),null_overlap_restrictions l r b (L.coeff A 3))
 (n4:forall (l:Pushout u v->P)(b:Pushout u v),test l r b 4).
Context (cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)(cl:IsConnected(Tr 0)P)(cw:IsConnected(Tr 0)W)
 (low:LowerTestAssembly.LowerTestAssembly.diagonal_extension v).
Context (j:J)(l:Pushout u v->P)(b:Pushout u v)(d:K.group_coordinates u v j l r)
 (h2:forall A:AbGroup@{Set},E.exact_at u v l r (L.coeff A 3)).
Definition tests:prod(test l r b 2)(prod(test l r b 3)(test l r b 4)).
Proof.
 split;[intro A|split;[intro A|exact(n4 l b)]].
 - exact(L.null_second u v l r b A (h2 A),L.first_character u v j l r cj cu cv cl cw d A).
 - exact(n3 l b A,L.third_difference u v l r low A (h2 A)).
Defined.
End Tests.
End SizedDegreeAssembly.
