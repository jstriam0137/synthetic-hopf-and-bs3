From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology.
Require LowerTestAssembly.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module SmallLowerAssembly.
Module K:=LowerOrbitTests.LowerOrbitTests.
Module E:=SecondOrbitExactness.SecondOrbitExactness.
Definition coeff (A:AbGroup@{Set})(n:nat):pType@{Set}:=EilenbergMacLane@{Set Set} A n.
Section Geometry.
Context `{Univalence}{J U V L W:Type}(u:J->U)(v:J->V)(j:J)(l:Pushout u v->L)(r:Pushout u v->W)(b:Pushout u v).
Context (cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)(cl:IsConnected(Tr 0)L)(cw:IsConnected(Tr 0)W)
 (chart:K.group_coordinates u v j l r)(low:LowerTestAssembly.LowerTestAssembly.diagonal_extension v).
Context (A:AbGroup@{Set})(second:E.exact_at u v l r (coeff A 3)).
Definition null_second:null_overlap_restrictions l r b (coeff A 2):=E.transport_null u v l r (pointed_equiv_equiv(pequiv_loops_em_em A 2)) b
 (K.null_legs u v l r b (loops(coeff A 3)) (E.kernel u v l r (coeff A 3) second)).
Definition first_character:loop_restrictions_surject l r (coeff A 2).
Proof.
 intros z k. exact(CharacterPushout.CharacterPushout.splitting u v j l r cj cu cv cl cw (K.lifting u v j l r chart)
 [coeff A 2,z] (@isconnected_paths _ 0 _ (isconnected_em (G:=A) 1) z z)
 (@istrunc_paths _ 1 (istrunc_em (G:=A)(n:=2)) z z) k).
Defined.
Definition third_difference:loop_restrictions_surject l r (coeff A 3).
Proof.
 intro z. pose proof(@merely_path_is0connected _ (coeff A 3) (is0connected_em 2) (point (coeff A 3)) z) as p.
 strip_truncations. destruct p. exact(E.onto u v l r (coeff A 3) second
 (low _ (@istrunc_succ 1 _ (@istrunc_paths _ 1 (@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) _ _) _ _)))).
Defined.
End Geometry.
End SmallLowerAssembly.
