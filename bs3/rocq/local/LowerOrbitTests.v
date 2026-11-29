From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import HomotopyGroup EMSpace.
Require Import OrbitCohomology.
Require CharacterPushout BinaryCharacterCoordinates.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module LowerOrbitTests.
Module F:=CharacterPushout.CharacterPushout.
Module B:=BinaryCharacterCoordinates.BinaryCharacterCoordinates.
Definition classes (X Y:Type):=Tr 0 (X->Y).
Definition pull {X Y Z:Type}(p:X->Y):classes Y Z->classes X Z:=Trunc_functor 0 (fun f=>f o p).
Definition zero {X:Type}(Z:pType):classes X Z:=tr(const(point Z)).
Section Geometry.
Context {J U V L T:Type}(u:J->U)(v:J->V)(j:J).
Let E:=Pushout u v. Let first:=pushl' u v. Let last:=pushr' u v.
Context (l:E->L)(r:E->T).
Local Notation pi:=F.pi.
Let left_axis:=grp_homo_compose (pi(F.lp u v j l))(pi(F.iu u v j)).
Let left_diag:=grp_homo_compose (pi(F.lp u v j l))(pi(F.iv u v j)).
Let right_axis:=grp_homo_compose (pi(F.rp u v j r))(pi(F.iu u v j)).
Let right_diag:=grp_homo_compose (pi(F.rp u v j r))(pi(F.iv u v j)).
Definition group_coordinates:=B.coordinates (pi(F.ju u j))(pi(F.jv v j)) left_axis left_diag right_axis right_diag.
Definition lifting `{Funext}(d:group_coordinates):F.character_lifting u v j l r:=
 B.lift (pi(F.ju u j))(pi(F.jv v j)) left_axis left_diag right_axis right_diag d.
Definition class_kernel (Z:pType):=
 forall (a:classes L Z)(b:classes T Z),
 pull(l o first)a=pull(r o first)b -> pull(l o last)a=pull(r o last)b ->
 prod (a=zero Z)(b=zero Z).
Definition null_legs `{Univalence}(base:E)(Z:pType)(ker:class_kernel Z):null_overlap_restrictions l r base Z.
Proof.
 intros f g e. strip_truncations.
 pose (k:=ker (tr f)(tr g)(ap tr(path_forall _ _ (fun s=>e(first s))))(ap tr(path_forall _ _ (fun s=>e(last s))))).
 pose proof ((equiv_path_Tr (n:=-1) f (const(point Z)))^-1 (fst k)) as a.
 pose proof ((equiv_path_Tr (n:=-1) g (const(point Z)))^-1 (snd k)) as b.
 strip_truncations. apply tr. split.
 - intro x. exact(apD10 a (l base) @ (apD10 a x)^).
 - intro y. exact(apD10 b (r base) @ (apD10 b y)^).
Defined.
Definition second `{Univalence}(cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)
 (cl:IsConnected(Tr 0)L)(ct:IsConnected(Tr 0)T)(d:group_coordinates)(base:E)
 (ker:forall A:AbGroup,class_kernel K(A,2)):pushout_cohomology_test l r base 2 :=
 fun A=>(null_legs base K(A,2) (ker A),F.second u v j l r cj cu cv cl ct (lifting d) A).
End Geometry.
End LowerOrbitTests.
