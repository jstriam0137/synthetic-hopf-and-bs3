From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.Groups Require Import Group Subgroup.
Require UniqueDiagonalCharacter LowerOrbitTests.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module GeometricSignSquare.
Local Notation pi:=CharacterPushout.CharacterPushout.pi.
Local Notation coord:=LowerOrbitTests.LowerOrbitTests.group_coordinates.
Local Notation ju:=CharacterPushout.CharacterPushout.ju.
Local Notation jv:=CharacterPushout.CharacterPushout.jv.
Local Notation iu:=CharacterPushout.CharacterPushout.iu.
Local Notation iv:=CharacterPushout.CharacterPushout.iv.
Local Notation lp:=CharacterPushout.CharacterPushout.lp.
Local Notation rp:=CharacterPushout.CharacterPushout.rp.
Local Notation G:=BinaryOctahedral.BinaryOctahedral.group.
Local Notation C:=BinaryOctahedral.BinaryOctahedral.common.
Local Notation Q:=BinaryOctahedral.BinaryOctahedral.q16.
Local Notation D:=BinaryOctahedral.BinaryOctahedral.dic3.
Local Notation S:=OctahedralRelations.OctahedralRelations.sign_group.
Section Commutativity.
Context `{Funext}{J U V L T:Type}(u:J->U)(v:J->V)(j:J).
Let E:=Pushout u v. Let b:=pushl' u v (u j).
Context (l:E->L)(r:E->T).
Let ll:=grp_homo_compose (pi(lp u v j l)) (pi(iu u v j)).
Let lr:=grp_homo_compose (pi(lp u v j l)) (pi(iv u v j)).
Let rl:=grp_homo_compose (pi(rp u v j r)) (pi(iu u v j)).
Let rr:=grp_homo_compose (pi(rp u v j r)) (pi(iv u v j)).
Definition meet q:ll(pi(ju u j)q)=lr(pi(jv v j)q).
Proof. apply(ap(fun x=>pi(lp u v j l)x)).
 exact((CharacterPushout.CharacterPushout.pi_comp (ju u j)(iu u v j)q)^ @
 CharacterPushout.CharacterPushout.pi_homotopy (CharacterPushout.CharacterPushout.square u v j) q @
 CharacterPushout.CharacterPushout.pi_comp (jv v j)(iv u v j)q).
Defined.
Definition charts (js:GroupIsomorphism (HomotopyGroup.Pi1 [J,j]) C)(us:GroupIsomorphism (HomotopyGroup.Pi1 [U,u j]) Q)
 (vs:GroupIsomorphism (HomotopyGroup.Pi1 [V,v j]) D)(ls:GroupIsomorphism (HomotopyGroup.Pi1 [L,l b]) S)(ts:GroupIsomorphism (HomotopyGroup.Pi1 [T,r b]) G)
 jsu jsv ax ru rv:coord u v j l r:=
 BinaryCharacterCoordinates.BinaryCharacterCoordinates.Build_coordinates (pi(ju u j))(pi(jv v j)) ll lr rl rr js us vs ls ts jsu jsv ax
 (UniqueDiagonalCharacter.UniqueDiagonalCharacter.diagonal (pi(ju u j))(pi(jv v j)) ll lr js us vs ls jsu jsv ax meet) ru rv.
End Commutativity.
End GeometricSignSquare.
