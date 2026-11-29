From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags FlagCells EquatorPolygon.
Require IncidenceFans FlagSquareColors SquareTriangleSectors.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module HexagonSectorCriterion.
Local Notation Rb := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Section Flag.
Context `{Univalence}(T:Rb)(i:axes T)(d:diags T).
Local Notation L := (signs T).
Local Notation C := (FlagSquareColors.FlagSquareColors.C T d).
Local Notation P := (signed_axis_presentation (axes T) L).
Local Notation pos := (FlagSquareColors.FlagSquareColors.positive_corner T i d).
Local Notation mc := (FlagSquareColors.FlagSquareColors.mixed_corner T i d).
Local Notation sides := (FlagNormalChart.FlagNormalChart.sides T i d).
Local Notation square_bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation face_bit := (SquareTriangleSectors.SquareTriangleSectors.face_bit T i d).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Context (dec_axis:DecidablePaths (axes T))(identify:forall x:C,Decidable(x=pos)).
Definition bit (x:C):Bool := if identify x then true else false.
Local Definition at_mixed (b:Bool):bit (mc b)=b :=
 FlagSquareColors.FlagSquareColors.normal_bit_identification T i d identify b.
Definition on_normal (x:C)(a:x.1.1=i) :
 square_bit (inr (inl x.1))=bit x.
Proof.
 destruct x as [[j w] mixed]. cbn in a. destruct a^.
 revert mixed. pattern w. apply (equiv_ind sides). intros [n|v] mixed.
 - unfold bit. pose (x:=((i;sides (inl n));mixed):C).
   assert (e:x=mc n) by (apply path_sigma_hprop;reflexivity).
   exact (SquareTriangleSectors.SquareTriangleSectors.read_normal T i d n @ (at_mixed n)^ @ ap bit e^).
 - exfalso. apply (inl_ne_inr _ _ ((FlagSquareColors.FlagSquareColors.constant_side T i d v)^ @ mixed)).
Defined.
Definition corner (x:C) : Bool + L i :=
 match @dec_paths _ dec_axis x.1.1 i with inl _=>inl (bit x)
 | inr h=>inr (x.1.2 (i;fun q=>h q^)) end.
Definition allows (t:flag_triangle P)(u:CapFlagCarriers.CapFlagCarriers.rank)
 (x:C)(h:inr (inl x.1)=rank t u): IncidenceFans.IncidenceFans.member (face_bit t) (corner x).
Proof.
 unfold corner. destruct (@dec_paths _ dec_axis x.1.1 i) as [a|no]; [|exact tt].
 destruct u; try discriminate h. exact ((ap square_bit h)^ @ on_normal x a).
Defined.
End Flag.
End HexagonSectorCriterion.
