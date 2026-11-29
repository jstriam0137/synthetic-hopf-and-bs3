From HoTT Require Import Basics Types Truncations.
Require Import FlagCells FlagDisk.
Require ColoredCaps.
Local Open Scope path_scope.
Module StarSymmetry.
Inductive generator := xy | yz | flip_x.
Local Definition action0 (g:generator)(x:UnitVertex):UnitVertex := match g,x with
 | xy,V_v00=>V_v10
 | xy,V_v01=>V_v11
 | xy,V_v10=>V_v00
 | xy,V_v11=>V_v01
 | xy,V_v20=>V_v20
 | xy,V_v21=>V_v21
 | xy,V_e000=>V_e100
 | xy,V_e001=>V_e101
 | xy,V_e010=>V_e110
 | xy,V_e011=>V_e111
 | xy,V_e100=>V_e000
 | xy,V_e101=>V_e001
 | xy,V_e110=>V_e010
 | xy,V_e111=>V_e011
 | xy,V_e200=>V_e200
 | xy,V_e201=>V_e210
 | xy,V_e210=>V_e201
 | xy,V_e211=>V_e211
 | xy,V_f000=>V_f000
 | xy,V_f100=>V_f010
 | xy,V_f010=>V_f100
 | xy,V_f110=>V_f110
 | xy,V_f001=>V_f001
 | xy,V_f101=>V_f011
 | xy,V_f011=>V_f101
 | xy,V_f111=>V_f111
 | yz,V_v00=>V_v00
 | yz,V_v01=>V_v01
 | yz,V_v10=>V_v20
 | yz,V_v11=>V_v21
 | yz,V_v20=>V_v10
 | yz,V_v21=>V_v11
 | yz,V_e000=>V_e000
 | yz,V_e001=>V_e010
 | yz,V_e010=>V_e001
 | yz,V_e011=>V_e011
 | yz,V_e100=>V_e200
 | yz,V_e101=>V_e201
 | yz,V_e110=>V_e210
 | yz,V_e111=>V_e211
 | yz,V_e200=>V_e100
 | yz,V_e201=>V_e101
 | yz,V_e210=>V_e110
 | yz,V_e211=>V_e111
 | yz,V_f000=>V_f000
 | yz,V_f100=>V_f100
 | yz,V_f010=>V_f001
 | yz,V_f110=>V_f101
 | yz,V_f001=>V_f010
 | yz,V_f101=>V_f110
 | yz,V_f011=>V_f011
 | yz,V_f111=>V_f111
 | flip_x,V_v00=>V_v01
 | flip_x,V_v01=>V_v00
 | flip_x,V_v10=>V_v10
 | flip_x,V_v11=>V_v11
 | flip_x,V_v20=>V_v20
 | flip_x,V_v21=>V_v21
 | flip_x,V_e000=>V_e000
 | flip_x,V_e001=>V_e001
 | flip_x,V_e010=>V_e010
 | flip_x,V_e011=>V_e011
 | flip_x,V_e100=>V_e110
 | flip_x,V_e101=>V_e111
 | flip_x,V_e110=>V_e100
 | flip_x,V_e111=>V_e101
 | flip_x,V_e200=>V_e210
 | flip_x,V_e201=>V_e211
 | flip_x,V_e210=>V_e200
 | flip_x,V_e211=>V_e201
 | flip_x,V_f000=>V_f100
 | flip_x,V_f100=>V_f000
 | flip_x,V_f010=>V_f110
 | flip_x,V_f110=>V_f010
 | flip_x,V_f001=>V_f101
 | flip_x,V_f101=>V_f001
 | flip_x,V_f011=>V_f111
 | flip_x,V_f111=>V_f011
 end.
Local Definition permutation0 (g:generator):UnitVertex<~>UnitVertex.
Proof. refine (Build_Equiv _ _ (action0 g) _). apply isequiv_involution. destruct g;intros [];reflexivity. Defined.
Local Definition action1 (g:generator)(x:UnitEdge):UnitEdge := match g,x with
 | xy,E_a0001=>E_a1000
 | xy,E_a0002=>E_a1002
 | xy,E_a0011=>E_a1010
 | xy,E_a0012=>E_a1012
 | xy,E_a0101=>E_a1100
 | xy,E_a0102=>E_a1102
 | xy,E_a0111=>E_a1110
 | xy,E_a0112=>E_a1112
 | xy,E_a1000=>E_a0001
 | xy,E_a1002=>E_a0002
 | xy,E_a1010=>E_a0011
 | xy,E_a1012=>E_a0012
 | xy,E_a1100=>E_a0101
 | xy,E_a1102=>E_a0102
 | xy,E_a1110=>E_a0111
 | xy,E_a1112=>E_a0112
 | xy,E_a2000=>E_a2001
 | xy,E_a2001=>E_a2000
 | xy,E_a2010=>E_a2101
 | xy,E_a2011=>E_a2100
 | xy,E_a2100=>E_a2011
 | xy,E_a2101=>E_a2010
 | xy,E_a2110=>E_a2111
 | xy,E_a2111=>E_a2110
 | xy,E_b0000=>E_b0001
 | xy,E_c0000=>E_c0001
 | xy,E_b0001=>E_b0000
 | xy,E_c0001=>E_c0000
 | xy,E_b0002=>E_b0002
 | xy,E_c0002=>E_c0002
 | xy,E_b1000=>E_b0101
 | xy,E_c1000=>E_c0101
 | xy,E_b1001=>E_b0100
 | xy,E_c1001=>E_c0100
 | xy,E_b1002=>E_b0102
 | xy,E_c1002=>E_c0102
 | xy,E_b0100=>E_b1001
 | xy,E_c0100=>E_c1001
 | xy,E_b0101=>E_b1000
 | xy,E_c0101=>E_c1000
 | xy,E_b0102=>E_b1002
 | xy,E_c0102=>E_c1002
 | xy,E_b1100=>E_b1101
 | xy,E_c1100=>E_c1101
 | xy,E_b1101=>E_b1100
 | xy,E_c1101=>E_c1100
 | xy,E_b1102=>E_b1102
 | xy,E_c1102=>E_c1102
 | xy,E_b0010=>E_b0011
 | xy,E_c0010=>E_c0011
 | xy,E_b0011=>E_b0010
 | xy,E_c0011=>E_c0010
 | xy,E_b0012=>E_b0012
 | xy,E_c0012=>E_c0012
 | xy,E_b1010=>E_b0111
 | xy,E_c1010=>E_c0111
 | xy,E_b1011=>E_b0110
 | xy,E_c1011=>E_c0110
 | xy,E_b1012=>E_b0112
 | xy,E_c1012=>E_c0112
 | xy,E_b0110=>E_b1011
 | xy,E_c0110=>E_c1011
 | xy,E_b0111=>E_b1010
 | xy,E_c0111=>E_c1010
 | xy,E_b0112=>E_b1012
 | xy,E_c0112=>E_c1012
 | xy,E_b1110=>E_b1111
 | xy,E_c1110=>E_c1111
 | xy,E_b1111=>E_b1110
 | xy,E_c1111=>E_c1110
 | xy,E_b1112=>E_b1112
 | xy,E_c1112=>E_c1112
 | yz,E_a0001=>E_a0002
 | yz,E_a0002=>E_a0001
 | yz,E_a0011=>E_a0102
 | yz,E_a0012=>E_a0101
 | yz,E_a0101=>E_a0012
 | yz,E_a0102=>E_a0011
 | yz,E_a0111=>E_a0112
 | yz,E_a0112=>E_a0111
 | yz,E_a1000=>E_a2000
 | yz,E_a1002=>E_a2001
 | yz,E_a1010=>E_a2010
 | yz,E_a1012=>E_a2011
 | yz,E_a1100=>E_a2100
 | yz,E_a1102=>E_a2101
 | yz,E_a1110=>E_a2110
 | yz,E_a1112=>E_a2111
 | yz,E_a2000=>E_a1000
 | yz,E_a2001=>E_a1002
 | yz,E_a2010=>E_a1010
 | yz,E_a2011=>E_a1012
 | yz,E_a2100=>E_a1100
 | yz,E_a2101=>E_a1102
 | yz,E_a2110=>E_a1110
 | yz,E_a2111=>E_a1112
 | yz,E_b0000=>E_b0000
 | yz,E_c0000=>E_c0000
 | yz,E_b0001=>E_b0002
 | yz,E_c0001=>E_c0002
 | yz,E_b0002=>E_b0001
 | yz,E_c0002=>E_c0001
 | yz,E_b1000=>E_b1000
 | yz,E_c1000=>E_c1000
 | yz,E_b1001=>E_b1002
 | yz,E_c1001=>E_c1002
 | yz,E_b1002=>E_b1001
 | yz,E_c1002=>E_c1001
 | yz,E_b0100=>E_b0010
 | yz,E_c0100=>E_c0010
 | yz,E_b0101=>E_b0012
 | yz,E_c0101=>E_c0012
 | yz,E_b0102=>E_b0011
 | yz,E_c0102=>E_c0011
 | yz,E_b1100=>E_b1010
 | yz,E_c1100=>E_c1010
 | yz,E_b1101=>E_b1012
 | yz,E_c1101=>E_c1012
 | yz,E_b1102=>E_b1011
 | yz,E_c1102=>E_c1011
 | yz,E_b0010=>E_b0100
 | yz,E_c0010=>E_c0100
 | yz,E_b0011=>E_b0102
 | yz,E_c0011=>E_c0102
 | yz,E_b0012=>E_b0101
 | yz,E_c0012=>E_c0101
 | yz,E_b1010=>E_b1100
 | yz,E_c1010=>E_c1100
 | yz,E_b1011=>E_b1102
 | yz,E_c1011=>E_c1102
 | yz,E_b1012=>E_b1101
 | yz,E_c1012=>E_c1101
 | yz,E_b0110=>E_b0110
 | yz,E_c0110=>E_c0110
 | yz,E_b0111=>E_b0112
 | yz,E_c0111=>E_c0112
 | yz,E_b0112=>E_b0111
 | yz,E_c0112=>E_c0111
 | yz,E_b1110=>E_b1110
 | yz,E_c1110=>E_c1110
 | yz,E_b1111=>E_b1112
 | yz,E_c1111=>E_c1112
 | yz,E_b1112=>E_b1111
 | yz,E_c1112=>E_c1111
 | flip_x,E_a0001=>E_a0001
 | flip_x,E_a0002=>E_a0002
 | flip_x,E_a0011=>E_a0011
 | flip_x,E_a0012=>E_a0012
 | flip_x,E_a0101=>E_a0101
 | flip_x,E_a0102=>E_a0102
 | flip_x,E_a0111=>E_a0111
 | flip_x,E_a0112=>E_a0112
 | flip_x,E_a1000=>E_a1100
 | flip_x,E_a1002=>E_a1102
 | flip_x,E_a1010=>E_a1110
 | flip_x,E_a1012=>E_a1112
 | flip_x,E_a1100=>E_a1000
 | flip_x,E_a1102=>E_a1002
 | flip_x,E_a1110=>E_a1010
 | flip_x,E_a1112=>E_a1012
 | flip_x,E_a2000=>E_a2100
 | flip_x,E_a2001=>E_a2101
 | flip_x,E_a2010=>E_a2110
 | flip_x,E_a2011=>E_a2111
 | flip_x,E_a2100=>E_a2000
 | flip_x,E_a2101=>E_a2001
 | flip_x,E_a2110=>E_a2010
 | flip_x,E_a2111=>E_a2011
 | flip_x,E_b0000=>E_b1000
 | flip_x,E_c0000=>E_c1000
 | flip_x,E_b0001=>E_b1001
 | flip_x,E_c0001=>E_c1001
 | flip_x,E_b0002=>E_b1002
 | flip_x,E_c0002=>E_c1002
 | flip_x,E_b1000=>E_b0000
 | flip_x,E_c1000=>E_c0000
 | flip_x,E_b1001=>E_b0001
 | flip_x,E_c1001=>E_c0001
 | flip_x,E_b1002=>E_b0002
 | flip_x,E_c1002=>E_c0002
 | flip_x,E_b0100=>E_b1100
 | flip_x,E_c0100=>E_c1100
 | flip_x,E_b0101=>E_b1101
 | flip_x,E_c0101=>E_c1101
 | flip_x,E_b0102=>E_b1102
 | flip_x,E_c0102=>E_c1102
 | flip_x,E_b1100=>E_b0100
 | flip_x,E_c1100=>E_c0100
 | flip_x,E_b1101=>E_b0101
 | flip_x,E_c1101=>E_c0101
 | flip_x,E_b1102=>E_b0102
 | flip_x,E_c1102=>E_c0102
 | flip_x,E_b0010=>E_b1010
 | flip_x,E_c0010=>E_c1010
 | flip_x,E_b0011=>E_b1011
 | flip_x,E_c0011=>E_c1011
 | flip_x,E_b0012=>E_b1012
 | flip_x,E_c0012=>E_c1012
 | flip_x,E_b1010=>E_b0010
 | flip_x,E_c1010=>E_c0010
 | flip_x,E_b1011=>E_b0011
 | flip_x,E_c1011=>E_c0011
 | flip_x,E_b1012=>E_b0012
 | flip_x,E_c1012=>E_c0012
 | flip_x,E_b0110=>E_b1110
 | flip_x,E_c0110=>E_c1110
 | flip_x,E_b0111=>E_b1111
 | flip_x,E_c0111=>E_c1111
 | flip_x,E_b0112=>E_b1112
 | flip_x,E_c0112=>E_c1112
 | flip_x,E_b1110=>E_b0110
 | flip_x,E_c1110=>E_c0110
 | flip_x,E_b1111=>E_b0111
 | flip_x,E_c1111=>E_c0111
 | flip_x,E_b1112=>E_b0112
 | flip_x,E_c1112=>E_c0112
 end.
Local Definition permutation1 (g:generator):UnitEdge<~>UnitEdge.
Proof. refine (Build_Equiv _ _ (action1 g) _). apply isequiv_involution. destruct g;intros [];reflexivity. Defined.
Local Definition action2 (g:generator)(x:flag_triangle full_presentation):flag_triangle full_presentation := match g,x with
 | xy,inr tt=>inl F_t00010
 | xy,inl F_t00002=>inl F_t00012
 | xy,inl F_t00010=>inr tt
 | xy,inl F_t00012=>inl F_t00002
 | xy,inl F_t00020=>inl F_t00021
 | xy,inl F_t00021=>inl F_t00020
 | xy,inl F_t10001=>inl F_t01010
 | xy,inl F_t10002=>inl F_t01012
 | xy,inl F_t10010=>inl F_t01001
 | xy,inl F_t10012=>inl F_t01002
 | xy,inl F_t10020=>inl F_t01021
 | xy,inl F_t10021=>inl F_t01020
 | xy,inl F_t01001=>inl F_t10010
 | xy,inl F_t01002=>inl F_t10012
 | xy,inl F_t01010=>inl F_t10001
 | xy,inl F_t01012=>inl F_t10002
 | xy,inl F_t01020=>inl F_t10021
 | xy,inl F_t01021=>inl F_t10020
 | xy,inl F_t11001=>inl F_t11010
 | xy,inl F_t11002=>inl F_t11012
 | xy,inl F_t11010=>inl F_t11001
 | xy,inl F_t11012=>inl F_t11002
 | xy,inl F_t11020=>inl F_t11021
 | xy,inl F_t11021=>inl F_t11020
 | xy,inl F_t00101=>inl F_t00110
 | xy,inl F_t00102=>inl F_t00112
 | xy,inl F_t00110=>inl F_t00101
 | xy,inl F_t00112=>inl F_t00102
 | xy,inl F_t00120=>inl F_t00121
 | xy,inl F_t00121=>inl F_t00120
 | xy,inl F_t10101=>inl F_t01110
 | xy,inl F_t10102=>inl F_t01112
 | xy,inl F_t10110=>inl F_t01101
 | xy,inl F_t10112=>inl F_t01102
 | xy,inl F_t10120=>inl F_t01121
 | xy,inl F_t10121=>inl F_t01120
 | xy,inl F_t01101=>inl F_t10110
 | xy,inl F_t01102=>inl F_t10112
 | xy,inl F_t01110=>inl F_t10101
 | xy,inl F_t01112=>inl F_t10102
 | xy,inl F_t01120=>inl F_t10121
 | xy,inl F_t01121=>inl F_t10120
 | xy,inl F_t11101=>inl F_t11110
 | xy,inl F_t11102=>inl F_t11112
 | xy,inl F_t11110=>inl F_t11101
 | xy,inl F_t11112=>inl F_t11102
 | xy,inl F_t11120=>inl F_t11121
 | xy,inl F_t11121=>inl F_t11120
 | yz,inr tt=>inl F_t00002
 | yz,inl F_t00002=>inr tt
 | yz,inl F_t00010=>inl F_t00020
 | yz,inl F_t00012=>inl F_t00021
 | yz,inl F_t00020=>inl F_t00010
 | yz,inl F_t00021=>inl F_t00012
 | yz,inl F_t10001=>inl F_t10002
 | yz,inl F_t10002=>inl F_t10001
 | yz,inl F_t10010=>inl F_t10020
 | yz,inl F_t10012=>inl F_t10021
 | yz,inl F_t10020=>inl F_t10010
 | yz,inl F_t10021=>inl F_t10012
 | yz,inl F_t01001=>inl F_t00102
 | yz,inl F_t01002=>inl F_t00101
 | yz,inl F_t01010=>inl F_t00120
 | yz,inl F_t01012=>inl F_t00121
 | yz,inl F_t01020=>inl F_t00110
 | yz,inl F_t01021=>inl F_t00112
 | yz,inl F_t11001=>inl F_t10102
 | yz,inl F_t11002=>inl F_t10101
 | yz,inl F_t11010=>inl F_t10120
 | yz,inl F_t11012=>inl F_t10121
 | yz,inl F_t11020=>inl F_t10110
 | yz,inl F_t11021=>inl F_t10112
 | yz,inl F_t00101=>inl F_t01002
 | yz,inl F_t00102=>inl F_t01001
 | yz,inl F_t00110=>inl F_t01020
 | yz,inl F_t00112=>inl F_t01021
 | yz,inl F_t00120=>inl F_t01010
 | yz,inl F_t00121=>inl F_t01012
 | yz,inl F_t10101=>inl F_t11002
 | yz,inl F_t10102=>inl F_t11001
 | yz,inl F_t10110=>inl F_t11020
 | yz,inl F_t10112=>inl F_t11021
 | yz,inl F_t10120=>inl F_t11010
 | yz,inl F_t10121=>inl F_t11012
 | yz,inl F_t01101=>inl F_t01102
 | yz,inl F_t01102=>inl F_t01101
 | yz,inl F_t01110=>inl F_t01120
 | yz,inl F_t01112=>inl F_t01121
 | yz,inl F_t01120=>inl F_t01110
 | yz,inl F_t01121=>inl F_t01112
 | yz,inl F_t11101=>inl F_t11102
 | yz,inl F_t11102=>inl F_t11101
 | yz,inl F_t11110=>inl F_t11120
 | yz,inl F_t11112=>inl F_t11121
 | yz,inl F_t11120=>inl F_t11110
 | yz,inl F_t11121=>inl F_t11112
 | flip_x,inr tt=>inl F_t10001
 | flip_x,inl F_t00002=>inl F_t10002
 | flip_x,inl F_t00010=>inl F_t10010
 | flip_x,inl F_t00012=>inl F_t10012
 | flip_x,inl F_t00020=>inl F_t10020
 | flip_x,inl F_t00021=>inl F_t10021
 | flip_x,inl F_t10001=>inr tt
 | flip_x,inl F_t10002=>inl F_t00002
 | flip_x,inl F_t10010=>inl F_t00010
 | flip_x,inl F_t10012=>inl F_t00012
 | flip_x,inl F_t10020=>inl F_t00020
 | flip_x,inl F_t10021=>inl F_t00021
 | flip_x,inl F_t01001=>inl F_t11001
 | flip_x,inl F_t01002=>inl F_t11002
 | flip_x,inl F_t01010=>inl F_t11010
 | flip_x,inl F_t01012=>inl F_t11012
 | flip_x,inl F_t01020=>inl F_t11020
 | flip_x,inl F_t01021=>inl F_t11021
 | flip_x,inl F_t11001=>inl F_t01001
 | flip_x,inl F_t11002=>inl F_t01002
 | flip_x,inl F_t11010=>inl F_t01010
 | flip_x,inl F_t11012=>inl F_t01012
 | flip_x,inl F_t11020=>inl F_t01020
 | flip_x,inl F_t11021=>inl F_t01021
 | flip_x,inl F_t00101=>inl F_t10101
 | flip_x,inl F_t00102=>inl F_t10102
 | flip_x,inl F_t00110=>inl F_t10110
 | flip_x,inl F_t00112=>inl F_t10112
 | flip_x,inl F_t00120=>inl F_t10120
 | flip_x,inl F_t00121=>inl F_t10121
 | flip_x,inl F_t10101=>inl F_t00101
 | flip_x,inl F_t10102=>inl F_t00102
 | flip_x,inl F_t10110=>inl F_t00110
 | flip_x,inl F_t10112=>inl F_t00112
 | flip_x,inl F_t10120=>inl F_t00120
 | flip_x,inl F_t10121=>inl F_t00121
 | flip_x,inl F_t01101=>inl F_t11101
 | flip_x,inl F_t01102=>inl F_t11102
 | flip_x,inl F_t01110=>inl F_t11110
 | flip_x,inl F_t01112=>inl F_t11112
 | flip_x,inl F_t01120=>inl F_t11120
 | flip_x,inl F_t01121=>inl F_t11121
 | flip_x,inl F_t11101=>inl F_t01101
 | flip_x,inl F_t11102=>inl F_t01102
 | flip_x,inl F_t11110=>inl F_t01110
 | flip_x,inl F_t11112=>inl F_t01112
 | flip_x,inl F_t11120=>inl F_t01120
 | flip_x,inl F_t11121=>inl F_t01121
 end.
Local Definition permutation2 (g:generator):flag_triangle full_presentation<~>flag_triangle full_presentation.
Proof. refine (Build_Equiv _ _ (action2 g) _). apply isequiv_involution. destruct g;intros [[]|[]];reflexivity. Defined.
Local Definition move `{Univalence}(g:generator):{p:full_presentation=full_presentation & transport flag_vertex p == permutation0 g}.
Proof. refine (ColoredCaps.ColoredCaps.presentation_path_vertices full_presentation full_presentation (permutation0 g) (permutation1 g) (permutation2 g) _ _ _ _ _ _).
 - destruct g;intros [];reflexivity. - destruct g;intros [];reflexivity.
 - destruct g;intros [[]|[]];reflexivity. - destruct g;intros [[]|[]];reflexivity. - destruct g;intros [[]|[]];reflexivity.
 - apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate].
Defined.
Section AllVertices.
Context `{Univalence} (Q:forall P:FlagPresentation,flag_vertex P->Type).
Local Definition step (g:generator)(v:UnitVertex):Q full_presentation (action0 g v)->Q full_presentation v.
Proof. pose (p:=path_sigma' flag_vertex (move g).1 ((move g).2 v)).
 exact (transport (fun z:{P:FlagPresentation & flag_vertex P}=>Q z.1 z.2)
  (p: (full_presentation;v)=(full_presentation;action0 g v))^).
Defined.
Definition induction (corner:Q full_presentation V_v01)(middle:Q full_presentation V_e011)(face:Q full_presentation V_f111):
 forall v,Q full_presentation v.
Proof. intros [].
 - exact (step flip_x V_v00 corner).
 - exact corner.
 - exact (step xy V_v10 (step flip_x V_v00 corner)).
 - exact (step xy V_v11 corner).
 - exact (step yz V_v20 (step xy V_v10 (step flip_x V_v00 corner))).
 - exact (step yz V_v21 (step xy V_v11 corner)).
 - exact (step xy V_e000 (step yz V_e100 (step flip_x V_e200 (step xy V_e210 (step yz V_e201 (step flip_x V_e101 (step xy V_e111 middle))))))).
 - exact (step xy V_e001 (step flip_x V_e101 (step xy V_e111 middle))).
 - exact (step yz V_e010 (step xy V_e001 (step flip_x V_e101 (step xy V_e111 middle)))).
 - exact middle.
 - exact (step yz V_e100 (step flip_x V_e200 (step xy V_e210 (step yz V_e201 (step flip_x V_e101 (step xy V_e111 middle)))))).
 - exact (step flip_x V_e101 (step xy V_e111 middle)).
 - exact (step xy V_e110 (step yz V_e010 (step xy V_e001 (step flip_x V_e101 (step xy V_e111 middle))))).
 - exact (step xy V_e111 middle).
 - exact (step flip_x V_e200 (step xy V_e210 (step yz V_e201 (step flip_x V_e101 (step xy V_e111 middle))))).
 - exact (step yz V_e201 (step flip_x V_e101 (step xy V_e111 middle))).
 - exact (step xy V_e210 (step yz V_e201 (step flip_x V_e101 (step xy V_e111 middle)))).
 - exact (step yz V_e211 (step xy V_e111 middle)).
 - exact (step flip_x V_f000 (step xy V_f100 (step yz V_f010 (step flip_x V_f001 (step xy V_f101 (step flip_x V_f011 face)))))).
 - exact (step xy V_f100 (step yz V_f010 (step flip_x V_f001 (step xy V_f101 (step flip_x V_f011 face))))).
 - exact (step yz V_f010 (step flip_x V_f001 (step xy V_f101 (step flip_x V_f011 face)))).
 - exact (step yz V_f110 (step xy V_f101 (step flip_x V_f011 face))).
 - exact (step flip_x V_f001 (step xy V_f101 (step flip_x V_f011 face))).
 - exact (step xy V_f101 (step flip_x V_f011 face)).
 - exact (step flip_x V_f011 face).
 - exact face.
Defined.
End AllVertices.
End StarSymmetry.
