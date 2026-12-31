{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43IntegralTriangles where

-- The third square on a reduction has both a chosen integral lift
-- and a compatible degree-five relation. Keep the two degrees together
-- so the intermediate integral class is the same in both reductions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import PointwiseAdem using (E; add)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import R43ThirdAdem
import FirstSquareAt as O
module D47 = O.At 45
module D49 = O.At 47
module D50 = O.At 48
module D51 = O.At 49
module D52 = O.At 50
module D53 = O.At 51
private module D54 = O.At 52 using (beta; first; reads)
module D55 = O.At 53
private module D56 = O.At 54 using (first; reads)
module D57 = O.At 55
module D58 = O.At 56
module D59 = O.At 57
module D60 = O.At 58

Q : E 58 → E 61
Q t = D60.first (Sq⁺ 58 2 t)
zero : Q (0ₖ 58) ≡ 0ₖ 61
zero = cong D60.first (Sq⁺-zero 58 2) ∙ D60.zero-at

abstract
  third58 : (x : E 58) → Q x ≡ Sq⁺ 58 3 x
  third58 x = D60.reads refl (Sq⁺∙ 60 1) refl (Sq⁺ 58 2 x) ∙ sq-1-2-58 x
  third52 : (x : E 52) → D54.first (Sq⁺ 52 2 x) ≡ Sq⁺ 52 3 x
  third52 x = D54.reads refl (Sq⁺∙ 54 1) refl (Sq⁺ 52 2 x) ∙ sq-1-2-52 x

  square52 : (z : typ D52.Z) →
    Sq⁺ 55 2 (D54.first (Sq⁺ 52 2 (D52.red z))) ≡ D56.first (Sq⁺ 52 4 (D52.red z))
  square52 z = cong (Sq⁺ 55 2) (third52 x) ∙ sq-2-3-52 x
    ∙ cong (λ w → add 57 w (Sq⁺ 52 5 x))
      (cong (Sq⁺ 53 4) (sym (D52.reads refl (Sq⁺∙ 52 1) refl x) ∙ D52.integral z)
        ∙ Sq⁺-zero 53 4) ∙ lUnitₖ 57 _
    ∙ sym (D56.reads refl (Sq⁺∙ 56 1) refl (Sq⁺ 52 4 x) ∙ sq-1-4-52 x)
    where
    x : E 52
    x = D52.red z

  third55 : (x : E 55) → D57.first (Sq⁺ 55 2 x) ≡ Sq⁺ 55 3 x
  third55 x = D57.reads refl (Sq⁺∙ 57 1) refl (Sq⁺ 55 2 x) ∙ sq-1-2-55 x

  square55 : (z : typ D55.Z) →
    Sq⁺ 58 2 (D57.first (Sq⁺ 55 2 (D55.red z))) ≡ D59.first (Sq⁺ 55 4 (D55.red z))
  square55 z = cong (Sq⁺ 58 2) (third55 x) ∙ sq-2-3-55 x
    ∙ cong (λ w → add 60 w (Sq⁺ 55 5 x))
      (cong (Sq⁺ 56 4) (sym (D55.reads refl (Sq⁺∙ 55 1) refl x) ∙ D55.integral z)
        ∙ Sq⁺-zero 56 4) ∙ lUnitₖ 60 _
    ∙ sym (D59.reads refl (Sq⁺∙ 59 1) refl (Sq⁺ 55 4 x) ∙ sq-1-4-55 x)
    where
    x : E 55
    x = D55.red z

U : typ D52.Z → typ D55.Z
U z = D54.beta (Sq⁺ 52 2 (D52.red z))
P : typ D55.Z → E 58
P z = D57.first (Sq⁺ 55 2 (D55.red z))
R : typ D55.Z → E 59
R z = Sq⁺ 55 4 (D55.red z)
L : typ D52.Z → E 58
L z = Sq⁺ 54 4 (Sq⁺ 52 2 (D52.red z))
abstract
  link : (z : typ D52.Z) → R (U z) ≡ D58.first (L z)
  link z = cong (Sq⁺ 55 4) (third52 (D52.red z)) ∙ sq-4-3-52 (D52.red z)
    ∙ sym (D58.reads refl (Sq⁺∙ 58 1) refl (L z) ∙ sq-1-4-54 (Sq⁺ 52 2 (D52.red z)))
