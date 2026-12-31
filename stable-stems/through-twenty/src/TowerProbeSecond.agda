{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeSecond where

-- The two requested readings of the universal class on K(𝔽₂,51).
-- The character in degree 59 is obtained by precomposition with Sq⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import TowerProbeCalculus using (module W; module With; weight)
import SingleEMBasis

private
  module A = SingleEMBasis.Window 50 12 (38 , refl) using (extend; generate)
  module P = SingleEMBasis.Window 50 11 (39 , refl) using (generate)
  module Q = SingleEMBasis.Window 50 3 (47 , refl) using (generate)
  module L = SingleEMBasis.Window 50 2 (48 , refl) using (generate)
  module R = With (W.extend A.extend weight)
  module V = AbGroupStr (snd (H (K 51) 63))
open R public using (χv; χv′; word; compute; accepted; bit; direct;
  read831; read102; read84; read921; read93; read111; read12;
  read8; read62; read512; read422; read431; read5111; read521; read71)
open W public using (u)

unique = R.unique A.generate

abstract
  first : (x : fst (H (K 51) 62)) → fst χv (SqRed⁺ 62 1 x) ≡ false
  first = R.first P.generate

  second : (x : fst (H (K 51) 54)) →
    fst χv (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 x)) V.+ SqRed⁺ 55 8 (SqRed⁺ 54 1 x)) ≡ false
  second = R.second Q.generate

  fifth : (x : fst (H (K 51) 53)) →
    fst χv′ (SqRed⁺ 54 5 (SqRed⁺ 53 1 x)) ≡ false
  fifth = R.fifth L.generate
