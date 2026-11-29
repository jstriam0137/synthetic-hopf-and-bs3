{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.Quaternionic where

-- A scaffold for the ACTUAL quaternionic uniform projection.
-- In contrast to the circle fibre, the S3 fibre has nontrivial higher
-- homotopy. Accordingly no pi7(S4)=Z equivalence is asserted here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation using (isSetPathImplicit)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Hopf.Spheres.Index using (quaternionic⁺)
open import HopfStable.Connectivity
import HopfStable.PositiveHopf as Positive

-- These vanishing groups follow from sphere connectivity, not from a
-- claimed calculation of the unknown higher homotopy of the fibre.
pi3S7-contractible : isContr (π' 3 (S₊∙ 7))
pi3S7-contractible =
  connected-pi'-contractible 2 (isConnectedSubtr 5 3 (sphereConnected 7))

pi4S7-contractible : isContr (π' 4 (S₊∙ 7))
pi4S7-contractible =
  connected-pi'-contractible 3 (isConnectedSubtr 6 2 (sphereConnected 7))

pi6S7-contractible : isContr (π' 6 (S₊∙ 7))
pi6S7-contractible = connected-pi'-contractible 5 (sphereConnected 7)

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Hopf = Positive.Construction quaternionic⁺ e raw leftAtUnit rightAtUnit
  open Hopf public using
    (projection-pointed; hopf-class; degree-to-hopf; degree-one-is-hopf;
     suspended-hopf-class; suspended-degree-to-hopf; suspended-degree-one-is-hopf;
     fibre-merely-pointed-sphere; fibre-groups-merely-spherical)
  module LES = Hopf.LES

  -- The true high-dimensional segment:
  -- pi7(F) → pi7(S7) → pi7(S4) → pi6(F) → pi6(S7)=0.
  -- F is merely pointed-equivalent to S3, as exported above.
  fibre-inclusion7 = LES.fib→A 6
  projection7 = LES.A→B 6
  connecting7 = LES.B→fib 5
  fibre-inclusion6 = LES.fib→A 5

  exact-at-pi7S7 : IsExact fibre-inclusion7 projection7
  im∈ker (exact-at-pi7S7 x) = LES.Im-fib→A⊂Ker-A→B 6 x
  ker∈im (exact-at-pi7S7 x) = LES.Ker-A→B⊂Im-fib→A 6 x

  exact-at-pi7S4 : IsExact projection7 connecting7
  im∈ker (exact-at-pi7S4 x) = LES.Im-A→B⊂Ker-B→fib 5 x
  ker∈im (exact-at-pi7S4 x) = LES.Ker-B→fib⊂Im-A→B 5 x

  exact-at-pi6-fibre : IsExact connecting7 fibre-inclusion6
  im∈ker (exact-at-pi6-fibre x) = LES.Im-B→fib⊂Ker-fib→A 5 x
  ker∈im (exact-at-pi6-fibre x) = LES.Ker-fib→A⊂Im-B→fib 5 x

  connecting7-surjective : isSurjective connecting7
  connecting7-surjective x =
    LES.Ker-fib→A⊂Im-B→fib 5 x
      (isContr→isProp pi6S7-contractible _ _)

  -- Transport the middle source into its calibrated integer coordinate.
  -- The resulting sequence is literally pi7(F) → Z → pi7(S4) → pi6(F) → 0.
  source-degree-basis = Positive.degree-basis 6

  fibre-to-integers : GroupHom (π'Gr 6 LES.fib) ℤGroup
  fibre-to-integers = compGroupHom fibre-inclusion7
    (GroupEquiv→GroupHom (invGroupEquiv source-degree-basis))

  exact-at-integers : IsExact fibre-to-integers degree-to-hopf
  im∈ker (exact-at-integers z) witness =
    LES.Im-fib→A⊂Ker-A→B 6 (equivFun (fst source-degree-basis) z)
      (Trunc.map (λ { (a , p) → a ,
        sym (secEq (fst source-degree-basis) (fst fibre-inclusion7 a))
        ∙ cong (equivFun (fst source-degree-basis)) p }) witness)
  ker∈im (exact-at-integers z) kernel =
    Trunc.map (λ { (a , p) → a ,
      cong (invEq (fst source-degree-basis)) p
      ∙ retEq (fst source-degree-basis) z })
      (LES.Ker-A→B⊂Im-fib→A 6 (equivFun (fst source-degree-basis) z) kernel)

  integer-exact-at-pi7S4 : IsExact degree-to-hopf connecting7
  im∈ker (integer-exact-at-pi7S4 x) witness =
    LES.Im-A→B⊂Ker-B→fib 5 x
      (Trunc.map (λ { (z , p) → equivFun (fst source-degree-basis) z , p }) witness)
  ker∈im (integer-exact-at-pi7S4 x) kernel =
    Trunc.map (λ { (a , p) → invEq (fst source-degree-basis) a ,
      cong (fst projection7) (secEq (fst source-degree-basis) a) ∙ p })
      (LES.Ker-B→fib⊂Im-A→B 5 x kernel)

  -- A different portion of the SAME LES does yield an equivalence:
  -- 0=pi4(S7) → pi4(S4) --δ--> pi3(F) → pi3(S7)=0.
  connecting4 : GroupHom (π'Gr 3 (S₊∙ 4)) (π'Gr 2 LES.fib)
  connecting4 = LES.B→fib 2

  connecting4-is-equivalence : isEquiv (fst connecting4)
  connecting4-is-equivalence =
    SES→isEquiv
      (isContr→≡UnitGroup pi4S7-contractible)
      (isContr→≡UnitGroup pi3S7-contractible)
      (LES.A→B 3) connecting4 (LES.fib→A 2)
      (LES.Ker-B→fib⊂Im-A→B 2)
      (LES.Ker-fib→A⊂Im-B→fib 2)

  connecting4-equivalence : GroupEquiv (π'Gr 3 (S₊∙ 4)) (π'Gr 2 LES.fib)
  fst (fst connecting4-equivalence) = fst connecting4
  snd (fst connecting4-equivalence) = connecting4-is-equivalence
  snd connecting4-equivalence = snd connecting4
