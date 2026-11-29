{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.HopfSpheresFromEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Homotopy.HSpace using (HSpace)
open import Hopf.Spheres.Index
import Hopf.Spheres.Real as R
import Hopf.Spheres.Complex as C
import Hopf.Spheres.Quaternionic as H
import Hopf.Spheres.OctonionicFromEvaluation as O
import Hopf.Spheres.PairGridSwapCarrierEvaluation9 as Swap
import Hopf.Spheres.Assembly as Assembly
open Assembly public using (raw)

unit : (a : AlgebraCase) → Sphere a
unit real = sphere-point real
unit complex = C.T.e
unit quaternionic = H.T.e
unit octonionic = O.T.e

module WithEvaluationData (native : Swap.Construction.BaseEvaluationData octonionic (Sphere octonionic) 8) where
  module Oct = O.Given native using (module Endpoint)
  divideLeft : (a : AlgebraCase) (x : Sphere a) → isEquiv (raw a x)
  divideLeft real = R.leftTranslations
  divideLeft complex = C.Endpoint.left
  divideLeft quaternionic = H.Endpoint.left
  divideLeft octonionic = Oct.Endpoint.left

  divideRight : (a : AlgebraCase) (y : Sphere a) → isEquiv (λ x → raw a x y)
  divideRight real = R.rightTranslations
  divideRight complex = C.Endpoint.right
  divideRight quaternionic = H.Endpoint.right
  divideRight octonionic = Oct.Endpoint.right

  module At (a : AlgebraCase) = Assembly.At a (unit a) (divideLeft a) (divideRight a)
