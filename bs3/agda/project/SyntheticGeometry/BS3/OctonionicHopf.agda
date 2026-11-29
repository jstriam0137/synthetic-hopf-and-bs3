{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.OctonionicHopf where

-- Doubling the specified associative quaternionic multiplication, retaining
-- its chosen associator in the mixed cell.  All sphere maps and fibers below
-- are built from that multiplication and its native Hopf family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as Join
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.QuaternionicImaginaries as Imaginary
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.LoopMultiplication as LM
import SyntheticGeometry.BS3.CayleyPlane as Cayley
import SyntheticGeometry.BS3.SevenSphereHopf as Seven

private
  variable ℓB : Level

module Construction (B : Pointed ℓB) (e : S₊∙ 3 ≃∙ Ω B)
  (multiply : S₊ 3 → S₊ 3 → S₊ 3)
  (left-unit : (x : S₊ 3) → multiply S.north x ≡ x)
  (right-unit : (x : S₊ 3) → multiply x S.north ≡ x)
  (product : (x y : S₊ 3) → e .fst .fst (multiply x y) ≡ e .fst .fst x ∙ e .fst .fst y)
  (associate : (x y z : S₊ 3) → multiply (multiply x y) z ≡ multiply x (multiply y z)) where
  module Imaginaries = Imaginary.Construction B e multiply left-unit right-unit product using (imaginaries)
  module Double = CD.Double (S₊ 2) Imaginaries.imaginaries associate using (multiply; unit-left; unit-right)
  abstract
    coordinates : (Join.join (S₊ 3) (S₊ 3) , Join.inl S.north) ≃∙ S₊∙ 7
    coordinates = joinSphereEquiv∙ 3 3
  inverse-point : invEq (coordinates .fst) (ptSn 7) ≡ Join.inl S.north
  inverse-point = invEquiv∙ coordinates .snd

  octonion-product : S₊ 7 → S₊ 7 → S₊ 7
  octonion-product x y = coordinates .fst .fst
    (Double.multiply (invEq (coordinates .fst) x) (invEq (coordinates .fst) y))
  abstract
    octonion-left-unit : (x : S₊ 7) → octonion-product (ptSn 7) x ≡ x
    octonion-left-unit x = cong (coordinates .fst .fst)
      (cong (λ z → Double.multiply z (invEq (coordinates .fst) x)) inverse-point
        ∙ Double.unit-left (invEq (coordinates .fst) x)) ∙ secEq (coordinates .fst) x
    octonion-right-unit : (x : S₊ 7) → octonion-product x (ptSn 7) ≡ x
    octonion-right-unit x = cong (coordinates .fst .fst)
      (cong (Double.multiply (invEq (coordinates .fst) x)) inverse-point
        ∙ Double.unit-right (invEq (coordinates .fst) x)) ∙ secEq (coordinates .fst) x

  module Geometry = Seven.Construction octonion-product octonion-left-unit octonion-right-unit
    using (Family; total; projection; base-fiber; all-fibers; inclusion; module Plane)
  open Geometry using (Family; total; projection; base-fiber; all-fibers; inclusion; module Plane) public

module FromLoops {ℓB : Level} (B : Pointed ℓB) (e : S₊∙ 3 ≃∙ Ω B) = Construction B e
  (LM.multiply B (S₊∙ 3) e) (LM.unit-left B (S₊∙ 3) e) (LM.unit-right B (S₊∙ 3) e)
  (LM.preserves B (S₊∙ 3) e) (λ x y z → sym (LM.associator B (S₊∙ 3) e x y z))
  using (octonion-product; octonion-left-unit; octonion-right-unit; Family; total; projection;
    base-fiber; all-fibers; inclusion; module Plane)
