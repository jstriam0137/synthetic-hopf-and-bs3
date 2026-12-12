{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos; negsuc)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import TorusEulerSquare as Euler
import BS3TorusCharacteristicClass as BS
import CayleyDicksonPlaneExtension as Plane
import MixedProjectiveMap as Map
import TorusSmallRestriction as Small
import SmallProjectiveDesuspension as Stage
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sigma using (_×_)
import MixedSphereFour as Sphere
import MixedSignedDegree as Sign
import MixedSlant as S
import MixedSlantSixteen as Sixteen
import MixedSlantCoefficient as C

private
  plane = Map.Q.HP 2
  P = coHomGr 4 plane
  G = Sixteen.G
  module PG = Sign.At P
  module T = Sixteen.Top
  u = coHomFun 4 (Map.Q.classifier 2) BS.characteristic-class
  read : Plane.Extension → coHom 4 plane
  read r = ST.∣ (λ z → Sphere.bottom (fst r z)) ∣₂

bottom-spheres : Sixteen.T → Map.M
bottom-spheres (a , b) = Map.CP.inclusion 2 (Map.CP.inclusion 1 (invEq Stage.line a)) , b

square : coHom 4 Sixteen.T
square = coHomFun 4 (Map.tensor ∘ bottom-spheres) (Euler.c ⌣ Euler.c)

module On (r : Plane.Extension) (k : Map.PlaneLift) where
  F = Map.Given.mixed r k
  f = F ∘ bottom-spheres
  g = S.mixedVariation F
  module Measure = Sixteen.On Sphere.bottom f
  private
    along = fst k ∘ bottom-spheres
    pull = coHomMorph 4 along
    square-pull : fst pull u ≡ square
    square-pull = step BS.characteristic-class
      ∙ cong (coHomFun 4 (Map.tensor ∘ bottom-spheres)) BS.torus-square
      where
      step : (a : coHom 4 BS.S.BS3) → coHomFun 4 along (coHomFun 4 (Map.Q.classifier 2) a)
        ≡ coHomFun 4 (Map.tensor ∘ bottom-spheres) (coHomFun 4 BS.torus a)
      step = ST.elim (λ _ → ST.isSetPathImplicit) λ h →
        cong ST.∣_∣₂ (funExt λ z → cong h (snd k (bottom-spheres z)))

  abstract
    degree-sixteen :
      T.Signed square (C.product-class +ₕ C.product-class) →
      (read r ≡ pos 8 ℤ[ P ]· u) ⊎ (read r ≡ negsuc 7 ℤ[ P ]· u) →
      Sixteen.Bot.Signed Measure.Slant.bottom (pos 16 ℤ[ coHomGr 2 (S₊ 2) ]· C.sphere-class)
    degree-sixteen cross-sign sign = Measure.direct-sixteen
      (Sixteen.eight-times-double Measure.direct square scaled cross-sign)
      where
      oriented : (read r ≡ pos 8 ℤ[ P ]· u) ⊎ (read r ≡ negsuc 7 ℤ[ P ]· u) → PG.Signed (read r) (pos 8 ℤ[ P ]· u)
      
      oriented (inl p) = inl p
      oriented (inr p) = inr (p ∙ ℤ·-negsuc P 7 u)
      scaled : T.Signed Measure.direct (pos 8 ℤ[ G ]· square)
      scaled = T.chain {a = Measure.direct} {b = fst pull (pos 8 ℤ[ P ]· u)} {c = pos 8 ℤ[ G ]· square}
        (T.image pull {a = read r} {b = pos 8 ℤ[ P ]· u} (oriented sign))
        (inl (homPresℤ· pull u (pos 8) ∙ cong (pos 8 ℤ[ G ]·_) square-pull))
