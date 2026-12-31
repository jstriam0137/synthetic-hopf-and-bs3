{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenPrimary where

-- The 2-primary subgroup of the fifteenth stable stem. The second
-- factor lies in the image of precomposition by η. Only the choice
-- of a chart and representatives is propositionally truncated.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import FiniteBinaryExtensions using (Two)
open import IndexTwoImage using (Wide)
open import FifteenSurvival using (Conclusion)

private module FifteenLower where
  -- The degree-fifteen detection theorem, stated for any quotient
  -- killing divisible groups and having a divisible kernel.
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import BinaryTowerLES using (V; module Op)
  open import TowerEstimate using (Separated)
  open import DivisibleKernel using (Divides)
  open import StableTower
  open import HopfWitnesses
  import FourteenDepth
  import FifteenStart
  import EtaStarAxis
  import EtaKappaAxis
  import FifteenSurvival

  module From (odd : Op.Odd (V 58 (S₊∙ 46))) (two : Two (V 59 (S₊∙ 46)))
    (rank : Wide (V 59 (S₊∙ 46))) where
    module Over (t : T₁₂) where
      private
        module D = FourteenDepth.Over t odd using (hit)
        module S = FifteenStart.Over.Given t odd two rank
        module M = EtaStarAxis.Over t σ₄₆ σ₅₃ η₆₀ sigma46 sigma53 suspended two using (mono)
        module N = EtaKappaAxis.Over t η₆₀ η₆₁ eta60 eta61 using (lift-product; mono)
        module A = FifteenSurvival.Over t using (module At; Product)
        abstract
          product : A.Product η₆₀
          product = T.map (λ { (u , v , _ , h , e) → u , v , h , e }) (N.lift-product D.hit)

      abstract
        survives : {G : Group₀} (f : GroupHom (V 60 (S₊∙ 46)) G) →
          Divides f → Separated f → Conclusion f η₆₀
        survives f d e = A.At.survives f d e M.mono (N.mono D.hit) η₆₀ product S.hit

    abstract
      lower-bound : {G : Group₀} (f : GroupHom (V 60 (S₊∙ 46)) G) →
        Divides f → Separated f → Conclusion f η₆₀
      lower-bound f d e = T.rec T.squash₁ (λ t → Over.survives t f d e) exists₁₂

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer; makeIsGroupHom)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Comm)
open import DyadicPowers using (module Op; dyadic; natural)
open import SeparatedQuotients using (bounded)
open import DivisibleKernel using (Divides; module Split)
open import HopfWitnesses using (η₆₀)
open import FifteenBinary public using (K; L)
import ThirteenComplete
import FourteenStable
import FifteenBinary as Base
import FifteenSections as Axes

import CyclicDyadicPair as Pair

module Model = Pair.Pair 4 0 30 0 refl refl
open Model public using (C)
module Sphere = Axes.Sphere 29

private
  A = Stem.G 13 31
  B = Stem.G 14 30
  X = Stem.G 15 29
  module H = GroupStr (snd A)
  module J = GroupStr (snd B)
  module F = Chart 2 A (ThirteenComplete.stable 31) using (period)
  module S = FourteenStable.Sphere 30
  module D = Split K L X Sphere.chart using (divides)

  abstract
    odd : Op.Odd A
    odd x q = sym (H.·IdR x) ∙ cong (x H.·_) (sym (cong (x H.·_) (H.·IdR x) ∙ q))
      ∙ F.period x

    two : Two B
    two x = cong (x J.·_) (sym (J.·IdR x)) ∙ S.twice x

    rank : Wide B
    rank = fst e ((1 , tt) , (0 , tt)) , fst e ((0 , tt) , (1 , tt)) ,
      (λ p → snotz (cong (λ i → fst (fst i)) (inj (p ∙ sym z)))) ,
      (λ p → snotz (cong (λ i → fst (snd i)) (inj (p ∙ sym z)))) ,
      (λ p → snotz (cong (λ i → fst (fst i)) (inj p)))
      where
      open import EighthClassification using (Klein)
      e : fst Klein Cubical.Foundations.Equiv.≃ fst B
      e = fst S.equivalence
      z : fst e (Op.1g Klein) ≡ J.1g
      z = IsGroupHom.pres1 (snd S.equivalence)
      inj : {x y : fst Klein} → fst e x ≡ fst e y → x ≡ y
      inj {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

    divides : Divides Sphere.binary
    divides = D.divides Base.halves

  module Detect = FifteenLower.From odd two rank using (lower-bound)

abstract
  comm : Comm K
  comm x y = Σ≡Prop (isPropIsInKer (Base.Test.mul 6))
    (π'-comm 30 {A = S₊∙ 17} (fst x) (fst y))

  exponent : (x : fst K) → dyadic K 6 x ≡ Op.1g K
  exponent x = Σ≡Prop (isPropIsInKer (Base.Test.mul 6)) (natural incl 6 x ∙ snd x)
    where
    incl : GroupHom K (Stem.G 15 0)
    incl = fst , makeIsGroupHom (λ _ _ → refl)

  detected : Conclusion Sphere.binary η₆₀
  detected = Detect.lower-bound Sphere.binary divides (bounded 6 Sphere.binary (λ x → exponent (fst Sphere.binary x)))

  chart : T.∥ GroupEquiv C K ∥₁
  chart = T.map (λ { (x , u , p) → Model.With.chart K comm x _ p Base.bound }) detected
