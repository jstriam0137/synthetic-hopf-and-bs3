{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoOrder where

-- The resulting binary class has nonzero sixteenth multiple.
import RelativeAdams
import RhoChoice
import RhoDetection

module Saturation where
  -- The fourfold double detects filtration four. Reading the same
  -- string of Sq¹ operations back to filtration one shows that all
  -- elements with binary period dividing sixteen lift to filtration five.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.List using ([]; _∷_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import BinaryTowerLES using (V; module Op)
  open import SteenrodChains using (_#_; Chain)
  open import FreeSteenrodLayer using (module Layer)
  open import AdamsDoubleReadout using (module At)
  import TowerDoubleLift as Track
  import TwoCellOperations as Cell
  import FirstSquare as One
  open import StableProfiles
  open import StableTower
  open import Cubical.Algebra.Group.Morphisms using (isInIm; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import HopfWitnesses using
    (η₆₀; η₆₁; eta60; eta61; σ₄₆; σ₅₃; sigma46; sigma53; suspended)
  open import FifteenPrimary using (K; L; exponent; module Sphere)
  open import DivisibleKernel using (Divides; module Split)
  open import SeparatedQuotients using (dyadic; bounded)
  import FifteenBinary as Base
  import KappaNuStable as Prior
  import StableTimeline
  import EtaStarAxis
  import EtaKappaAxis
  import FourteenDepth
  import FifteenDoubles
  import FifteenLongClass

  private
    module A = At 59 using (S; Hit; Reads; twice)
    module H = Track.At 59 using (Step)
    tail : Chain → Chain
    tail [] = []
    tail (_ ∷ z) = z
    module E₁ = Layer P1 44 using (fundamental; Idx)
    i₁ : E₁.Idx
    i₁ = 4 , tt
    module E₂ = Layer P2 43 using (fundamental; Idx)
    i₂ : E₂.Idx
    i₂ = 7 , tt
    module E₃ = Layer P3 42 using (fundamental; Idx)
    i₃ : E₃.Idx
    i₃ = 6 , tt
    module E₄ = Layer P4 41 using (fundamental; Idx)
    i₄ : E₄.Idx
    i₄ = 4 , tt

  module Over (t : T₁₂) where
    open StableTimeline.Over t
    a₁ = ST.∣ o₁ i₁ ∣₂
    module L₁ = C₁.Axis i₁
    a₂ = ST.∣ o₂ i₂ ∣₂
    module L₂ = C₂.Axis i₂
    a₃ = ST.∣ o₃ i₃ ∣₂
    module L₃ = C₃.Axis i₃
    a₄ = ST.∣ o₄ i₄ ∣₂
    module L₄ = C₄.Axis i₄

    private
      module M₁ = Track.Coordinate P1 43 X₁ o₁ i₁ using (step)
      module M₂ = Track.Coordinate P2 42 X₂ o₂ i₂ using (step)
      module M₃ = Track.Coordinate P3 41 X₃ o₃ i₃ using (step)

    abstract
      step₁ : H.Step {X₁} {X₂} (B₁.proj 60) a₁ a₂
      step₁ = M₁.step a₂ (R₂′.boundary i₂) (R₂′.incidence (snd t₂) i₂) λ z →
        Cell.AtLayer.Along.leading P1 43 17 A.twice z (4 # (1 ∷ [])) (tail (R2 7)) tt
          ∙ One.natural z 61 (E₁.fundamental 4)

      step₂ : H.Step {X₂} {X₃} (B₂.proj 60) a₂ a₃
      step₂ = M₂.step a₃ (R₃′.boundary i₃) (R₃′.incidence (snd t₃) i₃) λ z →
        Cell.AtLayer.Along.leading P2 42 18 A.twice z (7 # (1 ∷ [])) (tail (R3 6)) tt
          ∙ One.natural z 61 (E₂.fundamental 7)

      step₃ : H.Step {X₃} {X₄} (B₃.proj 60) a₃ a₄
      step₃ = M₃.step a₄ (R₄′.boundary i₄) (R₄′.incidence (snd t₄) i₄) λ z →
        Cell.AtLayer.Along.leading P3 41 19 A.twice z (6 # (1 ∷ [])) (tail (R4 4)) tt
          ∙ One.natural z 61 (E₃.fundamental 6)

    private
      module C = RelativeAdams.Reflection.At 59 K
      module D = FifteenDoubles.Over t
      module E = EtaStarAxis.Over t σ₄₆ σ₅₃ η₆₀ sigma46 sigma53 suspended Prior.two
      module N = EtaKappaAxis.Over t η₆₀ η₆₁ eta60 eta61
      module P = Split K L (V 60 X₀) Sphere.chart

      abstract
        divides : Divides Sphere.binary
        divides = P.divides Base.halves

      module B = FifteenLongClass.Over.ReadIn t Sphere.binary divides
        (bounded 6 Sphere.binary (λ x → exponent (fst Sphere.binary x))) E.mono
        (N.mono (FourteenDepth.Over.hit t Prior.odd))

      abstract
        cut₇ : C.Vanishes {X₇} 1 B.f₇ (o₇ (2 , tt))
        cut₇ = C.back {X₇} {X₈} (B₇.proj 60) B.f₇ (o₇ (2 , tt)) (o₈ (1 , tt)) D.step₇ 0 B.sees₈

        cut₆ : C.Vanishes {X₆} 2 B.f₆ (o₆ (4 , tt))
        cut₆ = C.back {X₆} {X₇} (B₆.proj 60) B.f₆ (o₆ (4 , tt)) (o₇ (2 , tt)) D.step₆ 1 cut₇

        cut₅ : C.Vanishes {X₅} 3 B.f₅ (o₅ (4 , tt))
        cut₅ = C.back {X₅} {X₆} (B₅.proj 60) B.f₅ (o₅ (4 , tt)) (o₆ (4 , tt)) D.step₅ 2 cut₆

        cut₄ : C.Vanishes {X₄} 4 B.f₄ (o₄ (4 , tt))
        cut₄ = C.back {X₄} {X₅} (B₄.proj 60) B.f₄ (o₄ (4 , tt)) (o₅ (4 , tt)) D.step₄ 3 cut₅

        cut₃ : C.Vanishes {X₃} 4 B.f₃ (o₃ (6 , tt))
        cut₃ = C.shorten {X₃} 4 B.f₃ (o₃ (6 , tt))
          (C.back {X₃} {X₄} (B₃.proj 60) B.f₃ (o₃ (6 , tt)) (o₄ (4 , tt)) step₃ 4 cut₄)

        cut₂ : C.Vanishes {X₂} 4 B.f₂ (o₂ (7 , tt))
        cut₂ = C.shorten {X₂} 4 B.f₂ (o₂ (7 , tt))
          (C.back {X₂} {X₃} (B₂.proj 60) B.f₂ (o₂ (7 , tt)) (o₃ (6 , tt)) step₂ 4 cut₃)

        cut₁ : C.Vanishes {X₁} 4 B.f₁ (o₁ (4 , tt))
        cut₁ = C.shorten {X₁} 4 B.f₁ (o₁ (4 , tt))
          (C.back {X₁} {X₂} (B₁.proj 60) B.f₁ (o₁ (4 , tt)) (o₂ (7 , tt)) step₁ 4 cut₂)

      p₁ = B₀.proj 60
      p₂ = compGroupHom (B₁.proj 60) p₁
      p₃ = compGroupHom (B₂.proj 60) p₂
      p₄ = compGroupHom (B₃.proj 60) p₃

    down = compGroupHom (B₄.proj 60) p₄

    abstract
      lift : (x : fst (V 60 X₀)) → dyadic K 4 (fst Sphere.binary x) ≡ Op.1g K → isInIm down x
      lift = C.pass {X₀} {X₁} {X₅} Sphere.binary p₁
        (compGroupHom (compGroupHom (compGroupHom (B₄.proj 60) (B₃.proj 60)) (B₂.proj 60)) (B₁.proj 60))
        4 (λ x _ → C₀.all 60 tt x)
        (C.pass {X₁} {X₂} {X₅} B.f₁ (B₁.proj 60)
          (compGroupHom (compGroupHom (B₄.proj 60) (B₃.proj 60)) (B₂.proj 60))
          4 (λ x p → L₁.kernel tt x (cut₁ x p))
          (C.pass {X₂} {X₃} {X₅} B.f₂ (B₂.proj 60) (compGroupHom (B₄.proj 60) (B₃.proj 60))
            4 (λ x p → L₂.kernel tt x (cut₂ x p))
            (C.pass {X₃} {X₄} {X₅} B.f₃ (B₃.proj 60) (B₄.proj 60)
              4 (λ x p → L₃.kernel tt x (cut₃ x p)) (λ x p → L₄.kernel tt x (cut₄ x p)))))

-- An explicitly marked generator of the cyclic factor of order 32.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import FifteenPrimary using (K; module Sphere)
open import DyadicPowers using (module Op; dyadic)
open import HopfWitnesses using
  (σ₄₆; σ₅₃; η₆₀; sigma46; sigma53; suspended)
open import StableTower using (T₁₂; exists₁₂)
open RhoChoice public using (ρ; binary; member; specified)
module C = RhoChoice
module S = RhoChoice.SphereTests

private
  module Over (t : T₁₂) where
    abstract
      nonzero : ¬ (dyadic K 4 binary ≡ Op.1g K)
      nonzero zero = T.rec Empty.isProp⊥ (λ b → T.rec Empty.isProp⊥
        (λ { (v , e) → RhoDetection.Sphere.Over.At.Given.excludes t σ₄₆ σ₅₃ η₆₀
          sigma46 sigma53 S.sigma54 suspended S.clear S.right C.left b v (e ∙ sym (specified b)) })
        (Saturation.Over.lift t ρ zero)) C.right

abstract
  long : ¬ (dyadic K 4 binary ≡ Op.1g K)
  long p = T.rec Empty.isProp⊥ (λ t → Over.nonzero t p) exists₁₂
