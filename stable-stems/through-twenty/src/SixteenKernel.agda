{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenKernel where

-- In stem 17 the second double above κν spans the entire kernel
-- at stage five. It is still visible at stage seven.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import BinaryTowerLES using (V; module Op)
open import StableTower
open import StableProfiles
import StableTimeline

private module SixteenDoubles where
  -- The two successive Sq¹ readings above κν. They live in
  -- intermediate stages even though 2κν dies on the sphere.
  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import SteenrodChains using (_#_; Chain)
  open import FreeSteenrodLayer using (module Layer)
  open import AdamsDoubleReadout using (module At)
  import TowerDoubleLift as Track
  import TwoCellOperations as Cell
  import FirstSquare as One
  import SphericalBoundary
  import RestrictRow

  private
    module A = At 61 using (S; Hit; Reads; twice)
    module H = Track.At 61 using (Step)
    tail : Chain → Chain
    tail [] = []
    tail (_ ∷ z) = z
    module E₅ = Layer P5 40 using (fundamental; Idx)
    i₅ : E₅.Idx
    i₅ = 6 , tt
    module E₆ = Layer P6 39 using (fundamental; Idx)
    i₆ : E₆.Idx
    i₆ = 6 , tt
    module E₇ = Layer P7 38 using (fundamental; Idx)
    i₇ : E₇.Idx
    i₇ = 4 , tt

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (t₇; t₆; X₅; o₅; module B₅; X₆; o₆; module B₆; module C₆; module R₆′;
       X₇; o₇; module C₇; module R₇′)
    a₅ = ST.∣ o₅ i₅ ∣₂
    a₆ = ST.∣ o₆ i₆ ∣₂
    a₇ = ST.∣ o₇ i₇ ∣₂
    module L₆ = C₆.Axis i₆ using (r)
    module L₇ = C₇.Axis i₇ using (r)

    private
      module M₅ = Track.Coordinate P5 39 X₅ o₅ i₅ using (step)
      module M₆ = Track.Coordinate P6 38 X₆ o₆ i₆ using (step)

    abstract
      step₅ : H.Step {X₅} {X₆} (B₅.proj 62) a₅ a₆
      step₅ = M₅.step a₆ (R₆′.boundary i₆) (R₆′.incidence (snd t₆) i₆) λ z →
        Cell.AtLayer.Along.leading P5 39 23 A.twice z (6 # (1 ∷ [])) (tail (R6 6)) tt
          ∙ One.natural z 63 (E₅.fundamental 6)

      step₆ : H.Step {X₆} {X₇} (B₆.proj 62) a₆ a₇
      step₆ = M₆.step a₇ (R₇′.boundary i₇) (R₇′.incidence (snd t₇) i₇) λ z →
        Cell.AtLayer.Along.leading P6 38 24 A.twice z (6 # (1 ∷ [])) (tail (R7 4)) tt
          ∙ One.natural z 63 (E₆.fundamental 6)

      invisible₆ : (x : π' 63 X₆) → isInKer (B₅.proj 62) x → isInKer L₆.r x
      invisible₆ = SphericalBoundary.At.on-kernel 62 B₅.S.q a₆ (R₆′.boundary i₆)
        (R₆′.incidence (snd t₆) i₆) (RestrictRow.AtLayer.on-sphere P5 39 23 (R6 6) tt)

      invisible₇ : (x : π' 63 X₇) → isInKer (B₆.proj 62) x → isInKer L₇.r x
      invisible₇ = SphericalBoundary.At.on-kernel 62 B₆.S.q a₇ (R₇′.boundary i₇)
        (R₇′.incidence (snd t₇) i₇)
        (RestrictRow.AtLayer.on-sphere P6 38 24 (R7 4) tt)

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
import SmallKernel
import DetectedKernel

import AdamsDoubleReadout as Read
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using (module B₄; X₅; o₅; module B₅; module D₅; X₆; module B₆; X₇; h₁)
  module A = Read.At 61 using (Reads)
  module D = SixteenDoubles.Over t
  module K = DetectedKernel.At (B₅.proj 62) (B₆.proj 62) D.L₇.r using (Witness; cancel; fails)
  module X = Op (V 62 X₅) using (twice)
  module Y = Op (V 62 X₆)
  module Z = Op (V 62 X₇)
  module I₅ = D₅.Single (7 , tt) tt

  Source = T.∥ Σ[ u ∈ (S₊∙ 63 →∙ X₅) ] A.Reads u D.a₅ ×
    isInKer (B₄.proj 62) (X.twice ∣ u ∣₂) ∥₁

  private
    abstract
      small : SmallKernel.For.Small (B₅.proj 62)
      small = SmallKernel.AtLayer.small 62 P5 40 X₅ o₅ I₅.cases

      detect : (u : S₊∙ 63 →∙ X₅) → A.Reads u D.a₅ →
        isInKer (B₄.proj 62) (X.twice ∣ u ∣₂) → K.Witness
      detect u h z = T.rec T.squash₁ (λ { (v , nz , e) → T.map
        (λ { (w , hit , p) → ∣ w ∣₂ , cong (fst (B₅.proj 62)) p
          ∙ pres· (snd (B₅.proj 62)) ∣ v ∣₂ ∣ v ∣₂ ∙ cong X.twice e
          ∙ B₄.kernel 62 _ z , hit }) (D.step₆ v nz) }) (D.step₅ u h)

      witness : Source → K.Witness
      witness = T.rec T.squash₁ λ { (u , nz , p) → detect u nz p }

  abstract
    fails : Source → ¬ isInjective (B₅.proj 62)
    fails s = K.fails D.invisible₇ (witness s)

    cancel : Source → (x : π' 63 X₇) → isInKer (B₅.proj 62) (fst (B₆.proj 62) x)
      → isInKer D.L₇.r x → isInKer (B₆.proj 62) x
    cancel s = K.cancel small D.invisible₇ (witness s)
