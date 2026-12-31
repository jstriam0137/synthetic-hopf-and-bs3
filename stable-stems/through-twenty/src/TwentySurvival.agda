{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySurvival where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableTower
open import StableProfiles
open import DivisibleKernel using (Divides; module Split; module Along)
open import DyadicPowers using (module Op)
open import KappaNuSquare using (X)
open import DyadicPowers using (dyadic)
import KappaNuSquare
import NuStarNu
import TwentyDoubles
import TwentyFourfold
import BinaryCoordinate
import StableTimeline
open ST using (∣_∣₂)
open IsGroupHom

-- Dividing along the tower shows the readout of 4g survives
-- projection to the two-primary factor. The kernel in filtration
-- five is controlled by the same row as κν².
module For {G : Group₀} (f : GroupHom X G) (d : Divides f) (t : T₁₂) where
  open StableTimeline.Over t using
    (module B₀; module D₀; module B₁; module D₁; module B₂; module D₂; module B₃; module D₃;
     module B₄; module D₄; module B₅; module D₅; X₆; o₆; module D₆; h₁)
  f₁ = compGroupHom (B₀.proj 65) f
  f₂ = compGroupHom (B₁.proj 65) f₁
  f₃ = compGroupHom (B₂.proj 65) f₂
  f₄ = compGroupHom (B₃.proj 65) f₃
  f₅ = compGroupHom (B₄.proj 65) f₄
  f₆ = compGroupHom (B₅.proj 65) f₅
  module R = BinaryCoordinate.Positive 64 P6 39 X₆ o₆ (o₆ (7 , tt)) (D₆.null (7 , tt))
  module D = TwentyDoubles.Over t
  module M = KappaNuSquare.Over t
  abstract
    d₁ : Divides f₁
    d₁ = Along.ascend (B₀.proj 65) f d (D₀.doubled 64) (D₀.vacant 65 tt)
    d₂ : Divides f₂
    d₂ = Along.ascend (B₁.proj 65) f₁ d₁ (D₁.doubled 64) (D₁.vacant 65 tt)
    d₃ : Divides f₃
    d₃ = Along.ascend (B₂.proj 65) f₂ d₂ (D₂.doubled 64) (D₂.vacant 65 tt)

    d₄ : Divides f₄
    d₄ = Along.ascend (B₃.proj 65) f₃ d₃ (D₃.doubled 64) (NuStarNu.Over.mono t)
    d₅ : Divides f₅
    d₅ = Along.ascend (B₄.proj 65) f₄ d₄ (D₄.doubled 64) (D₄.vacant 65 tt)

    sees : (x : π' 66 X₆) → isInKer f₆ x → isInKer R.r x
    sees = Along.invisible (B₅.proj 65) f₅ d₅ (D₅.doubled 64) R.r
      (λ v p → M.sees v (cong (fst M.f₅) p ∙ pres1 (snd M.f₅))) R.double

    survives : T.∥ Σ[ x ∈ fst G ] ¬ (dyadic G 2 x ≡ Op.1g G) ∥₁
    survives = T.rec T.squash₁ (λ { (v , nz) → T.rec T.squash₁ (λ { (w , hit , e) →
      T.map (λ { (u , live , a) → fst f₄ ∣ v ∣₂ , λ z → live (sees ∣ u ∣₂
        (cong (fst f₅) a ∙ pres· (snd f₅) ∣ w ∣₂ ∣ w ∣₂
        ∙ cong (Op.twice G) (cong (fst f₄) e ∙ pres· (snd f₄) ∣ v ∣₂ ∣ v ∣₂) ∙ z)) })
        (D.step₅ w hit) }) (D.step₄ v nz) }) (TwentyFourfold.Over.hit t)
