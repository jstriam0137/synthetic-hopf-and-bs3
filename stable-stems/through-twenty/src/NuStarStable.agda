{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarStable where

-- The fourth multiple of a bracket value survives every quotient
-- with 2-divisible kernel. In particular it survives projection to
-- the actual 2-primary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import BinaryTowerLES using (V; module Op)
open import StableProfiles
open import StableTower
open import DivisibleKernel using (Divides; module Along)
open import DyadicPowers using (dyadic)
import DoubleMarks
import BinaryCoordinate
import StableTimeline
import NuStarAxis
import NuStarDoubles
open ST using (∣_∣₂)

G₁₈ = V 63 (S₊∙ 46)
open NuStarAxis.Bracket public using (InBracket)

module ReadIn {G : Group₀} (f₀ : GroupHom G₁₈ G) (d₀ : Divides f₀) where
  Witness = Σ[ x ∈ fst G₁₈ ] InBracket x × (¬ (dyadic G 2 (fst f₀ x) ≡ Op.1g G))
  private
    module H = DoubleMarks.At 62 {G} using (Mark; step)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (module B₀; module D₀; module B₁; module D₁; X₂; module B₂; module D₂; X₃; module B₃;
       module D₃; X₄; o₄; module D₄)
    open NuStarDoubles.Over t
    module A = NuStarAxis.Over t using (represent; down)
    module N = BinaryCoordinate.Positive 62 P4 41 X₄ o₄ (o₄ (6 , tt)) (D₄.null (6 , tt))
    f₁ = compGroupHom (B₀.proj 63) f₀
    f₂ = compGroupHom (B₁.proj 63) f₁
    f₃ = compGroupHom (B₂.proj 63) f₂
    f₄ = compGroupHom (B₃.proj 63) f₃
    private
      abstract
        d₁ : Divides f₁
        d₁ = Along.ascend (B₀.proj 63) f₀ d₀ (D₀.doubled 62) (D₀.vacant 63 tt)

        d₂ : Divides f₂
        d₂ = Along.ascend (B₁.proj 63) f₁ d₁ (D₁.doubled 62) (D₁.vacant 63 tt)

        d₃ : Divides f₃
        d₃ = Along.ascend (B₂.proj 63) f₂ d₂ (D₂.doubled 62) (D₂.vacant 63 tt)

    abstract
      sees : (x : π' 64 X₄) → isInKer f₄ x → isInKer L₄.r x
      sees = Along.invisible (B₃.proj 63) f₃ d₃ (D₃.doubled 62) L₄.r invisible₄ N.double

      four : (x : fst G) → H.Mark {X₂} f₂ a₂ 0 x → ¬ (dyadic G 2 x ≡ Op.1g G)
      four x mark h = T.rec Empty.isProp⊥ (λ { (v , nz , e) → nz (sees ∣ v ∣₂ (e ∙ h)) })
        (H.step {X₃} {X₄} (B₃.proj 63) f₃ a₃ a₄ step₃ 1 x
          (H.step {X₂} {X₃} (B₂.proj 63) f₂ a₂ a₃ step₂ 0 x mark))

      bracket : T.∥ Witness ∥₁
      bracket = T.map (λ { (u , nz , b) → ∣ A.down u ∣₂ , b ,
        four (fst f₂ ∣ u ∣₂) T.∣ u , nz , refl ∣₁ }) A.represent

  abstract
    survives : T.∥ Witness ∥₁
    survives = T.rec T.squash₁ Over.bracket exists₁₂
