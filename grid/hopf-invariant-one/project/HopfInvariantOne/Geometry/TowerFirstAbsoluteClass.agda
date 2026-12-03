{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TowerFirstAbsoluteClass where

-- An absolute first lift defines an actual geometric E2 class and its
-- d2 is zero. If the previous incoming group vanishes and this class
-- cannot be lifted a second time on homotopy groups, it is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
import Cubical.Data.Empty
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Geometry.TowerSecondaryWindow as Tower

module Stage {ℓ : Level} (tower : Tower.TowerSix ℓ) (n : ℕ) where
  open Tower.TowerSix tower
  module L₀ = FiberLES i₀
  module L₁ = FiberLES i₁
  module L₂ = FiberLES i₂
  module W = Tower.Window tower n
  module D = W.Differential
  module S = D.SH
  module T = D.TH

  module Class (w : πAb (3 + n) X₁ .fst) where
    relative = L₁.boundary (2 + n) .fst w
    closes = L₁.projection-boundary-zero (2 + n) w
    cycle : S.Cycles .fst
    cycle = relative , (cong (L₂.boundary (1 + n) .fst) closes ∙ IsGroupHom.pres1 (L₂.boundary (1 + n) .snd))
    element = S.class cycle
    survives-d₂ : W.geometric-d₂ .fst element ≡ T.Hg.0g
    survives-d₂ = D.d2-boundary-zero cycle closes

    nonzero : isContr (πAb (3 + n) L₀.F .fst) → ¬ (isInIm (L₁.forward (3 + n)) w)
      → ¬ (element ≡ S.Hg.0g)
    nonzero small no-lift p = PT.rec (λ ()) at-boundary (S.class-zero→image cycle p)
      where
      at-boundary : Σ[ x ∈ πAb (3 + n) L₀.F .fst ] (S.boundaryHom .fst x ≡ cycle) → Cubical.Data.Empty.⊥
      at-boundary (x , dx) = no-lift (L₁.kernel-boundary (2 + n) w
        (cong fst (sym dx ∙ cong (S.boundaryHom .fst)
          (isContr→isProp small x (AbGroupStr.0g (πAb (3 + n) L₀.F .snd))) ∙ IsGroupHom.pres1 (S.boundaryHom .snd))))
