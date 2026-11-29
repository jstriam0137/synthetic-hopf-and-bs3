{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseIdentityImage where

-- Remove the literal identity raw-square reading from the complete
-- normalizer image.  Its unit correction is the original lUnit and
-- the original composite-transport unit cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SubstCompositeUnits as Unit

private variable ℓX ℓY : Level

simplify : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : I.Frame n s} {y′ : I.Frame (f n) (f s)}
  (u : x ≡ x′) (v : I.map f x ≡ y′) (j : I.map f x′ ≡ y′)
  (h : cong (I.map f) u ∙ j ≡ v) (cell : I.Fill x)
  → Image.image f u v refl j (h ∙ lUnit v) cell (R.map-square f cell)
      (transportRefl (R.map-square f cell))
    ≡ cong (I.change j) (I.map-change f u cell)
      ∙ I.compose-change (cong (I.map f) u) j (R.map-square f cell)
      ∙ cong (λ p → I.change p (R.map-square f cell)) h
simplify f u v j h cell = cong (λ p → first ∙ second ∙ p)
  (cong (_∙ (unit-step ∙ unit-read)) (congFunct adjust h (lUnit v))
    ∙ cong ((direct ∙ left-unit) ∙_) (Unit.left I.Fill v mapped)
    ∙ compPathr-cancel (sym left-unit) direct)
  where
  mapped = R.map-square f cell
  adjust = λ p → I.change p mapped
  first = cong (I.change j) (I.map-change f u cell)
  second = I.compose-change (cong (I.map f) u) j mapped
  direct = cong adjust h
  left-unit = cong adjust (lUnit v)
  unit-step = sym (I.compose-change refl v mapped)
  unit-read = cong (I.change v) (transportRefl mapped)
