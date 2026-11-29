{-# OPTIONS --safe --cubical --guardedness #-}
module MarkedFinalDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.OctonionicHopf as Oct
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import IteratedLowerDouble as Lower

record Marked : Type₁ where
  field
    multiply : S₊ 7 → S₊ 7 → S₊ 7
    unit-left : (x : S₊ 7) → multiply (ptSn 7) x ≡ x
    unit-right : (x : S₊ 7) → multiply x (ptSn 7) ≡ x
    family : S₊ 8 → Type
    at-north : family S.north
    total : (Σ (S₊ 8) family , (S.north , at-north)) ≃∙ S₊∙ 15
    projection : S₊∙ 15 →∙ S₊∙ 8
    base-fiber : (fiber (projection .fst) S.north , (ptSn 15 , projection .snd)) ≃∙ S₊∙ 7
    fibers : (z : S₊ 8) → PT.∥ fiber (projection .fst) z ≃ S₊ 7 ∥₁

-- These are precisely the two transported histories of IteratedLowerDouble.
left : (i : I) (x : S₊ 3) → Lower.sphere-product i (ptSn 3) x ≡ x
left i = transp (λ j → (x : S₊ 3) → Lower.sphere-product (i ∧ j) (ptSn 3) x ≡ x) (~ i) Stage.sphere3-unit-left
right : (i : I) (x : S₊ 3) → Lower.sphere-product i x (ptSn 3) ≡ x
right i = transp (λ j → (x : S₊ 3) → Lower.sphere-product (i ∧ j) x (ptSn 3) ≡ x) (~ i) Stage.sphere3-unit-right

private
  module Prior = Hopf.Construction (S₊∙ 3) (Lower.sphere-product i1) (left i1) (right i1)
    (isConnectedSubtr 2 2 (sphereConnected 3))

prior-family : Prior.Family ≡ Lower.IteratedHopf.Family
prior-family = refl

module Along {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  Preserves : (S₊ 3 → S₊ 3 → S₊ 3) → Type ℓ
  Preserves m = (x y : S₊ 3) → e .fst .fst (m x y) ≡ e .fst .fst x ∙ e .fst .fst y
  Associates : (S₊ 3 → S₊ 3 → S₊ 3) → Type
  Associates m = (x y z : S₊ 3) → m (m x y) z ≡ m x (m y z)

  module With (product : Preserves Stage.sphere3-multiply) (assoc : Associates Stage.sphere3-multiply) where
    preserves : (i : I) → Preserves (Lower.sphere-product i)
    preserves i = transp (λ j → Preserves (Lower.sphere-product (i ∧ j))) (~ i) product
    associates : (i : I) → Associates (Lower.sphere-product i)
    associates i = transp (λ j → Associates (Lower.sphere-product (i ∧ j))) (~ i) assoc

    module Step (i : I) = Oct.Construction B e (Lower.sphere-product i)
      (left i) (right i) (preserves i) (associates i)
      using (octonion-product; octonion-left-unit; octonion-right-unit;
             Family; total; projection; base-fiber; all-fibers)

    marked : I → Marked
    marked i .Marked.multiply = Step.octonion-product i
    marked i .Marked.unit-left = Step.octonion-left-unit i
    marked i .Marked.unit-right = Step.octonion-right-unit i
    marked i .Marked.family = Step.Family i
    marked i .Marked.at-north = ptSn 7
    marked i .Marked.total = Step.total i
    marked i .Marked.projection = Step.projection i
    marked i .Marked.base-fiber = Step.base-fiber i
    marked i .Marked.fibers = Step.all-fibers i
