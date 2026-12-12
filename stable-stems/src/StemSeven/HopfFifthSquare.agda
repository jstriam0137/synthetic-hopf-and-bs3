{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HopfFifthSquare where

-- The integral cup-square of the canonical generator is never
-- divisible by five when the projection has the prescribed fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; _+_)
open import Cubical.Data.Nat using (ℕ; suc; snotz; injSuc)
import Cubical.Data.Nat as N
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant; Hopfβ-Iso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.Projection using (Projection; SphereFibre)
open import StemSeven.HopfUnit using (invariant-unit)
open import StemSeven.FiveSuspension using (Div)
import StemSeven.HopfLoopPower as HP

private
  small : (n : ℕ) → n N.· 5 ≡ 1 → ⊥
  small 0 p = snotz (sym p)
  small (suc n) p = snotz (injSuc p)

  impossible : (z : ℤ) → abs (z + (z + (z + (z + z)))) ≡ 1 → ⊥
  impossible z p = small (abs z) (N.·-comm (abs z) 5 ∙ sym (abs· (pos 5) z) ∙ p)

  weak : (n : ℕ) {k : ℕ} {X : Type₀} →
    Dim.Dimension ℓ-zero k X → Dim.Dimension ℓ-zero (n N.+ k) X
  weak 0 d = d
  weak (suc n) d = Dim.weaken (weak n d)

module On (h : Projection) where
  open HP.On h using (C; α)
  square = α ⌣ α
  private
    top : GroupHom (coHomGr 16 C) ℤGroup
    top = GroupIso→GroupHom (Hopfβ-Iso 6 h)
    ev = fst top
    split = IsGroupHom.pres· (snd top)
    abstract
      coordinate : HopfInvariant 6 h ≡ ev square
      coordinate = cong ev (cong (λ p → subst (λ n → coHom n C) p square)
        (N.isSetℕ 16 16 (λ i → suc (suc (suc (N.+-suc 6 6 i)))) refl)
        ∙ transportRefl square)

  abstract
    dimension : Dim.Dimension ℓ-zero 16 C
    dimension = Dim.pushout 15 (λ _ → tt) (fst h) (Dim.sphere 15)
      (weak 16 Dim.unit) (weak 8 (Dim.sphere 8))

    survives : SphereFibre h → Div 16 square → ⊥
    survives s = PT.rec isProp⊥ λ { (x , p) → impossible (ev x)
      (cong abs (sym (split x _ ∙ cong (ev x +_) (split x _ ∙ cong (ev x +_)
        (split x _ ∙ cong (ev x +_) (split x x)))) ∙ cong ev p ∙ sym coordinate)
        ∙ invariant-unit h s) }
