{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNuSphere where

-- Read the (14,3) product on S⁴⁶. The σ² coordinate contributes
-- zero, so every nonzero value is the product κν itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (raise; iterate; module Post)
open import ReadSuspensions using (on-map)
open import HopfWitnesses using (σ; ν; σ₄₆; σ₅₃; ν₆₀)
import MarkedSigmaSquare as Square
import FourteenStable
import IndexedSuspensions as I
import StemSeven.EtaPre as Pre
import NuStarNull
import CyclicAxes
open ST using (∣_∣₂)

X = Stem.G 14 30
Y = Stem.G 17 27
module F = FourteenStable.Sphere 30
module A = GroupStr (snd Y)

by-nu : GroupHom X Y
by-nu = Pre.With.At.by (raise 6 3 55 ν) (S₊∙ 46)

κν : fst Y
κν = fst by-nu F.kappa-at

private
  module Axis = CyclicAxes.With 0 0 F.equivalence
  module Action = Axis.Map by-nu
  a = raise 14 7 8 σ
  b = raise 14 7 15 σ
  abstract
    first : raise 22 15 30 a ≡ σ₄₆
    first = sym (I.Maps.unpack 52 45 σ₄₆ (raise 22 15 30 a) (I.combine 14 7 8 30 σ))

    second : fst (iterate 29 22 30) ∣ b ∣₂ ≡ ∣ σ₅₃ ∣₂
    second = on-map 29 22 30 b ∙ cong ∣_∣₂ (sym
      (I.Maps.unpack 59 52 σ₅₃ (raise 29 22 30 b) (I.combine 14 7 15 30 σ)))

    start : ∣ a ∘∙ b ∣₂ ≡ FourteenStable.σ²
    start = Square.marked-product

abstract
  square : F.square-at ≡ ∣ σ₄₆ ∘∙ σ₅₃ ∣₂
  square = I.Classes.unpack 59 45 F.square-at (fst (iterate 29 15 30) FourteenStable.σ²)
      (I.through 14 0 30 FourteenStable.σ²)
    ∙ cong (fst (iterate 29 15 30)) (sym start)
    ∙ Post.natural 29 22 15 a 30 ∣ b ∣₂
    ∙ cong₂ (λ f z → fst (π'∘∙Hom 59 f) z) first second

  vanishes : fst by-nu F.square-at ≡ A.1g
  vanishes = cong (fst by-nu) square ∙ cong ∣_∣₂ (∘∙-assoc σ₄₆ σ₅₃ ν₆₀)
    ∙ cong (fst (π'∘∙Hom 62 σ₄₆)) NuStarNull.null ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 62 σ₄₆))

  evaluate : (x : fst X) → fst by-nu x ≡ pos (Axis.j x) ℤ[ Y ]· κν
  evaluate = Action.second (cong (fst by-nu) F.first ∙ vanishes) (cong (fst by-nu) F.second)

  cases : (x : fst X) → (fst by-nu x ≡ A.1g) ⊎ (fst by-nu x ≡ κν)
  cases x = subst (λ y → (y ≡ A.1g) ⊎ (y ≡ κν)) (sym (evaluate x))
    (ℤ/2-elim {A = λ i → (pos (fst i) ℤ[ Y ]· κν ≡ A.1g) ⊎ (pos (fst i) ℤ[ Y ]· κν ≡ κν)}
      (inl refl) (inr (A.·IdR _)) (snd (invEq (fst F.equivalence) x)))
