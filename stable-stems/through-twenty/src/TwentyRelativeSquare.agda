{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeSquare where

-- The coordinate comparison itself uses only the spaces and their
-- projections. The Steenrod basis proof is separate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPi)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; evaluation; Observations; EMProduct)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableProfiles using (P3)
open import TwentyRelativeDomain
open import Cubical.Data.Fin.Base using (Fin)
open import SteenrodChains using (Profile; shift; count)

Spots : Profile → Pointed₀ → Type₀
Spots R X = Observations X (coordinates R)

module Spaces (R : Profile) where
  Idx = Fin (count R)
  m : Idx → ℕ
  m i = 42 + shift R (fst i)
  factors : Idx → Pointed₀
  factors i = K (1 + m i)
  L = EMProduct (coordinates R)
  at : (i : Idx) → L →∙ factors i
  at i = (λ x → x i) , refl

module L = Spaces P
module J = Spaces P3

module With (l : Bool) where
  module Change = On l J.L J.at

  image : Spots P J.L
  image (0 , _) = J.at (0 , tt)
  image (1 , _) = J.at (1 , tt)
  image (2 , _) = J.at (2 , tt)
  image (3 , _) = J.at (3 , tt)
  image (4 , _) = J.at (4 , tt)
  image (5 , _) = Change.third
  image (6 , _) = Change.sixth
  image (7 , _) = J.at (7 , tt)
  image (8 , _) = J.at (8 , tt)
  image (9 , _) = Sq⁺∙ 60 4 ∘∙ Change.m

  ψ : J.L →∙ L.L
  ψ = evaluation {L = coordinates P} image

  module AtSpace (X : Pointed₀) (o : Spots P3 X) where
    module A = On l X o
    module B = Stage {X = X} {L = coordinates P3} o

    private
      point : (x : typ X) (i : L.Idx) →
        fst A.F.q (fst A.j x) i ≡ fst ψ (fst B.q x) i
      point x (0 , _) = refl
      point x (1 , _) = refl
      point x (2 , _) = refl
      point x (3 , _) = refl
      point x (4 , _) = refl
      point x (5 , _) = rUnitₖ {G = ℤ/2} 63 (fst A.third x)
      point x (6 , _) = six l
        where
        six : (b : Bool) → fst (On.sixth b X o) x ≡ fst (On.sixth b J.L J.at) (fst B.q x)
        six false = refl
        six true = refl
      point x (7 , _) = refl
      point x (8 , _) = refl
      point x (9 , _) = refl

    abstract
      square : A.F.q ∘∙ A.j ≡ ψ ∘∙ B.q
      square = →∙Homogeneous≡ (isHomogeneousPi {B∙ = L.factors}
        (λ i → isHomogeneousEM {G = ℤ/2} (1 + L.m i))) (funExt λ x → funExt (point x))
