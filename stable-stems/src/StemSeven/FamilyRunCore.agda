{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FamilyRunCore where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Susp using (north; south; merid)

X = S₊ 7
e = ptSn 7
Raw = X → X → X

Unital : Raw → Type₀
Unital m = ((x : X) → m e x ≡ x) × ((x : X) → m x e ≡ x)

J : Pointed₀
J = join X X , inl e

Orientation = S₊∙ 15 ≃∙ J

direct : Raw → join X X → S₊ 8
direct m (inl _) = north
direct m (inr _) = south
direct m (push a b i) = merid (m a b) i

hopf : Orientation → Raw → S₊∙ 15 →∙ S₊∙ 8
hopf o m = (direct m , refl) ∘∙ ≃∙map o

