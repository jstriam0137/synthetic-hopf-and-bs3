{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdTargets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base

Z = S₊∙ 9
A = Ω Z
Maps : ℕ → Pointed₀
Maps k = S₊∙ k →∙ A ∙
K = Maps 3
V = Maps 6
G = π'Gr 4 K
H = π'Gr 4 V

realize : (k : ℕ) → ((Ω^ k) A) ≃∙ Maps k
realize k = isoToEquiv (IsoΩSphereMap k) , Ω→SphereMapId2 k

homogeneous : (k : ℕ) → isHomogeneous (Maps k)
homogeneous k = isHomogeneous→∙ (isHomogeneousPath _ _)

restrict : (S₊∙ 6 →∙ S₊∙ 3) → K →∙ V
fst (restrict a) f = f ∘∙ a
snd (restrict a) = →∙Homogeneous≡ (isHomogeneousPath _ _) refl
