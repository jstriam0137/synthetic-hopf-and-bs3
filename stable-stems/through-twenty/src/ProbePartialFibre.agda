{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePartialFibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Impose just the last six equations. This constructs a highly
-- connected base carrying the remaining low cohomology tests.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; Observations)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates; module PointedLift)
open import TwentyRelativeDomain using (P; coordinates)
open import ReflectedCoextension using (point)

private
  pair : {X Y : Pointed₀} → isConnected 61 (typ X) → isConnected 61 (typ Y) →
    isConnected 61 (typ (Product∙ X Y))
  pair {X} {Y} a b = connected-sigma {A = typ X} {B = λ _ → typ Y} 61 a (λ _ → b)

D = Product∙ (K 63) (Product∙ (K 61) (Product∙ (K 63) (Product∙ (K 64) (K 64))))
Y = Product∙ (K 55) D

abstract
  cD : isConnected 61 (typ D)
  cD = pair {K 63} {Product∙ (K 61) (Product∙ (K 63) (Product∙ (K 64) (K 64)))}
    (isConnectedSubtr 61 3 (isConnectedEM 63))
    (pair {K 61} {Product∙ (K 63) (Product∙ (K 64) (K 64))}
      (isConnectedSubtr 61 1 (isConnectedEM 61))
      (pair {K 63} {Product∙ (K 64) (K 64)} (isConnectedSubtr 61 3 (isConnectedEM 63))
        (pair {K 64} {K 64} (isConnectedSubtr 61 4 (isConnectedEM 64)) (isConnectedSubtr 61 4 (isConnectedEM 64)))))
  cY : isConnected 56 (typ Y)
  cY = connected-sigma {A = typ (K 55)} {B = λ _ → typ D} 56
    (isConnectedEM 55) (λ _ → isConnectedSubtr 56 5 cD)

module At {W : Pointed₀} (o : Observations W (coordinates P)) where
  module C = Stage {X = W} {L = coordinates P} o
  evaluate : W →∙ Y
  fst evaluate a = fst (o (4 , tt)) a , fst (o (5 , tt)) a , fst (o (6 , tt)) a ,
    fst (o (7 , tt)) a , fst (o (8 , tt)) a , fst (o (9 , tt)) a
  snd evaluate i = snd (o (4 , tt)) i , snd (o (5 , tt)) i , snd (o (6 , tt)) i ,
    snd (o (7 , tt)) i , snd (o (8 , tt)) i , snd (o (9 , tt)) i

  module Over (A : Pointed₀) (j : A →∙ W) where
    f = evaluate ∘∙ j
    F = fiber∙ f
    p : F →∙ A
    p = fst , refl

    abstract
      connected : isConnected 52 (typ A) → isConnected 52 (typ F)
      connected c = connected-sigma {A = typ A} {B = λ a → fst f a ≡ pt Y} 52 c
        (λ a → isConnectedPath 52 (isConnectedSubtr 53 3 cY) (fst f a) (pt Y))

      receive : (U : Pointed₀) (h : U →∙ A) (g : U →∙ C.next) →
        C.projection ∘∙ g ≡ j ∘∙ h → T.∥ Σ[ y ∈ (U →∙ F) ] p ∘∙ y ≡ h ∥₁
      receive U h g e = T.map (λ l → PointedLift.pointed-lift f h l , PointedLift.lift-square f h l)
        (Iso.fun ST.PathIdTrunc₀Iso (point (isConnectedSubtr 3 53 cY) (f ∘∙ h) (const∙ U Y)
          (cong (λ k → fst (evaluate ∘∙ k)) (sym e) ∙ funExt λ a i →
            let r = snd (fst g a) i
            in r (4 , tt) , r (5 , tt) , r (6 , tt) , r (7 , tt) , r (8 , tt) , r (9 , tt))))

    module Given (r₀ : ∣ o (0 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 46) (r₁ : ∣ o (1 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 49)
      (r₂ : ∣ o (2 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 53) (r₃ : ∣ o (3 , tt) ∘∙ j ∣₂ ≡ 0ₕ∙ 54) where
      private
        module R = Coordinates {L = coordinates P} o (j ∘∙ p) using (CoordinateZero; merely-lift)
        abstract
          low : (n : ℕ) (u : W →∙ K n) → ∣ u ∘∙ j ∣₂ ≡ 0ₕ∙ n → ∣ u ∘∙ (j ∘∙ p) ∣₂ ≡ 0ₕ∙ n
          low n u r = cong ∣_∣₂ (sym (∘∙-assoc u j p)) ∙ cong (coHomFun∙ n p) r
            ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} n p))
          rows : R.CoordinateZero
          rows (0 , tt) = low 46 (o (0 , tt)) r₀
          rows (1 , tt) = low 49 (o (1 , tt)) r₁
          rows (2 , tt) = low 53 (o (2 , tt)) r₂
          rows (3 , tt) = low 54 (o (3 , tt)) r₃
          rows (4 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
            (funExt λ a i → fst (snd a i)))
          rows (5 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
            (funExt λ a i → fst (snd (snd a i))))
          rows (6 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
            (funExt λ a i → fst (snd (snd (snd a i)))))
          rows (7 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
            (funExt λ a i → fst (snd (snd (snd (snd a i))))))
          rows (8 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
            (funExt λ a i → fst (snd (snd (snd (snd (snd a i)))))))
          rows (9 , tt) = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
            (funExt λ a i → snd (snd (snd (snd (snd (snd a i)))))))

      abstract
        assemble : T.∥ Σ[ g ∈ (F →∙ C.next) ] C.projection ∘∙ g ≡ j ∘∙ p ∥₁
        assemble = R.merely-lift rows
