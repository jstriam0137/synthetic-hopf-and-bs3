{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteLayerTrack where

-- Paths comparing maps from a sphere to a finite binary layer are
-- unique up to a further mere path if there is no coordinate one
-- degree above the sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneous→∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; injSuc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp.Properties using (IsoΩFunSuspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)

module At {n : ℕ} (d : Fin n → ℕ) (k : ℕ) (skip : (i : Fin n) → ¬ (d i ≡ suc k)) where
  K = EM∙ ℤ/2
  L : Pointed₀
  L = ((i : Fin n) → typ (K (suc (d i)))) , (λ i → pt (K (suc (d i))))
  S = S₊∙ (suc k)

  private
    homogeneous : isHomogeneous L
    fst (homogeneous x t) = (i : Fin n) → typ (isHomogeneousEM {G = ℤ/2} (suc (d i)) (x i) t)
    snd (homogeneous x t) i = pt (isHomogeneousEM {G = ℤ/2} (suc (d i)) (x i) t)

    module E = Iso (IsoΩFunSuspFun {A = S} {B = L}) using (fun; inv; ret)

    abstract
      contract : (f g : S₊∙ (suc (suc k)) →∙ L) → T.∥ f ≡ g ∥₁
      contract f g = T.map assemble (finite-choice (λ i → column f i ≡ column g i) choose)
        where
        column : (S₊∙ (suc (suc k)) →∙ L) → (i : Fin n) →
          S₊∙ (suc (suc k)) →∙ K (suc (d i))
        column t i = (λ x → fst t x i) , λ j → snd t j i
        choose : (i : Fin n) → T.∥ column f i ≡ column g i ∥₁
        choose i = Iso.fun ST.PathIdTrunc₀Iso
          (zero ST.∣ column f i ∣₂ ∙ sym (zero ST.∣ column g i ∣₂))
          where
          zero : (x : coHomRed (suc (d i)) ℤ/2 (S₊∙ (suc (suc k)))) → x ≡ 0ₕ∙ _
          zero = Initial.other-degree (suc k) (d i) (λ q → skip i (injSuc q))
        assemble : ((i : Fin n) → column f i ≡ column g i) → f ≡ g
        fst (assemble e j) x i = fst (e i j) x
        snd (assemble e j) l i = snd (e i j) l

      loops : (f : S →∙ L) (r s : f ≡ f) → T.∥ r ≡ s ∥₁
      loops f = subst (λ A → (r s : typ (Ω A)) → T.∥ r ≡ s ∥₁)
        (isHomogeneous→∙ {A∙ = S} homogeneous f)
        (λ r s → T.map (λ q → sym (E.ret r) ∙ cong E.inv q ∙ E.ret s) (contract (E.fun r) (E.fun s)))

  abstract
    unique : (f g : S →∙ L) (r s : f ≡ g) → T.∥ r ≡ s ∥₁
    unique f g r = J (λ g r → (s : f ≡ g) → T.∥ r ≡ s ∥₁) (loops f refl) r
