{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberLoopAction where

-- The literal right action of loops on fiber paths. Its induced map is
-- the sum of the identity and the canonical LES boundary, on positive
-- abelian homotopy groups. No homogeneity of the fiber is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy
  using (map-compose-path; map-identity-point)
open import HopfInvariantOne.Geometry.BinaryProductHomotopy using (module BinaryProduct)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)

private variable ℓ : Level

module Construction {K P : Pointed ℓ} (k : K →∙ P) where
  F = fiber∙ k
  O = Ω P
  module B = BinaryProduct F O

  action : B.Space →∙ F
  action .fst s = B.first .fst s .fst , B.first .fst s .snd ∙ B.second .fst s
  action .snd = ΣPathP (refl , sym (rUnit (k .snd)))

  left-value : (z : typ F) → (action ∘∙ B.left) .fst z ≡ z
  left-value z = ΣPathP (refl , sym (rUnit (z .snd)))

  action-left : action ∘∙ B.left ≡ idfun∙ F
  action-left = ΣPathP (funExt left-value ,
    (sym (lUnit (action .snd)) ◁ (λ i j → action .snd (i ∨ j))))

  action-right : action ∘∙ B.right ≡ boundary k
  action-right = ΣPathP (refl , sym (lUnit (action .snd)))

  action-formula : (n : ℕ) (z : πAb n B.Space .fst)
    → πAbMap n action .fst z ≡ AbGroupStr._+_ (πAb n F .snd)
        (πAbMap n B.first .fst z) (πAbMap n (boundary k) .fst (πAbMap n B.second .fst z))
  action-formula n z = cong (πAbMap n action .fst) (B.Homotopy.decomposition n z)
    ∙ IsGroupHom.pres· (πAbMap n action .snd) _ _
    ∙ cong₂ (AbGroupStr._+_ (πAb n F .snd))
      (map-compose-path n action B.left (idfun∙ F) action-left _ ∙ map-identity-point n F _)
      (map-compose-path n action B.right (boundary k) action-right _)

  Double : Pointed ℓ
  Double = (Σ[ a ∈ typ K ] ((k .fst a ≡ pt P) × (k .fst a ≡ pt P))) ,
    (pt K , k .snd , k .snd)

  L R : Double →∙ F
  L = (λ z → z .fst , z .snd .fst) , refl
  R = (λ z → z .fst , z .snd .snd) , refl

  delta : Double →∙ O
  delta .fst z = sym (z .snd .fst) ∙ z .snd .snd
  delta .snd = lCancel (k .snd)

  graph : B.Space →∙ Double
  graph .fst s = B.first .fst s .fst , B.first .fst s .snd , action .fst s .snd
  graph .snd i = pt K , k .snd , sym (rUnit (k .snd)) i

  graph-iso : Iso (typ B.Space) (typ Double)
  Iso.fun graph-iso = graph .fst
  Iso.inv graph-iso z = B.choose (L .fst z) (delta .fst z)
  Iso.sec graph-iso (a , p , q) i = a , p , compPathl-cancel p q i
  Iso.ret graph-iso s = funExt λ
    { (zero , _) → refl
    ; (suc zero , _) → compPathl-cancel (sym (B.first .fst s .snd)) (B.second .fst s)
    ; (suc (suc _) , ()) }

  graph-equiv : B.Space ≃∙ Double
  graph-equiv = isoToEquiv graph-iso , graph .snd

  L-graph : L ∘∙ graph ≡ B.first
  L-graph = ΣPathP (refl , sym (rUnit refl))

  R-graph : R ∘∙ graph ≡ action
  R-graph = ΣPathP (refl , sym (rUnit (action .snd)))

  delta-graph : delta ∘∙ graph ≡ B.second
  delta-graph = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ s →
    compPathl-cancel (sym (B.first .fst s .snd)) (B.second .fst s))

  module Difference (n : ℕ) where
    module G = AbGroupStr (πAb n F .snd)
    Formula : πAb n Double .fst → Type ℓ
    Formula z = πAbMap n R .fst z ≡ G._+_ (πAbMap n L .fst z)
      (πAbMap n (boundary k) .fst (πAbMap n delta .fst z))

    on-graph : (y : πAb n B.Space .fst) → Formula (πAbMap n graph .fst y)
    on-graph y = map-compose-path n R graph action R-graph y
      ∙ action-formula n y
      ∙ cong₂ G._+_ (sym (map-compose-path n L graph B.first L-graph y))
        (cong (πAbMap n (boundary k) .fst)
          (sym (map-compose-path n delta graph B.second delta-graph y)))

    formula : (z : πAb n Double .fst) → Formula z
    formula z = subst Formula (secEq e z) (on-graph (invEq e z))
      where e = πIso graph-equiv (suc n) .fst
