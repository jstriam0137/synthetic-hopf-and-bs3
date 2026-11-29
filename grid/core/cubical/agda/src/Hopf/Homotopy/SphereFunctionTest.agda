{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.SphereFunctionTest where

-- A self-map of S7 is an equivalence if precomposition is an equivalence
-- on maps to ΩS8.  The probe's uniform loop spaces use path translation,
-- independently of any multiplication on S7.
--
-- Connected uses Cubical's h-level indexing: isConnected 2 is ordinary
-- connectedness, and isConnectedFun 2 means connected homotopy fibers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; sphereToTrunc)
open import Cubical.HITs.Susp using (Susp; north; toSusp)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.Truncation as Trunc
open Trunc using (hLevelTrunc; isOfHLevelTrunc; propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

private
  variable
    ℓ ℓ' ℓ'' : Level

-- Conversion between the library's level-one truncation and its
-- dedicated propositional truncation.
connectedInhabited : {A : Type ℓ} → isConnected 1 A → ∥ A ∥₁
connectedInhabited c = Iso.inv propTruncTrunc1Iso (c .fst)

-- Connectedness from mere inhabitation and mere paths.  All eliminations
-- below target propositions; no choice of a point of A is extracted.
connectedFromMerePaths : {A : Type ℓ} → ∥ A ∥₁
  → ((x y : A) → ∥ x ≡ y ∥₁) → isConnected 2 A
connectedFromMerePaths {A = A} inhabited paths = center , prop center
  where
  prop : isProp (hLevelTrunc 2 A)
  prop = Trunc.elim2
    (λ x y → isOfHLevelPath 2 (isOfHLevelTrunc 2) x y)
    (λ x y → PT.rec (isOfHLevelTrunc 2 _ _)
      (cong Trunc.∣_∣) (paths x y))

  center : hLevelTrunc 2 A
  center = PT.rec prop Trunc.∣_∣ inhabited

-- sphereToTrunc is already proved by sphere induction in the pinned
-- library.  Its argument n+1 is the truncation level for the domain S_n.
merelySphereSection : (n : ℕ) (P : S₊ n → Type ℓ)
  → ((x : S₊ n) → isConnected (suc n) (P x))
  → ∥ ((x : S₊ n) → P x) ∥₁
merelySphereSection n P c =
  sphereToTrunc (suc n) (λ x → c x .fst)

connectedSphereSections : (n : ℕ) (P : S₊ n → Type ℓ)
  → ((x : S₊ n) → isConnected (suc (suc n)) (P x))
  → isConnected 2 ((x : S₊ n) → P x)
connectedSphereSections n P c =
  connectedFromMerePaths
    (merelySphereSection n P
      (λ x → isConnectedSubtr (suc n) 1 (c x)))
    (λ f g → PT.map funExt
      (merelySphereSection n (λ x → f x ≡ g x)
        (λ x → isConnectedPath (suc n) (c x) (f x) (g x))))

-- The fiber of pointwise postcomposition is literally a dependent
-- function of fibers, up to the interchange of function and pair syntax.
postFiberIso : {X : Type ℓ} {A : Type ℓ'} {B : Type ℓ''}
  (q : A → B) (g : X → B)
  → Iso (fiber (λ f → q ∘ f) g) ((x : X) → fiber q (g x))
Iso.fun (postFiberIso q g) (f , p) x = f x , (λ i → p i x)
Iso.inv (postFiberIso q g) h = (λ x → h x .fst) , (λ i x → h x .snd i)
Iso.sec (postFiberIso q g) h = refl
Iso.ret (postFiberIso q g) h = refl

connectedSpherePost : (n : ℕ) {A : Type ℓ} {B : Type ℓ'}
  (q : A → B) → isConnectedFun (suc (suc n)) q
  → isConnectedFun 2 (λ (f : S₊ n → A) → q ∘ f)
connectedSpherePost n q c g =
  isConnectedRetractFromIso 2 (postFiberIso q g)
    (connectedSphereSections n (λ x → fiber q (g x)) (λ x → c (g x)))

-- A connected fiber identifies any two lifts merely.  Retaining only
-- this propositional information is sufficient for equivalence detection.
equalLifts : {A : Type ℓ} {B : Type ℓ'} (q : A → B)
  → isConnectedFun 2 q → (x y : A) → q x ≡ q y → ∥ x ≡ y ∥₁
equalLifts q c x y p =
  PT.map (cong fst)
    (connectedInhabited
      (isConnectedPath 1 (c (q y)) (x , p) (y , refl)))

detectsByConnectedPost : {A : Type ℓ} {T : Type ℓ'}
  (q : A → T)
  → isConnectedFun 2 (λ (f : A → A) → q ∘ f)
  → (u : A → A)
  → isEquiv (λ (f : A → T) → f ∘ u)
  → isEquiv u
detectsByConnectedPost {A = A} {T = T} q c u test =
  PT.rec (isPropIsEquiv u) fromLift
    (isConnectedSuc→isSurjection c (invEq E q))
  where
  postq : (A → A) → (A → T)
  postq f = q ∘ f

  E : (A → T) ≃ (A → T)
  E = (λ f → f ∘ u) , test

  fromLift : fiber postq (invEq E q) → isEquiv u
  fromLift (v , s) =
    PT.rec (isPropIsEquiv u) fromLeft
      (equalLifts postq c (v ∘ u) (idfun A) leftImage)
    where
    leftImage : postq (v ∘ u) ≡ postq (idfun A)
    leftImage = cong (fst E) s ∙ secEq E q

    fromLeft : v ∘ u ≡ idfun A → isEquiv u
    fromLeft left =
      PT.rec (isPropIsEquiv u)
        (λ right → isoToIsEquiv
          (iso u v (funExt⁻ right) (funExt⁻ left)))
        (equalLifts postq c (u ∘ v) (idfun A) rightImage)
      where
      rightImage : postq (u ∘ v) ≡ postq (idfun A)
      rightImage =
        sym (retEq E (postq (u ∘ v)))
        ∙ cong (invEq E) (cong (λ g → q ∘ u ∘ g) left)
        ∙ retEq E (postq (idfun A))

-- Loop translation supplies uniform loop spaces, without assuming any
-- H-space structure on the type whose suspension is being probed.
loopSpaceUniform : {X : Type ℓ} (x : X) (p : x ≡ x)
  → (p ≡ p) ≃ (refl {x = x} ≡ refl)
loopSpaceUniform x p = invEquiv
  (compEquiv
    (congEquiv {x = refl} {y = refl} (compPathlEquiv p))
    (conjugatePathEquiv (sym (rUnit p))))

OctonionicProbe : Type₀
OctonionicProbe = Path (Susp (S₊ 7)) north north

octonionicProbeLoops : (p : OctonionicProbe)
  → (p ≡ p) ≃ (refl {x = north {A = S₊ 7}} ≡ refl)
octonionicProbeLoops = loopSpaceUniform north

octonionicProbeUnit : S₊ 7 → OctonionicProbe
octonionicProbeUnit = toSusp (S₊∙ 7)

-- S7 is 8-connected in h-level indexing.  Freudenthal with n=6 makes
-- its suspension unit 14-connected; lowering to 9 supplies the section
-- theorem over S7.  These numbers are library indices, not dimensions.
octonionicProbeUnitConnected : isConnectedFun 9 octonionicProbeUnit
octonionicProbeUnitConnected =
  isConnectedFunSubtr 9 5 octonionicProbeUnit
    (isConnectedσ 6 (sphereConnected 7))

octonionicProbePostConnected :
  isConnectedFun 2 (λ (f : S₊ 7 → S₊ 7) → octonionicProbeUnit ∘ f)
octonionicProbePostConnected =
  connectedSpherePost 7 octonionicProbeUnit octonionicProbeUnitConnected

octonionicProbeDetects : (u : S₊ 7 → S₊ 7)
  → isEquiv (λ (f : S₊ 7 → OctonionicProbe) → f ∘ u)
  → isEquiv u
octonionicProbeDetects =
  detectsByConnectedPost octonionicProbeUnit octonionicProbePostConnected

