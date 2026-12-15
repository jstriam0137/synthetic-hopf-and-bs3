{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedClasses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; invIso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-assoc; +-suc; +∸)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; ≤-suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; north; south; merid; suspFunComp)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; suspMapΩ-connected; Ωσ→suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import StemSeven.EtaPre as Pre

-- Iterated ordinary suspension and its action on pointed homotopy classes.
-- We retain the literal suspension maps to simplify comparisons with joins.
S : ℕ → Pointed₀ → Pointed₀
S zero X = X
S (suc k) X = Susp∙ (typ (S k X))

up∙ : {X Y : Pointed₀} (k : ℕ) → X →∙ Y → S k X →∙ S k Y
up∙ zero f = f
up∙ (suc k) f = suspFun∙ (fst (up∙ k f))

abstract
  pointed : {X Y : Pointed₀} → isConnected 3 (typ Y) →
    (f g : X →∙ Y) → fst f ≡ fst g → ∣ f ∣₂ ≡ ∣ g ∣₂
  pointed {X} {Y} con f g p = Tr.rec (ST.squash₂ _ _) (λ q → cong ∣_∣₂ (ΣPathP (p , q)))
    (fst (isConnectedPathP 1 {A = λ i → p i (pt X) ≡ pt Y}
      (isConnectedPath 2 con _ _) (snd f) (snd g)))

  conn : {X : Pointed₀} (n k : ℕ) → isConnected n (typ X) → isConnected (k + n) (typ (S k X))
  conn n zero c = c
  conn {X} n (suc k) c = isConnectedSusp (k + n) (conn {X} n k c)

  cone : (η : S₊∙ 7 →∙ S₊∙ 6) → isConnected 7 (typ (PointedArrow.Cofiber η))
  cone η = isConnectedCofib 5 (isConnectedFunCancel' (fst η) (λ _ → tt) 6
    (isConnected→isConnectedFun 7 (sphereConnected 6))
    (isConnected→isConnectedFun 6 (isConnectedSubtr 6 2 (sphereConnected 7))))

-- The library's suspension map ends at the north pole. Ordinary
-- suspension instead sends the south pole to the south pole.
abstract
  normalize : {X : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ X) →
    suspFun∙ (fst f) ≡ suspMap n f
  normalize n f k .fst north = north
  normalize {X} n f k .fst south = merid (pt X) (~ k)
  normalize {X} n f k .fst (merid a i) =
    compPath-filler (merid (fst f a)) (sym (merid (pt X))) k i
  normalize n f k .snd = refl

private
  cut : {m n : ℕ} → suc (suc n) ≤ m → 2 ≤ m ∸ n
  cut {m} {n} (k , p) = k , sym (+∸ (k + 2) n) ∙ cong (_∸ n) (sym (+-assoc k 2 n) ∙ p)

-- Freudenthal at a general pointed target. The map of the equivalence
-- is definitionally the standard suspension homomorphism.
step : (X : Pointed₀) (m n : ℕ) → isConnected (2 + m) (typ X) →
  2 + n ≤ m + suc m → GroupEquiv (π'Gr n X) (π'Gr (suc n) (S 1 X))
step X m n c r = (fst hom , subst isEquiv agrees (isoToIsEquiv comparison)) , snd hom
  where
  f = suspMap {A = X} n
  hom = suspMapπ'Hom {A = X} n
  connected : isConnectedFun 2 f
  connected = isConnectedFun≤ 2 ((m + suc m) ∸ n) f (cut r)
    (transport (λ i → isConnectedFun ((m + suc m) ∸ n) (Ωσ→suspMap {A = X} n i))
      (suspMapΩ-connected m (suc n) {A = X} c))
  comparison = compIso Tr.setTruncTrunc2Iso
    (compIso (connectedTruncIso 2 f connected) (invIso Tr.setTruncTrunc2Iso))
  agrees : Iso.fun comparison ≡ fst hom
  agrees = funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl)

-- π'Gr n is indexed by the sphere of dimension n+1. The hypotheses
-- cover the entire range through π₁₈ of a 9-connected space.
module Five (X : Pointed₀) (c : isConnected 11 (typ X)) where
  private
    module Iter (n : ℕ) (r : n ≤ 17) where
      G : ℕ → Group₀
      G k = π'Gr (k + n) (S k X)

      range : (k : ℕ) → 2 + (k + n) ≤ (k + 9) + suc (k + 9)
      range zero = suc-≤-suc (suc-≤-suc r)
      range (suc k) = subst (suc (2 + (k + n)) ≤_)
        (cong suc (sym (+-suc (k + 9) (suc (k + 9)))))
        (≤-suc (suc-≤-suc (range k)))

      next : (k : ℕ) → GroupEquiv (G k) (G (suc k))
      next k = step (S k X) (k + 9) (k + n)
        (subst (λ j → isConnected j (typ (S k X))) (+-suc k 10 ∙ cong suc (+-suc k 9))
          (conn {X} 11 k c)) (range k)

      chain : (k : ℕ) → GroupEquiv (G 0) (G k)
      chain zero = idGroupEquiv
      chain (suc k) = compGroupEquiv {F = G 0} {G = G k} {H = G (suc k)} (chain k) (next k)

      module On (f : S₊∙ (suc n) →∙ X) where
        rep : (k : ℕ) → S₊∙ (suc (k + n)) →∙ S k X
        rep zero = f
        rep (suc k) = suspFun∙ (fst (rep k))

        abstract
          computes : (k : ℕ) → fst (fst (chain k)) ∣ f ∣₂ ≡ ∣ rep k ∣₂
          computes zero = refl
          computes (suc k) = cong (fst (fst (next k))) (computes k)
            ∙ cong ∣_∣₂ (sym (normalize (k + n) (rep k)))

  abstract
    stable : (n : ℕ) → n ≤ 17 → GroupEquiv (π'Gr n X) (π'Gr (5 + n) (S 5 X))
    stable n r = Iter.chain n r 5

    on-map : (n : ℕ) (r : n ≤ 17) (f : S₊∙ (suc n) →∙ X) →
      fst (fst (stable n r)) ∣ f ∣₂ ≡ ∣ up∙ 5 f ∣₂
    on-map n r f = Iter.On.computes n r f 5

-- Use the literal suspension throughout the join calculation.
abstract
  compose : {A B C : Pointed₀} (k : ℕ) (g : B →∙ C) (f : A →∙ B) →
    up∙ k (g ∘∙ f) ≡ up∙ k g ∘∙ up∙ k f
  compose zero g f = refl
  compose (suc k) g f = cong (λ z → suspFun∙ (fst z)) (compose k g f)
    ∙ ΣPathP (suspFunComp (fst (up∙ k g)) (fst (up∙ k f)) , rUnit refl)

  compose-class : {A B C : Pointed₀} (k : ℕ) (g : B →∙ C) (f : A →∙ B) →
    ∣ up∙ k (g ∘∙ f) ∣₂ ≡ ∣ up∙ k g ∘∙ up∙ k f ∣₂
  compose-class k g f = cong ∣_∣₂ (compose k g f)

-- Transport the precomposition homomorphism to a literal suspension.
module Right {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) (Y : Pointed₀) where
  private
    G = π'Gr (suc n) Y
    H = π'Gr (suc m) Y

  pre : GroupHom G H
  fst pre = ST.map (_∘∙ suspFun∙ (fst a))
  snd pre = subst
    (λ b → IsGroupHom (snd G) (ST.map (_∘∙ b)) (snd H))
    (sym (normalize m a)) (snd (Pre.With.At.by a Y))
