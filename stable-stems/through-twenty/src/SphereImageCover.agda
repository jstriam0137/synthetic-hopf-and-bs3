{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphereImageCover where

-- A map out of a sphere can cover all multiples of a
-- homotopy group after suspension. Freudenthal moves the
-- cover and its generating map back one dimension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; equivToIso; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
import InducedTransfer
open import SuspendedClasses using (step; normalize; compose)

Covers : {X : Pointed₀} {d : ℕ} (n k : ℕ) (f : S₊∙ (suc d) →∙ X) → Type₀
Covers {X} n k f = (x : fst (π'Gr n X)) → isInIm (π'∘∙Hom n f) (pos k ℤ[ π'Gr n X ]· x)

Covered : (n d k : ℕ) (X : Pointed₀) → Type₀
Covered n d k X = T.∥ Σ[ f ∈ (S₊∙ (suc d) →∙ X) ] Covers n k f ∥₁

abstract
  along : (n d k : ℕ) {X Y : Pointed₀} → typ X ≃ typ Y → isConnected 2 (typ Y) →
    Covered n d k Y → Covered n d k X
  along n d k {X} {Y} e c t = subst
    (λ A → (a : A) → Covered n d k (A , a)) (sym (ua e))
    (λ a → Tr.rec T.squash₁ (λ p → subst (λ y → Covered n d k (typ Y , y)) p t)
      (fst (isConnectedPath 1 c (pt Y) a))) (pt X)

module At (X : Pointed₀) (m : ℕ) (c : isConnected (2 + m) (typ X))
  (n d : ℕ) (a : 2 + n ≤ m + suc m) (b : 2 + d ≤ m + suc m)
  (r : 2 + n ≤ d + suc d) where
  private
    Y = Susp∙ (typ X)
    U = S₊∙ (suc d)
    s = step U d n (sphereConnected (suc d)) r
    h = step X m n c a
    g = step X m d c b
    u = suspMapπ'Hom {A = X} n

    abstract
      natural : (f : U →∙ X) (x : fst (π'Gr n U)) →
        fst u (fst (π'∘∙Hom n f) x) ≡ fst (π'∘∙Hom (suc n) (suspMap d f)) (fst (fst s) x)
      natural f = S.elim (λ _ → S.isSetPathImplicit) λ v → cong S.∣_∣₂
        (sym (normalize n (f ∘∙ v)) ∙ compose 1 f v ∙ cong₂ _∘∙_ (normalize d f) (normalize n v))

      recover : (k : ℕ) (f : U →∙ X) → Covers (suc n) k (suspMap d f) → Covers n k f
      recover k f cover x = T.map (λ { (v , t) → invEq (fst s) v ,
        isoFunInjective (equivToIso (fst h)) _ _
          (natural f (invEq (fst s) v) ∙ cong (fst (π'∘∙Hom (suc n) (suspMap d f))) (secEq (fst s) v)
            ∙ t ∙ sym (homPresℤ· u x (pos k))) }) (cover (fst u x))

  abstract
    desuspend : (k : ℕ) → Covered (suc n) (suc d) k Y → Covered n d k X
    desuspend k = T.rec T.squash₁ λ { (f , p) → T.rec T.squash₁ (λ { (v , e) →
      T.map (λ q → v , recover k v (subst (Covers (suc n) k) (sym q) p))
        (Cubical.Foundations.Isomorphism.Iso.fun S.PathIdTrunc₀Iso e) })
      (represent (invEq (fst g) S.∣ f ∣₂) (secEq (fst g) S.∣ f ∣₂)) }
      where
      represent : {f : S₊∙ (2 + d) →∙ Y} (z : fst (π'Gr d X)) → fst (fst g) z ≡ S.∣ f ∣₂ →
        T.∥ Σ[ v ∈ (U →∙ X) ] S.∣ suspMap d v ∣₂ ≡ S.∣ f ∣₂ ∥₁
      represent {f} = S.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
        λ v t → T.∣ v , t ∣₁

-- Lift a generating map through a comparison. Only the degree of
-- the map and the exponent of the kernel in the test degree matter.
module Pull {X Y : Pointed₀} (f : X →∙ Y) (n d m : ℕ)
  (onto : isSurjective (π'∘∙Hom d f)) where
  G = π'Gr (suc n) X
  q = π'∘∙Hom (suc n) f
  p = Torsion.scale G (π'-comm n {A = X}) m

  module Via (ker : (x : fst G) → isInKer q x → isInKer p x) where
    private
      module L = InducedTransfer.Along q q p ker (λ x → T.∣ x , refl ∣₁)

      abstract
        same : (x y : fst G) → fst q x ≡ fst q y → fst p x ≡ fst p y
        same x y t = sym (L.value y x t) ∙ L.value y y refl

        through : (k : ℕ) (g : S₊∙ (suc d) →∙ X) → Covers (suc n) k (f ∘∙ g) →
          Covers (suc n) (m · k) g
        through k g cover x = T.map (λ { (v , t) → pos m ℤ[ π'Gr (suc n) (S₊∙ (suc d)) ]· v ,
          homPresℤ· h v (pos m) ∙ same (fst h v) (pos k ℤ[ G ]· x)
            (assoc v ∙ t ∙ sym (homPresℤ· q x (pos k))) ∙ sym (multiply G x m k) })
          (cover (fst q x))
          where
          h : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr (suc n) (S₊∙ (suc d))) G
          h = π'∘∙Hom (suc n) g
          assoc : (v : fst (π'Gr (suc n) (S₊∙ (suc d)))) →
            fst q (fst h v) ≡ fst (π'∘∙Hom (suc n) (f ∘∙ g)) v
          assoc = S.elim (λ _ → S.isSetPathImplicit) λ z → cong S.∣_∣₂ (sym (∘∙-assoc f g z))

    abstract
      pull : (k : ℕ) → Covered (suc n) d k Y → Covered (suc n) d (m · k) X
      pull k = T.rec T.squash₁ λ { (g , cover) → T.rec T.squash₁ (λ { (v , t) → use g cover v t })
        (onto S.∣ g ∣₂) }
        where
        use : (g : S₊∙ (suc d) →∙ Y) → Covers (suc n) k g → (v : fst (π'Gr d X)) →
          fst (π'∘∙Hom d f) v ≡ S.∣ g ∣₂ → Covered (suc n) d (m · k) X
        use g c = S.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
          λ v t → T.map (λ e → v , through k v (subst (Covers (suc n) k) (sym e) c))
            (Cubical.Foundations.Isomorphism.Iso.fun S.PathIdTrunc₀Iso t)
