{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.HomotopyDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
import Cubical.HITs.Pushout.Base as Pushout
import Cubical.HITs.Susp.Base as Susp
import Cubical.HITs.S1.Base as Circle
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.Homotopy.Connected

private
  variable
    ℓA ℓB ℓC ℓP : Level

-- The coefficient universe is an explicit part of the statement. A
-- section is merely inhabited; no choice principle is inserted.
Dimension : (ℓP : Level) → ℕ → Type ℓA → Type (ℓ-max ℓA (ℓ-suc ℓP))
Dimension ℓP d A = (P : A → Type ℓP)
  → ((a : A) → isConnected (suc d) (P a))
  → PT.∥ ((a : A) → P a) ∥₁

inhabited : {A : Type ℓA} → isConnected 1 A → PT.∥ A ∥₁
inhabited c = Iso.inv propTruncTrunc1Iso (fst c)

weaken : {A : Type ℓA} {d : ℕ} → Dimension ℓP d A → Dimension ℓP (suc d) A
weaken {d = d} dim P con = dim P (λ a → isConnectedSubtr (suc d) 1 (con a))

along-equiv : {A : Type ℓA} {B : Type ℓB} {d : ℕ}
  → A ≃ B → Dimension ℓP d A → Dimension ℓP d B
along-equiv e dim P con = PT.map
  (λ s b → subst P (secEq e b) (s (invEq e b)))
  (dim (λ a → P (fst e a)) (λ a → con (fst e a)))

contractible : {A : Type ℓA} → isContr A → Dimension ℓP 0 A
contractible c P con = PT.map
  (λ a x → subst P (snd c x) a) (inhabited (con (fst c)))

unit : Dimension ℓP 0 Unit
unit = contractible (tt , λ { tt → refl })

boolean : Dimension ℓP 0 Bool
boolean P con = PT.rec PT.squash₁
  (λ a → PT.map (λ b → λ { false → a ; true → b }) (inhabited (con true)))
  (inhabited (con false))

circle : Dimension ℓP 1 Circle.S¹
circle P con = PT.rec PT.squash₁ build
  (inhabited (isConnectedSubtr 1 1 (con Circle.base)))
  where
  build : P Circle.base → PT.∥ ((x : Circle.S¹) → P x) ∥₁
  build a = PT.map section (inhabited
    (isConnectedPathP 1 (con Circle.base) a a))
    where
    section : PathP (λ i → P (Circle.loop i)) a a → (x : Circle.S¹) → P x
    section p Circle.base = a
    section p (Circle.loop i) = p i

pushout : {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (d : ℕ) (f : A → B) (g : A → C)
  → Dimension ℓP d A → Dimension ℓP (suc d) B → Dimension ℓP (suc d) C
  → Dimension ℓP (suc d) (Pushout.Pushout f g)
pushout {A = A} d f g dimA dimB dimC P con =
  PT.rec PT.squash₁ (λ l → PT.rec PT.squash₁ (build l)
    (dimC (λ c → P (Pushout.inr c)) (λ c → con (Pushout.inr c))))
    (dimB (λ b → P (Pushout.inl b)) (λ b → con (Pushout.inl b)))
  where
  build : (l : (b : _) → P (Pushout.inl b))
    (r : (c : _) → P (Pushout.inr c))
    → PT.∥ ((x : Pushout.Pushout f g) → P x) ∥₁
  build l r = PT.map section (dimA Matching
    (λ a → isConnectedPathP (suc d) (con (Pushout.inr (g a))) (l (f a)) (r (g a))))
    where
    Matching : A → Type _
    Matching a = PathP (λ i → P (Pushout.push a i)) (l (f a)) (r (g a))
    section : ((a : A) → Matching a) → (x : Pushout.Pushout f g) → P x
    section h (Pushout.inl b) = l b
    section h (Pushout.inr c) = r c
    section h (Pushout.push a i) = h a i

suspension : {A : Type ℓA} (d : ℕ)
  → Dimension ℓP d A → Dimension ℓP (suc d) (Susp.Susp A)
suspension {A = A} d dim P con = PT.rec PT.squash₁
  (λ n → PT.rec PT.squash₁ (build n)
    (inhabited (isConnectedSubtr' (suc d) 1 (con Susp.south))))
  (inhabited (isConnectedSubtr' (suc d) 1 (con Susp.north)))
  where
  build : P Susp.north → P Susp.south → PT.∥ ((x : Susp.Susp A) → P x) ∥₁
  build n s = PT.map section (dim Matching
    (λ a → isConnectedPathP (suc d) (con Susp.south) n s))
    where
    Matching : A → Type _
    Matching a = PathP (λ i → P (Susp.merid a i)) n s
    section : ((a : A) → Matching a) → (x : Susp.Susp A) → P x
    section h Susp.north = n
    section h Susp.south = s
    section h (Susp.merid a i) = h a i

sphere : (n : ℕ) → Dimension ℓP n (S₊ n)
sphere zero = boolean
sphere (suc zero) = circle
sphere (suc (suc n)) = suspension (suc n) (sphere (suc n))

-- To contract A, the dimension hypothesis must support A's own universe:
-- the tested family is the actual path family x₀ = x.
contract-from-dimension : {A : Type ℓA} (d : ℕ) (a₀ : A)
  → Dimension ℓA d A → isConnected (suc (suc d)) A → isContr A
contract-from-dimension d a₀ dim con = PT.rec isPropIsContr
  (λ h → a₀ , h)
  (dim (λ a → a₀ ≡ a) (λ a → isConnectedPath (suc d) con a₀ a))
