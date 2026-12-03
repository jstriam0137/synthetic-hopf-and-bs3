{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedLoopShiftNaturality where

-- Naturality of the specified iterated equivalence, including the
-- dependent transport along m+suc n = suc(m+n) at every successor.
-- The source and target pointed spaces may have different universes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; GroupEquiv→GroupHom; GroupHom≡; compGroupEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; flipΩPath; flipΩIso)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift

private
  variable
    ℓ ℓ' : Level

  -- The same literal loop interchange as LoopShiftNaturality, here
  -- retaining independent source and target universe parameters.
  flip-map : {A : Pointed ℓ} {B : Pointed ℓ'} (q : ℕ) (h : A →∙ B)
    → PathP (λ i → flipΩPath {A = A} q i →∙ flipΩPath {A = B} q i)
      (Ω^→ (suc q) h) (Ω^→ q (Ω→ h))
  flip-map zero h = refl
  flip-map (suc q) h i = Ω→ (flip-map q h i)

  flip-inverse : {A : Pointed ℓ} {B : Pointed ℓ'} (q : ℕ) (h : A →∙ B)
    (x : typ ((Ω^ q) (Ω A)))
    → Iso.inv (flipΩIso {A = B} q) (Ω^→ q (Ω→ h) .fst x)
      ≡ Ω^→ (suc q) h .fst (Iso.inv (flipΩIso {A = A} q) x)
  flip-inverse {A = A} q h x = fromPathP
    (λ i → flip-map q h (~ i) .fst
      (transport-filler (sym (cong fst (flipΩPath {A = A} q))) x i))

one-natural-point : {A : Pointed ℓ} {B : Pointed ℓ'} (n : ℕ) (h : A →∙ B)
  (x : πAb n (Ω A) .fst)
  → πAbMap (suc n) h .fst (Shift.one n A .fst .fst x)
    ≡ Shift.one n B .fst .fst (πAbMap n (Ω→ h) .fst x)
one-natural-point n h = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ x → cong ST.∣_∣₂ (sym (flip-inverse (2 + n) h x)))

one-natural : {A : Pointed ℓ} {B : Pointed ℓ'} (n : ℕ) (h : A →∙ B)
  → compGroupHom (GroupEquiv→GroupHom (Shift.one n A)) (πAbMap (suc n) h)
    ≡ compGroupHom (πAbMap n (Ω→ h)) (GroupEquiv→GroupHom (Shift.one n B))
one-natural n h = GroupHom≡ (funExt (one-natural-point n h))

iterated-natural-point : {A : Pointed ℓ} {B : Pointed ℓ'}
  (m n : ℕ) (h : A →∙ B) (x : πAb n ((Ω^ m) A) .fst)
  → πAbMap (m + n) h .fst (Shift.iterated m n A .fst .fst x)
    ≡ Shift.iterated m n B .fst .fst (πAbMap n (Ω^→ m h) .fst x)
iterated-natural-point zero n h x = refl
iterated-natural-point {A = A} {B = B} (suc m) n h x = transport
  (λ i → πAbMap (index i) h .fst (source-filler i .fst .fst x)
    ≡ target-filler i .fst .fst (πAbMap n (Ω^→ (suc m) h) .fst x))
  (iterated-natural-point m (suc n) h (Shift.one n ((Ω^ m) A) .fst .fst x)
    ∙ cong (Shift.iterated m (suc n) B .fst .fst) (one-natural-point n (Ω^→ m h) x))
  where
  index = +-suc m n
  source-family = λ k → AbGroupEquiv (πAb n ((Ω^ (suc m)) A)) (πAb k A)
  target-family = λ k → AbGroupEquiv (πAb n ((Ω^ (suc m)) B)) (πAb k B)
  source-filler = transport-filler (cong source-family index)
    (compGroupEquiv (Shift.one n ((Ω^ m) A)) (Shift.iterated m (suc n) A))
  target-filler = transport-filler (cong target-family index)
    (compGroupEquiv (Shift.one n ((Ω^ m) B)) (Shift.iterated m (suc n) B))

iterated-natural : {A : Pointed ℓ} {B : Pointed ℓ'} (m n : ℕ) (h : A →∙ B)
  → compGroupHom (GroupEquiv→GroupHom (Shift.iterated m n A)) (πAbMap (m + n) h)
    ≡ compGroupHom (πAbMap n (Ω^→ m h)) (GroupEquiv→GroupHom (Shift.iterated m n B))
iterated-natural m n h = GroupHom≡ (funExt (iterated-natural-point m n h))
