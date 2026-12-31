{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
open import Cubical.Data.Nat using (ℕ; suc; _+_; +∸)
module ProjectivePinch (r : ℕ) where

-- A family of pinches on S^(r+1) with two unordered leaves.
-- The wedge-to-product map is 2(r+1)-connected, enough to extend
-- the usual ordered pinch over the r-skeleton of projective space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Wedge.Base using (⋁gen∙; _⋁_; ⋁↪)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→; Ω^→pres∙; Ω^→∘∙; Ω^→const)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import HopfInvariantOne.SteenrodSource.Cubical.Data.Bool using (ΠBool×Iso)
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base using (RP∞'pt→Prop; module RP∞'-fields)
open import RelativePair using (Two; standard)

import LoopCoordinates
import Cubical.Data.Nat as N
open import Cubical.Homotopy.Loopspace using (Ω^_)
private
  d = suc r
  A = S₊∙ d
  Loops : Pointed₀ → Pointed₀
  Loops X = (Ω^ d) X

W : Two → Pointed₀
W U = ⋁gen∙ (fst U) (λ _ → A)

incl : {U : Two} → fst U → A →∙ W U
fst (incl i) x = inr (i , x)
snd (incl i) = sym (push i)

private
  Product : Two → Pointed₀
  Product U = (fst U → S₊ d) , λ _ → pt A

  entry : (U : Two) → fst U → fst U → A →∙ A
  entry U i = RP∞'-fields.elimRP∞' U {B = λ _ → A →∙ A} i (idfun∙ A) (const∙ A A)

  include : (U : Two) → W U →∙ Product U
  fst (include U) (inl tt) b = pt A
  fst (include U) (inr (a , x)) b = fst (entry U a b) x
  fst (include U) (push a i) b = snd (entry U a b) (~ i)
  snd (include U) = refl

  -- Collapse the whisker at the true summand. The other whisker
  -- becomes the path between the two base points of the binary wedge.
  binary : Iso (typ (W standard)) (A ⋁ A)
  Iso.fun binary (inl tt) = inl (pt A)
  Iso.fun binary (inr (true , x)) = inl x
  Iso.fun binary (inr (false , x)) = inr x
  Iso.fun binary (push true i) = inl (pt A)
  Iso.fun binary (push false i) = push tt i
  Iso.inv binary (inl x) = inr (true , x)
  Iso.inv binary (inr x) = inr (false , x)
  Iso.inv binary (push tt i) = (sym (push true) ∙ push false) i
  Iso.sec binary (inl x) = refl
  Iso.sec binary (inr x) = refl
  Iso.sec binary (push tt i) j = (cong-∙ (Iso.fun binary) (sym (push true)) (push false)
    ∙ sym (lUnit (push tt))) j i
    where open import Cubical.Foundations.GroupoidLaws using (cong-∙)
  Iso.ret binary (inl tt) j = push true (~ j)
  Iso.ret binary (inr (true , x)) j = inr (true , x)
  Iso.ret binary (inr (false , x)) j = inr (false , x)
  Iso.ret binary (push true i) j = push true (i ∨ ~ j)
  Iso.ret binary (push false i) j = compPath-filler' (sym (push true)) (push false) (~ j) i

  coordinates : Iso (typ (Product standard)) (S₊ d × S₊ d)
  coordinates = ΠBool×Iso {A = λ _ → S₊ d}

  opaque
    triangle : (z : typ (W standard)) →
      ⋁↪ {A = A} {B = A} (Iso.fun binary z) ≡ Iso.fun coordinates (fst (include standard) z)
    triangle (inl tt) = refl
    triangle (inr (true , x)) = refl
    triangle (inr (false , x)) = refl
    triangle (push true i) = refl
    triangle (push false i) = refl

    -- After evaluating at true and false, this is the usual wedge
    -- inclusion. Blakers–Massey gives the claimed connectivity.
    connectivity : (U : Two) → isConnectedFun (d + d) (fst (include U))
    connectivity = RP∞'pt→Prop (λ _ → isPropΠ λ _ → isPropIsContr)
      (isConnectedFunCancel' (fst (include standard)) (Iso.fun coordinates) (d + d)
        (isEquiv→isConnected _ (isoToIsEquiv coordinates) (suc (d + d)))
        (subst (isConnectedFun (d + d)) (funExt triangle)
          (isConnectedComp (⋁↪ {A = A} {B = A}) (Iso.fun binary) (d + d)
            (isConnected⋁↪ (sphereConnected d) (sphereConnected d))
            (isEquiv→isConnected _ (isoToIsEquiv binary) (d + d)))))

  B = Product standard
  L = W standard
  J₀ = include standard
  eval : Bool → B →∙ A
  eval b = (λ y → y b) , refl
  project : Bool → L →∙ A
  project b = (λ y → fst J₀ y b) , refl
  axis : Bool → A →∙ L
  axis = incl {standard}

  opaque
    pair : (a b : Bool) → project b ∘∙ axis a ≡ entry standard a b
    pair true true = ΣPathP (refl , sym (rUnit refl))
    pair true false = ΣPathP (refl , sym (rUnit refl))
    pair false true = ΣPathP (refl , sym (rUnit refl))
    pair false false = ΣPathP (refl , sym (rUnit refl))

module At (g : typ (Loops A)) where
  private
    diag : (U : Two) → A →∙ Product U
    diag U = (λ x _ → x) , refl
    diagonal : (U : Two) → typ (Loops (Product U))
    diagonal U = fst (Ω^→ d (diag U)) g

  Pinch : Two → Type₀
  Pinch U = fiber (fst (Ω^→ d (include U))) (diagonal U)

  read : {U : Two} → Pinch U → typ (Loops (W U))
  read = fst

  opaque
    connected : (U : Two) → isConnected d (Pinch U)
    connected U = subst (λ k → isConnected k (Pinch U)) (+∸ d d)
      (isConnectedΩ^→ (r + d) d (include U) (connectivity U) (diagonal U))

  private
    part : Bool → typ (Loops L)
    part a = fst (Ω^→ d (axis a)) g

    total : typ (Loops L)
    total = part true ∙ part false

    opaque
      block : (a b : Bool) → fst (Ω^→ d (project b)) (part a) ≡ fst (Ω^→ d (entry standard a b)) g
      block a b = cong (λ f → fst f g)
        (sym (Ω^→∘∙ d (project b) (axis a)) ∙ cong (Ω^→ d) (pair a b))

      identity : (k : ℕ) → Ω^→ k (idfun∙ A) ≡ idfun∙ ((Ω^ k) A)
      identity N.zero = refl
      identity (suc k) = cong Ω→ (identity k) ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ p → sym (rUnit p))

      unit : fst (Ω^→ d (idfun∙ A)) g ≡ g
      unit = cong (λ f → fst f g) (identity d)

      zero : fst (Ω^→ d (const∙ A A)) g ≡ refl
      zero = cong (λ f → fst f g) (Ω^→const {A = A} {B = A} d)

      one : (b : Bool) → fst (Ω^→ d (project b)) total ≡ g
      one true = Ω^→pres∙ (project true) r (part true) (part false)
        ∙ cong₂ _∙_ (block true true ∙ unit) (block false true ∙ zero) ∙ sym (rUnit g)
      one false = Ω^→pres∙ (project false) r (part true) (part false)
        ∙ cong₂ _∙_ (block true false ∙ zero) (block false false ∙ unit) ∙ sym (lUnit g)

      projects : fst (Ω^→ d J₀) total ≡ diagonal standard
      projects = LoopCoordinates.At.joint r (λ (_ : Bool) → A) _ _ λ b →
        cong (λ z → fst z total) (sym (Ω^→∘∙ d (eval b) J₀)
          ∙ cong (Ω^→ d) (ΣPathP (refl , sym (rUnit refl))))
        ∙ one b ∙ sym (cong (λ z → fst z g) (sym (Ω^→∘∙ d (eval b) (diag standard))
          ∙ cong (Ω^→ d) (ΣPathP (refl , sym (rUnit refl)))) ∙ unit)

  ordered : Pinch standard
  ordered = total , projects

  formula : read {standard} ordered ≡ fst (Ω^→ d (incl {standard} true)) g
    ∙ fst (Ω^→ d (incl {standard} false)) g
  formula = refl
