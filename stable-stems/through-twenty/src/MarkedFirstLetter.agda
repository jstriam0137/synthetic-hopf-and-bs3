{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedFirstLetter where

-- Only the degree-49 letter of the first observation is seen by ν.
-- A detected representative therefore supplies the required matching
-- equation, with the path component pinned by MarkedNuTrack.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomRed)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
open import MarkedNuTrack using (L; degree)
open import MarkedSecondLayer using (K)
open ST using (∣_∣₂)

S = S₊∙ 49

column : (i : Fin 6) → (S →∙ L) → S →∙ K (suc (degree i))
column i u = (λ x → fst u x i) , λ j → snd u j i

Hit : (S →∙ L) → Type
Hit u = ¬ (∣ column (2 , tt) u ∣₂ ≡ 0ₕ∙ 49)

module One (k : ℕ) where
  module A = Read.Sphere k
  n = suc (suc k)
  X = coHomRed n ℤ/2 (S₊∙ n)
  e = fst A.coefficient

  abstract
    one : (z : Fin 2) → ¬ (z ≡ fzero) → z ≡ fone
    one = ℤ/2-elim (λ contra → Empty.rec (contra refl)) (λ _ → refl)

    unit : (u : X) → ¬ (u ≡ 0ₕ∙ n) → fst e u ≡ fone
    unit u h = one _ λ z → h (sym (retEq e u) ∙
      cong (invEq e) (z ∙ sym (IsGroupHom.pres1 (snd A.coefficient))) ∙ retEq e (0ₕ∙ n))

    detects : (u v : X) → ¬ (u ≡ 0ₕ∙ n) → ¬ (v ≡ 0ₕ∙ n) → u ≡ v
    detects u v p q = sym (retEq e u) ∙ cong (invEq e) (unit u p ∙ sym (unit v q)) ∙ retEq e v

abstract
  same : (f g : S →∙ L) → Hit f → Hit g → T.∥ f ≡ g ∥₁
  same f g hf hg = T.map assemble (finite-choice (λ i → column i f ≡ column i g) choose)
    where
    other : (i : Fin 6) → ¬ (degree i ≡ 48) → T.∥ column i f ≡ column i g ∥₁
    other i p = Iso.fun ST.PathIdTrunc₀Iso
      (zero ∣ column i f ∣₂ ∙ sym (zero ∣ column i g ∣₂))
      where
      zero : (x : coHomRed (suc (degree i)) ℤ/2 S) → x ≡ 0ₕ∙ _
      zero = Initial.other-degree 48 (degree i) (λ q → p (Cubical.Data.Nat.injSuc q))
    choose : (i : Fin 6) → T.∥ column i f ≡ column i g ∥₁
    choose (0 , tt) = other (0 , tt) (<→≢ (2 , refl))
    choose (1 , tt) = other (1 , tt) (<→≢ (1 , refl))
    choose (2 , tt) = Iso.fun ST.PathIdTrunc₀Iso (One.detects 47 ∣ column (2 , tt) f ∣₂ ∣ column (2 , tt) g ∣₂ hf hg)
    choose (3 , tt) = other (3 , tt) (λ q → <→≢ (3 , refl) (sym q))
    choose (4 , tt) = other (4 , tt) (λ q → <→≢ (11 , refl) (sym q))
    choose (5 , tt) = other (5 , tt) (λ q → <→≢ (27 , refl) (sym q))
    assemble : ((i : Fin 6) → column i f ≡ column i g) → f ≡ g
    fst (assemble e j) x i = fst (e i j) x
    snd (assemble e j) l i = snd (e i j) l
