{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenQuaternionicAxis where

-- The quaternionic component maps the involution δν² into the
-- kernel of E₄. Indeed Eδν² = W₈ν², and Σq after W₈ factors
-- through S⁹, whose group in degree twenty-one vanishes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module SuspendedSquareFactor where
  -- Postcomposing the Whitehead square with a suspension Σf
  -- factors through the join of the two targets of f. In particular
  -- it vanishes after precomposition in any degree where that join
  -- has trivial homotopy group.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
  open import Cubical.Foundations.Isomorphism using (isoFunInjective; Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
  open import Cubical.HITs.Sn.Multiplication using (sphere→Join; joinSphereEquiv∙)
  open import Cubical.HITs.Susp using (north; merid; suspFun)
  open import Cubical.HITs.Join using (join; join∙; inl; inr; push)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Whitehead using ([_∣_])
  open import Cubical.Homotopy.Group.Base using (π'; π'GrIso; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StemSeven.EtaPre using (module With)
  open IsGroupHom
  open ST using (∣_∣₂)

  module At (r s : ℕ) (f : S₊∙ (suc r) →∙ S₊∙ (suc s)) where
    private
      m = suc r
      n = suc s
      X = S₊∙ (suc m)
      Y = S₊∙ (suc n)
      D = join∙ (S₊∙ n) (S₊∙ n)
      g = suspFun (fst f)
      W = [ idfun∙ X ∣ idfun∙ X ]

      both : join (S₊ m) (S₊ m) → typ D
      both (inl a) = inl (fst f a)
      both (inr b) = inr (fst f b)
      both (push a b i) = push (fst f a) (fst f b) i

      loop : S₊ n → pt Y ≡ pt Y
      loop a = (merid a ∙ sym (merid (fst f (pt (S₊∙ m))))) ∙ refl

      read : D →∙ Y
      fst read (inl a) = north
      fst read (inr b) = north
      fst read (push a b i) = (loop b ∙ loop a) i
      snd read = refl

      through : S₊∙ (suc (m + m)) →∙ D
      through = both ∘ sphere→Join m m , cong inl (snd f)

      one : (a : S₊ m) → cong g (σS a ∙ refl) ≡ loop (fst f a)
      one a = cong-∙ g (σS a) refl ∙
        cong (_∙ refl) (cong-∙ g (merid a) (sym (merid (pt (S₊∙ m)))))

      step : (a b : S₊ m) →
        cong g ((σS b ∙ refl) ∙ σS a ∙ refl) ≡ (loop (fst f b) ∙ loop (fst f a))
      step a b = cong-∙ g _ _ ∙ cong₂ _∙_ (one b) (one a)

      via : (x : join (S₊ m) (S₊ m)) →
        g (fst (Cubical.Homotopy.Whitehead.[_∣_]-pre (idfun∙ X) (idfun∙ X)) x) ≡ fst read (both x)
      via (inl a) = refl
      via (inr b) = refl
      via (push a b i) j = step a b j i

      factor : suspMap r f ∘∙ W ≡ read ∘∙ through
      factor = cong (_∘∙ W) (sym (With.to-normal f))
        ∙ cong (With.straight f ∘∙_) (sym white)
        ∙ ΣPathP (funExt (via ∘ sphere→Join m m) , refl)
        where
        white : (fst W , refl) ≡ W
        white = ΣPathP (refl , rUnit refl)

    abstract
      zero : (k : ℕ) → isContr (π' (suc k) (S₊∙ (suc (n + n)))) →
        (u : S₊∙ (suc k) →∙ S₊∙ (suc (m + m))) →
        ∣ suspMap r f ∘∙ (W ∘∙ u) ∣₂ ≡ 1π' (suc k)
      zero k bound u = cong ∣_∣₂ (sym (∘∙-assoc (suspMap r f) W u)
        ∙ cong (_∘∙ u) factor ∙ ∘∙-assoc read through u)
        ∙ cong (fst (π'∘∙Hom k read)) null ∙ pres1 (snd (π'∘∙Hom k read))
        where
        e : Iso (π' (suc k) D) (π' (suc k) (S₊∙ (suc (n + n))))
        e = fst (π'GrIso k (joinSphereEquiv∙ n n))
        null : ∣ through ∘∙ u ∣₂ ≡ 1π' (suc k)
        null = isoFunInjective e _ _ (isContr→isProp bound _ _)

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StemSeven.FourthStem using (q)
open import ThreeByThree using (send; Period)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (module Post)
open import LowProducts using (ν²)
open import ThirteenBinary using (δν²; bottom)
open import ThirteenSeven using (two)
import DeltaWhitehead
import TwelfthIntegral

A₄ = π'Gr 19 (S₊∙ 4)
A₅ = π'Gr 20 (S₊∙ 5)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 18
E₄ = suspMapπ'Hom {A = S₊∙ 4} 19
post = π'∘∙Hom 19 q
z = fst post δν²

abstract
  period : Period 2 A₄ z
  period = send {n = 2} post δν² (two δν² bottom)

  killed : isInKer E₄ z
  killed = Post.natural 19 6 3 q 1 δν²
    ∙ cong (fst (π'∘∙Hom 20 (suspMap 6 q))) DeltaWhitehead.suspension
    ∙ SuspendedSquareFactor.At.zero 6 3 q 20 TwelfthIntegral.nine
      (suspMap 19 (Stem.suspend 6 ν² 6))
