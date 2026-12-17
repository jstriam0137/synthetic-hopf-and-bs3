{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenHopfSplitting where

-- A section of suspension with vanishing Hopf invariant supplies
-- the second axis. The first is a square with the sign giving H = 2.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; -_; _·_; _+_; abs; abs→⊎; ·DistL+; ·rCancel; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
import HopfInvariantSection as S
open IsGroupHom

abstract
  period-zero : {B : Group₀} (f : GroupHom B ℤGroup) (n : ℕ)
    (period : (b : fst B) → pos (suc n) ℤ[ B ]· b ≡ GroupStr.1g (snd B)) →
    (b : fst B) → isInKer f b
  period-zero f n period b = ·lCancel m (fst f b) (pos 0)
    (ℤ·≡· m (fst f b) ∙ sym (homPresℤ· f b m)
      ∙ cong (fst f) (period b) ∙ pres1 (snd f)
      ∙ sym (rUnitℤ· ℤGroup m) ∙ sym (ℤ·≡· m (pos 0)))
    (λ p → snotz (cong abs p))
    where
    m : ℤ
    m = pos (suc n)

module Split {A B : Group₀} (H : GroupHom A ℤGroup) (E : GroupHom A B)
  (w : fst A) (absolute : abs (fst H w) ≡ 2)
  (parity : (a : fst A) → isInKer (compGroupHom H (modulo 1)) a)
  (dies : isInKer E w)
  (kernel : (a : fst A) → isInKer E a → T.∥ Σ[ k ∈ ℤ ] k ℤ[ A ]· w ≡ a ∥₁)
  (s : GroupHom B A) (section : (b : fst B) → fst E (fst s b) ≡ b)
  (zero : (b : fst B) → isInKer H (fst s b)) where

  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)
    module D = S.Detect H E w (λ z → snotz (sym absolute ∙ cong abs z)) kernel

    cancel : (x y : ℤ) → x · pos 2 ≡ y · pos 2 → x ≡ y
    cancel x y p = ·rCancel (pos 2) x y p (λ z → snotz (cong abs z))

    Oriented = Σ[ u ∈ fst A ] ((fst H u ≡ pos 2) × isInKer E u × ((u ≡ w) ⊎ (u ≡ U.inv w)))

    abstract
      positive : Oriented
      positive = choose (abs→⊎ _ 2 absolute)
        where
        choose : (fst H w ≡ pos 2) ⊎ (fst H w ≡ - pos 2) → Oriented
        choose (inl p) = w , p , dies , inl refl
        choose (inr p) = U.inv w , (presinv (snd H) w ∙ cong -_ p) ,
          (presinv (snd E) w ∙ cong V.inv dies ∙ GroupTheory.inv1g B) , inr refl

  free = fst positive
  free-H = fst (snd positive)
  free-E = fst (snd (snd positive))
  free-sign = snd (snd (snd positive))

  half : fst A → ℤ
  half a = fst (modulo-zero-multiple 1 (fst H a) (parity a))

  abstract
    twice-half : (a : fst A) → half a · pos 2 ≡ fst H a
    twice-half a = snd (modulo-zero-multiple 1 (fst H a) (parity a))

    unique : (a : fst A) → isInKer H a → a ≡ fst s (fst E a)
    unique a p = D.distinguishes _ _ p (zero (fst E a)) (sym (section (fst E a)))

  private
    abstract
      additive : (a b : fst A) → half (a U.· b) ≡ half a + half b
      additive a b = cancel _ _ (twice-half (a U.· b) ∙ pres· (snd H) a b
        ∙ sym (·DistL+ (half a) (half b) (pos 2) ∙ cong₂ _+_ (twice-half a) (twice-half b)))

    both : GroupHom A (DirProd ℤGroup B)
    both = (λ a → half a , fst E a) ,
      makeIsGroupHom (λ a b → ≡-× (additive a b) (pres· (snd E) a b))

    abstract
      mono : isInjective both
      mono a p = D.distinguishes a U.1g (sym (twice-half a) ∙ cong (_· pos 2) (cong fst p))
        (pres1 (snd H)) (cong snd p ∙ sym (pres1 (snd E)))

      onto : isSurjective both
      onto (k , b) = T.∣ (a U.· fst s b) , ≡-×
        (cancel _ _ (twice-half (a U.· fst s b) ∙ pres· (snd H) a (fst s b)
          ∙ cong₂ _+_ coord (zero b) ∙ GroupStr.·IdR (snd ℤGroup) _))
        (pres· (snd E) a (fst s b) ∙ cong₂ V._·_ null (section b) ∙ V.·IdL b) ∣₁
        where
        a : fst A
        a = k ℤ[ A ]· free
        coord : fst H a ≡ k · pos 2
        coord = homPresℤ· H free k ∙ cong (k ℤ[ ℤGroup ]·_) free-H ∙ sym (ℤ·≡· k (pos 2))
        null : isInKer E a
        null = homPresℤ· E free k ∙ cong (k ℤ[ B ]·_) free-E ∙ rUnitℤ· B k

  coordinates : GroupEquiv A (DirProd ℤGroup B)
  coordinates = BijectionIsoToGroupEquiv (bijIso both mono onto)

  abstract
    free-point : fst (fst coordinates) free ≡ (pos 1 , V.1g)
    free-point = ≡-× (cancel (half free) (pos 1) (twice-half free ∙ free-H)) free-E

    section-point : (b : fst B) → fst (fst coordinates) (fst s b) ≡ (pos 0 , b)
    section-point b = ≡-× (cancel (half (fst s b)) (pos 0) (twice-half (fst s b) ∙ zero b)) (section b)
