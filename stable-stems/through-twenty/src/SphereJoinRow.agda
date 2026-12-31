{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereJoinRow where

-- Signed coordinates for the two variables of a join. We take
-- the scalar in the second variable and orient the chart so that
-- maps of the first variable are ordinary suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; isEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Sn using (S₊; ptSn; σS; invSphere; invSphere'≡)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; -S^; -S^·2; join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙)
open import Cubical.Homotopy.Group.Base using (-Π)
import Cubical.HITs.Join as J
open import SuspensionCup using (cup; shift; natural; loop-natural)
open import SuspensionComposition using (S; module Along)
open import JoinRow using (arrow)
import GradedInterchange as G

private
  compare : (n m : ℕ) (x : S₊ n) (y : S₊ (suc m)) →
    PathP (λ i → S₊ (shift n m i)) (x ⌣S y) (cup n m x y)
  compare zero m true y = refl
  compare zero m false y = refl
  compare (suc zero) m base y = refl
  compare (suc zero) m (loop i) y = refl
  compare (suc (suc n)) m north y j = north
  compare (suc (suc n)) m south y j = north
  compare (suc (suc n)) m (merid x i) y j = σS (compare (suc n) m x y j) i

  direct : (a b : ℕ) → J.join (typ (S a)) (typ (S b)) → S₊ (3 + (a + b))
  direct a b (J.inl x) = north
  direct a b (J.inr y) = north
  direct a b (J.push x y i) = σS (cup (suc a) b x y) i

  coordinates : (a b : ℕ) → PathP (λ i → J.join (typ (S a)) (typ (S b)) → S₊ (suc (shift (suc a) b i)))
    (join→Sphere (suc a) (suc b)) (direct a b)
  coordinates a b i (J.inl x) = north
  coordinates a b i (J.inr y) = north
  coordinates a b i (J.push x y j) = σS (compare (suc a) b x y i) j

  abstract
    good : (a b : ℕ) → isEquiv (direct a b)
    good a b = transport (λ i → isEquiv (coordinates a b i)) (isoToIsEquiv (IsoSphereJoin (suc a) (suc b)))

chart : (a b : ℕ) → J.join (typ (S b)) (typ (S a)) ≃ S₊ (3 + (a + b))
chart a b = compEquiv (isoToEquiv J.join-comm) (direct a b , good a b)

up : (a b k : ℕ) → S a →∙ S b → S (2 + (k + a)) →∙ S (2 + (k + b))
up a b k = Along.ordinary a b (2 + k)

abstract
  horizontal : (a b k : ℕ) (f : S a →∙ S b) →
    PathP (λ i → ua (chart k a) i → ua (chart k b) i)
      (J.join→ (fst f) (idfun _)) (fst (up a b k f))
  horizontal a b k f = arrow (chart k a) (chart k b) _ _ law
    where
    law : (z : J.join (typ (S a)) (typ (S k))) →
      fst (chart k b) (J.join→ (fst f) (idfun _) z) ≡ fst (up a b k f) (fst (chart k a) z)
    law (J.inl x) = refl
    law (J.inr y) = refl
    law (J.push x y i) j = (loop-natural (1 + (k + a)) (1 + (k + b)) (Along.ordinary a b (1 + k) f)
      (cup (suc k) a y x) ∙ cong σS (natural a b f (suc k) y x)) (~ j) (~ i)

  negative : (n m : ℕ) (f : S n →∙ S m) (x : S₊ (2 + n)) →
    fst (-Π (suspFun∙ (fst f))) x ≡ invSphere (suspFun (fst f) x)
  negative n m f north = cong (suspFun (fst f)) (merid (ptSn _))
  negative n m f south = refl
  negative n m f (merid x i) j = suspFun (fst f) (invSphere'≡ (merid x i) j)

module Vertical (a b k : ℕ) (f : S a →∙ S b) (p : a + k ≡ k + a) (q : b + k ≡ k + b)
  (F : S (a + k) →∙ S (b + k))
  (liftF : PathP (λ i → S (p i) →∙ S (q i)) F (Along.ordinary a b k f)) where
  private module E = G.Edge a b k f p q (suspFun (fst F)) (λ i → suspFun (fst (liftF i)))
  positive = suspFun∙ (suspFun (fst F))
  opposite = suspFun∙ (fst (-Π (suspFun∙ (fst F))))

  private
    abstract
      turn : (g : S (suc (a + k)) →∙ S (suc (b + k))) →
        ((x : typ (S a)) (y : typ (S k)) → fst g (cup (suc a) k x y) ≡ cup (suc b) k (fst f x) y) →
        PathP (λ i → ua (chart a k) i → ua (chart b k) i)
          (J.join→ (idfun _) (fst f)) (suspFun (fst g))
      turn g t = arrow (chart a k) (chart b k) _ _ law
        where
        law : (z : J.join (typ (S k)) (typ (S a))) →
          fst (chart b k) (J.join→ (idfun _) (fst f) z) ≡ suspFun (fst g) (fst (chart a k) z)
        law (J.inl x) = refl
        law (J.inr y) = refl
        law (J.push x y i) j = (loop-natural (1 + (a + k)) (1 + (b + k)) g
          (cup (suc a) k y x) ∙ cong σS (t y x)) (~ j) (~ i)

  abstract
    even : (j : ℕ) → G.twist k a b ≡ j + j →
      PathP (λ i → ua (chart a k) i → ua (chart b k) i)
        (J.join→ (idfun _) (fst f)) (fst positive)
    even j t = turn (suspFun∙ (fst F)) λ x y → E.first x y
      ∙ cong (λ n → -S^ n (cup (suc b) k (fst f x) y)) t ∙ -S^·2 j _

    odd : (j : ℕ) → G.twist k a b ≡ suc (j + j) →
      PathP (λ i → ua (chart a k) i → ua (chart b k) i)
        (J.join→ (idfun _) (fst f)) (fst opposite)
    odd j t = turn (-Π (suspFun∙ (fst F))) λ x y → negative (a + k) (b + k) F _
      ∙ cong invSphere (E.first x y ∙ cong (λ n → -S^ n (cup (suc b) k (fst f x) y)) t
        ∙ cong invSphere (-S^·2 j _)) ∙ Cubical.HITs.Sn.invSphere² (2 + (b + k)) _
open import TodaRow using (Row)
import JoinRow
open import TrackDifference using (_∼_)

module Cubic (s : S 15 →∙ S 8) where
  module A = Vertical 15 8 5 s refl refl (Along.ordinary 15 8 5 s) refl
  module B = Vertical 15 8 8 s refl refl (Along.ordinary 15 8 8 s) refl
  module C = Vertical 15 8 11 s refl refl (Along.ordinary 15 8 11 s) refl

  module At (d : S 5 →∙ S 5) (f : S 8 →∙ S 5) (g : S 11 →∙ S 8) (e : S 11 →∙ S 11) where
    abstract
      obtain : (t : (fst d ∘ fst f) ∼ (λ _ → north)) (u : (fst f ∘ fst g) ∼ (λ _ → north))
        (v : (fst g ∘ fst e) ∼ (λ _ → north)) →
        Row (fst (up 5 5 8 d)) (fst (up 8 5 8 f)) (fst (up 11 8 8 g)) (fst (up 11 11 8 e))
            (fst (up 5 5 15 d)) (fst (up 8 5 15 f)) (fst (up 11 8 15 g)) (fst (up 11 11 15 e))
            (fst A.positive) (fst A.positive) (fst B.opposite) (fst C.positive) (fst C.positive)
      obtain t u v = transport (λ i → Row
        (horizontal 5 5 8 d i) (horizontal 8 5 8 f i) (horizontal 11 8 8 g i) (horizontal 11 11 8 e i)
        (horizontal 5 5 15 d i) (horizontal 8 5 15 f i) (horizontal 11 8 15 g i) (horizontal 11 11 15 e i)
        (A.even 75 refl i) (A.even 75 refl i) (B.odd 112 refl i) (C.even 150 refl i) (C.even 150 refl i))
        (JoinRow.With.raw north north (fst d) (fst f) (fst g) (fst e) t u v 9 16 (fst s))
