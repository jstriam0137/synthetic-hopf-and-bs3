{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesSwapDifference where

-- The change under one commutator is twice the mixed difference
-- of a map to a commutative loop space, in odd sphere dimension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using
  (isHomogeneousPath; →∙Homogeneous≡; →∙HomogeneousPathP)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; IdR⌣S; IdL⌣S)
import Cubical.HITs.James.Base as J
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Sn using (invSphere)
open import Cubical.HITs.Sn.Multiplication using (-S^; comm⌣S; -S^·2)
open import Cubical.Data.Nat using (isSetℕ; +-comm)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import ModTwoSphereSwap using (module Invert)
import JamesCommutator
import JamesDifference
import ReducedCupFactors

module On (l : ℕ) (Z : Pointed₀) where
  open JamesCommutator.On l
  open JamesDifference.On X Z using (diff; Y)
  private module R = ReducedCupFactors.For (pt Z)

  abstract
    diagonal : (x : A) → x ⌣S x ≡ pt B
    diagonal north = refl
    diagonal south = refl
    diagonal (merid a i) k = (cong₂Funct (_⌣S_ {n = d} {m = d})
      (merid a) (merid a) ∙ sym (rUnit (λ j → merid a j ⌣S north))
      ∙ (λ t j → IdL⌣S {n = d} {m = d} (merid a j) t)) k i

    shift : (h : A → W → Y) → ((w : W) → h o w ≡ refl) →
      (x : A) (w : W) → h x w ≡ h x (x J.∷ w)
    shift h ε x w = lUnit (h x w) ∙ cong (_∙ h x w)
      (sym (snd P o o ∙ L₀ o) ∙ cong (fst P) (sym (diagonal x)) ∙ snd P x x)
      ∙ compPathr-cancel (h x w) (h x (x J.∷ w))
      where
      m : A → A → Y
      m = λ (a b : A) → h a (b J.∷ w) ∙ sym (h a w)
      L₀ : (b : A) → m o b ≡ refl
      L₀ b = cong₂ _∙_ (ε (b J.∷ w)) (cong sym (ε w)) ∙ rCancel refl
      P : Σ[ g ∈ (typ B → Y) ] ((a b : A) → g (a ⌣S b) ≡ m a b)
      P = R.factor d d m L₀ (λ a → cong (_∙ sym (h a w)) (sym (cong (h a) (J.unit w))) ∙ rCancel _)

    negate : (k : ℕ) (odd : d · d ≡ suc (k + k)) (u v : A) → v ⌣S u ≡ invSphere (u ⌣S v)
    negate k odd u v = comm⌣S v u
      ∙ cong (λ p → subst S₊ p (-S^ (d · d) (u ⌣S v)))
          (isSetℕ (d + d) (d + d) (+-comm d d) refl) ∙ transportRefl _
      ∙ cong (λ m → -S^ m (u ⌣S v)) odd ∙ cong invSphere (-S^·2 k (u ⌣S v))

  module For (f : W → Y) (w : W) where
    m : A → A → Y
    m x y = fst (diff f (y J.∷ w)) x ∙ sym (fst (diff f w) x)
    K : typ B → W → Y
    K z v = f (act z v) ∙ sym (f v)
    abstract
      trivial : (v : W) → K (pt B) v ≡ refl
      trivial v = cong (λ u → f u ∙ sym (f v)) (base v) ∙ rCancel _

      slide : (x y : A) → K (x ⌣S y) w ≡ f (x J.∷ (y J.∷ w)) ∙ sym (f (y J.∷ (x J.∷ w)))
      slide x y = shift (λ a → K (a ⌣S y)) trivial x w
        ∙ shift (λ b → K (x ⌣S b)) (λ v → cong (λ z → K z v) (IdL⌣S {n = d} {m = d} x) ∙ trivial v) y (x J.∷ w)
        ∙ cong (λ u → f u ∙ sym (f (y J.∷ (x J.∷ w)))) (interchange x y w)

      skew : (k : ℕ) → d · d ≡ suc (k + k) → (x y : A) → m y x ≡ sym (m x y)
      skew k odd x y = sym (snd P y x) ∙ cong (fst P) (negate k odd x y)
        ∙ Invert.reflects (suc (l + d)) Z (fst P) (snd P o o ∙ left o) (x ⌣S y)
        ∙ cong sym (snd P x y)
        where
        left : (b : A) → m o b ≡ refl
        left b = cong₂ _∙_ (snd (diff f (b J.∷ w))) (cong sym (snd (diff f w))) ∙ rCancel refl
        P : Σ[ g ∈ (typ B → Y) ] ((a b : A) → g (a ⌣S b) ≡ m a b)
        P = R.factor d d m left (λ a → cong (λ v → fst (diff f v) a ∙ sym (fst (diff f w) a))
          (sym (J.unit w)) ∙ rCancel _)

    module Abelian (comm : (a b : Y) → a ∙ b ≡ b ∙ a) where
      private
        aux : Y → Y → Y → Y
        aux c v t = sym v ∙ t ∙ sym c

        abstract
          write : (a c v t : Y) → (a ∙ sym v) ∙ sym (c ∙ sym t) ≡ a ∙ aux c v t
          write a c v t = cong ((a ∙ sym v) ∙_) (symDistr c (sym t))
            ∙ sym (assoc a (sym v) (t ∙ sym c))
          swap : (c v t : Y) → aux c v t ≡ aux v c t
          swap c v t = comm (sym v) (t ∙ sym c) ∙ cong (_∙ sym v) (comm t (sym c))
            ∙ sym (assoc (sym c) t (sym v))
          drop : (a b r : Y) → (a ∙ r) ∙ sym (b ∙ r) ≡ a ∙ sym b
          drop a b r = cong ((a ∙ r) ∙_) (symDistr b r)
            ∙ assoc (a ∙ r) (sym r) (sym b)
            ∙ cong (_∙ sym b) (compPathr-cancel (sym r) a)
          diff₂ : (a b c v t : Y) → a ∙ sym b ≡
            ((a ∙ sym v) ∙ sym (c ∙ sym t)) ∙ sym ((b ∙ sym c) ∙ sym (v ∙ sym t))
          diff₂ a b c v t = sym (cong₂ (λ (i j : Y) → i ∙ sym j)
            (write a c v t) (write b v c t ∙ cong (b ∙_) (swap v c t)) ∙ drop a b (aux c v t))

      abstract
        change : (k : ℕ) → d · d ≡ suc (k + k) → (x y : A) → K (x ⌣S y) w ≡ m x y ∙ m x y
        change k odd x y = slide x y ∙ diff₂ _ _ (f (x J.∷ w)) (f (y J.∷ w)) (f w)
          ∙ cong (λ z → m x y ∙ sym z) (skew k odd x y)

odd-square : (r : ℕ) → let d = 3 + r · 2
                           i = 4 + 6 · r + 2 · (r · r)
                       in d · d ≡ suc (i + i)
odd-square r = solveℕ!
