{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionCup where

-- Coordinates for iterated suspension which are natural in the
-- second variable. Comparing the two orders retains the actual sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-comm; isSetℕ)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Sn using (S₊; ptSn; σS)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_; -S^; comm⌣S)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
open import Cubical.Foundations.Equiv using (isEquiv; secEq; invEq; _≃_)
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere; IsoSphereJoin)
import Cubical.HITs.Join as J
open import SuspensionComposition using (S; module Along)

-- Write the dimension as 1 + (n + m), so iterating the suspension
-- homomorphism in n computes without transports.
cup : (n m : ℕ) → S₊ n → S₊ (suc m) → S₊ (suc (n + m))
cup zero m false y = y
cup zero m true y = ptSn (suc m)
cup (suc zero) m base y = north
cup (suc zero) m (loop i) y = σS y i
cup (suc (suc n)) m north y = north
cup (suc (suc n)) m south y = north
cup (suc (suc n)) m (merid x i) y = σS (cup (suc n) m x y) i

shift : (n m : ℕ) → n + suc m ≡ suc (n + m)
shift zero m = refl
shift (suc n) m = cong suc (shift n m)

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

abstract
  loop-natural : (a b : ℕ) (f : S a →∙ S b) (x : S₊ (suc a)) →
    cong (suspFun (fst f)) (σS x) ≡ σS (fst f x)
  loop-natural a b f x = cong-∙ (suspFun (fst f)) (merid x) (sym (merid (ptSn (suc a))))
    ∙ cong (λ z → merid (fst f x) ∙ sym (merid z)) (snd f)

  natural : (a b : ℕ) (f : S a →∙ S b) (n : ℕ) (x : S₊ n) (y : S₊ (suc a)) →
    fst (Along.ordinary a b n f) (cup n a x y) ≡ cup n b x (fst f y)
  natural a b f zero true y = snd f
  natural a b f zero false y = refl
  natural a b f (suc zero) base y = refl
  natural a b f (suc zero) (loop i) y j = loop-natural a b f y j i
  natural a b f (suc (suc n)) north y = refl
  natural a b f (suc (suc n)) south y = refl
  natural a b f (suc (suc n)) (merid x i) y j =
    (loop-natural (suc n + a) (suc n + b) (Along.ordinary a b (suc n) f) (cup (suc n) a x y)
      ∙ cong σS (natural a b f (suc n) x y)) j i

private
  walk : {i j u v : ℕ} (p : i ≡ u) (q : j ≡ v) (r : j ≡ i) (s : u ≡ v)
    {x : S₊ i} {y : S₊ j} {a : S₊ u} {b : S₊ v} →
    PathP (λ t → S₊ (p t)) x a → PathP (λ t → S₊ (q t)) y b →
    x ≡ subst S₊ r y → PathP (λ t → S₊ (s t)) a b
  walk {u = u} {v} p q r s {a = a} {b} l h t =
    subst (λ z → PathP (λ i → S₊ (z i)) a b)
      (isSetℕ u v (sym p ∙ (sym r ∙ q)) s)
      (compPathP' {B = S₊} {p = sym p} {q = sym r ∙ q} (λ i → l (~ i))
        (compPathP' {B = S₊} {p = sym r} {q = q}
          (λ i → toPathP {A = λ j → S₊ (r j)} (sym t) (~ i)) h))

abstract
  swap : (a b : ℕ) (p : a + b ≡ b + a) (x : S₊ (suc a)) (y : S₊ (suc b)) →
    PathP (λ i → S₊ (suc (suc (p i)))) (cup (suc a) b x y)
      (-S^ (suc b · suc a) (cup (suc b) a y x))
  swap a b p x y = walk (shift (suc a) b) (shift (suc b) a) (+-comm (suc b) (suc a))
    (cong (λ i → suc (suc i)) p) (compare (suc a) b x y)
    (λ i → -S^ (suc b · suc a) (compare (suc b) a y x i)) (comm⌣S x y)

private
  domain : ℕ → ℕ → Type₀
  domain a b = J.join (S₊ (suc a)) (S₊ (suc b))

  chart : (a b : ℕ) → domain a b → S₊ (suc (suc (suc (a + b))))
  chart a b (J.inl x) = north
  chart a b (J.inr y) = north
  chart a b (J.push x y i) = σS (cup (suc a) b x y) i

  coordinates : (a b : ℕ) → PathP (λ i → domain a b → S₊ (suc (shift (suc a) b i)))
    (join→Sphere (suc a) (suc b)) (chart a b)
  coordinates a b i x = along x i
    where
    along : (z : domain a b) → PathP (λ j → S₊ (suc (shift (suc a) b j)))
      (join→Sphere (suc a) (suc b) z) (chart a b z)
    along (J.inl x) j = north
    along (J.inr y) j = north
    along (J.push x y j) k = σS (compare (suc a) b x y k) j

  start : (a b : ℕ) → cup (suc a) b (ptSn (suc a)) (ptSn (suc b)) ≡ north
  start zero b = refl
  start (suc a) b = refl

  abstract
    equiv : (a b : ℕ) → isEquiv (chart a b)
    equiv a b = transport (λ i → isEquiv (coordinates a b i))
      (isoToIsEquiv (IsoSphereJoin (suc a) (suc b)))

-- Equality on these labels suffices after one ordinary suspension.
abstract
  ext : (a b n : ℕ) (f g : S₊ (suc (suc (a + b))) → S₊ (suc n)) →
    ((x : S₊ (suc a)) (y : S₊ (suc b)) → f (cup (suc a) b x y) ≡ g (cup (suc a) b x y)) →
    suspFun f ≡ suspFun g
  ext a b n f g t = funExt λ z → cong (suspFun f) (sym (secEq e z))
    ∙ same (invEq e z) ∙ cong (suspFun g) (secEq e z)
    where
    e : domain a b ≃ S₊ (suc (suc (suc (a + b))))
    e = chart a b , equiv a b
    -- f and g need not be pointed, but their values at the base
    -- agree by t. Record that agreement once, on a single label.
    point : f north ≡ g north
    point = cong f (sym (start a b)) ∙ t (ptSn (suc a)) (ptSn (suc b)) ∙ cong g (start a b)
    same : (z : domain a b) → suspFun f (chart a b z) ≡ suspFun g (chart a b z)
    same (J.inl x) = refl
    same (J.inr y) = refl
    same (J.push x y i) j = (cong-∙ (suspFun f) (merid (cup (suc a) b x y)) (sym (merid north))
      ∙ cong₂ (λ u v → merid u ∙ sym (merid v)) (t x y) point
      ∙ sym (cong-∙ (suspFun g) (merid (cup (suc a) b x y)) (sym (merid north)))) j i
