{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddSquareTrack where

-- Retain the actual interchange homotopy before passing to π.
-- One further suspension turns the free homotopy into a based one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊; invSphere; σS; σ-invSphere)
open import Cubical.HITs.Sn.Multiplication using (-S^; -S^-comp; -S^²; -S^·2)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFun∙; suspFunComp)
open import Cubical.Homotopy.Group.Base using (-Π; ∙Π; ∙Π-rCancel; 1Π)
open import SuspensionComposition using (S; module Along)
open import SuspensionCup using (cup; natural; ext)
open import GradedInterchange using (module Edge; twist; crossings)

private
  D : ℕ → Type₀
  D n = S₊ (suc (suc n))

  suspend : (a b k : ℕ) → S a →∙ S b → D (k + a) → D (k + b)
  suspend a b k f = fst (Along.ordinary a b (suc k) f)

  abstract
    signs : (a b : ℕ) (f : S₊ (suc a) → S₊ (suc b)) (n : ℕ) (x : D a) →
      suspFun f (-S^ n x) ≡ -S^ n (suspFun f x)
    signs a b f zero x = refl
    signs a b f (suc n) x = flip (-S^ n x) ∙ cong invSphere (signs a b f n x)
      where
      flip : (z : D a) → suspFun f (invSphere z) ≡ invSphere (suspFun f z)
      flip north = refl
      flip south = refl
      flip (merid w i) = refl

    move : (n : ℕ) → suspFun (invSphere {suc (suc n)}) ≡ invSphere
    move n = collapse ∙ funExt reverse ∙ funExt Cubical.HITs.Sn.invSphere'≡
      where
      normalize : D (suc n) → D (suc n)
      normalize north = north
      normalize south = north
      normalize (merid x i) = σS (invSphere x) i
      collapse : suspFun (invSphere {suc (suc n)}) ≡ normalize
      collapse t north = north
      collapse t south = merid north (~ t)
      collapse t (merid x i) = compPath-filler (merid (invSphere x)) (sym (merid north)) t i
      reverse : (z : D (suc n)) → normalize z ≡ Cubical.HITs.Sn.invSphere' z
      reverse north = refl
      reverse south = refl
      reverse (merid x i) j = σ-invSphere (suc n) x j i

abstract
  negate : (a b : ℕ) (f : D a → D b) (p : f north ≡ north) →
    suspFun∙ (invSphere ∘ f) ≡ -Π (suspFun∙ f)
  negate a b f p i = (step i , refl)
    where
    step : suspFun (invSphere ∘ f) ≡ fst (-Π (suspFun∙ f))
    step t north = north
    step t south = merid north (~ t)
    step t (merid x i) = path t i
      where
      path : PathP (λ t → Path (D (suc b)) north (merid north (~ t))) (merid (invSphere (f x)))
        (λ j → fst (-Π (suspFun∙ f)) (merid x j))
      path = (λ r → compPath-filler (merid (invSphere (f x))) (sym (merid north)) r)
        ▷ (σ-invSphere (suc b) (f x) ∙ cong sym
        (cong (λ z → merid (f x) ∙ sym (merid z)) (sym p)
           ∙ sym (cong-∙ (suspFun f) (merid x) (sym (merid north)))))

  compose : {A B C : Type₀} (f : B → C) (g : A → B) →
    suspFun∙ (f ∘ g) ≡ suspFun∙ f ∘∙ suspFun∙ g
  compose f g i = suspFunComp f g i , rUnit refl i

module Square (a b : ℕ) (f : S a →∙ S b) (q : b + a ≡ a + b)
  (F : D (a + a) → D (b + a)) (H : D (a + b) → D (b + b))
  (liftF : PathP (λ i → D (a + a) → D (q i)) F (suspend a b a f))
  (liftH : PathP (λ i → D (q (~ i)) → D (b + b)) H (suspend a b b f)) where
  private
    module Top = Edge a b a f refl q F liftF
    module Bottom = Edge a b b f (sym q) refl H liftH
    i = twist a a b
    j = twist b a b

  x = suspend a b b f ∘ F
  y = H ∘ suspend a b a f
  private
    abstract
      compare : (u v : S₊ (suc a)) →
        x (cup (suc a) a u v) ≡ -S^ (crossings a b a b) (y (cup (suc a) a u v))
      compare u v = cong (suspend a b b f) (Top.first u v)
        ∙ signs (b + a) (b + b) (fst (Along.ordinary a b b f)) i (cup (suc b) a (fst f u) v)
        ∙ cong (-S^ {suc (suc (b + b))} i)
          (natural a b f (suc b) (fst f u) v ∙ sym (-S^² j z)
          ∙ cong (-S^ {suc (suc (b + b))} j)
            (sym (Bottom.first u (fst f v)) ∙ cong H (sym (natural a b f (suc a) u v))))
        ∙ -S^-comp i j (y (cup (suc a) a u v))
        where
        z : D (b + b)
        z = cup (suc b) b (fst f u) (fst f v)

  abstract
    odd : (k : ℕ) → crossings a b a b ≡ suc (k + k) → x ≡ y →
      suspFun x ≡ invSphere ∘ suspFun x
    odd k e r = ext a a (suc (b + b)) x (invSphere ∘ y) (λ u v → compare u v
        ∙ cong (λ n → -S^ n (y (cup (suc a) a u v))) e ∙ cong invSphere (-S^·2 k _))
      ∙ suspFunComp invSphere y
      ∙ cong (_∘ suspFun y) (move (b + b))
      ∙ cong (λ z → invSphere ∘ suspFun z) (sym r)

    negative : (k : ℕ) → crossings a b a b ≡ suc (k + k) → x ≡ y →
      suspFun∙ (suspFun x) ≡ -Π (suspFun∙ (suspFun x))
    negative k e r = cong suspFun∙ (odd k e r)
      ∙ negate (suc (a + a)) (suc (b + b)) (suspFun x) refl

    double : (k : ℕ) → crossings a b a b ≡ suc (k + k) → x ≡ y →
      (v : S (suc (suc (suc (a + a)))) →∙ S (suc (suc (suc (b + b))))) →
      suspFun∙ (suspFun x) ≡ v → ∙Π v v ≡ 1Π
    double k e r v u = cong (∙Π v) (sym u ∙ negative k e r ∙ cong -Π u)
      ∙ ∙Π-rCancel v
