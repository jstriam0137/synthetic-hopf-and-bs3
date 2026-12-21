{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalNull where

-- The difference of two nullhomotopies acquires one minus sign
-- under suspension. The square calculation follows TodaSuspension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (flipSquare≡cong-sym)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (-Π; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)

-- The boundary of a meridian need not be constant. Contract it
-- before transposing the square.
private
  module SquareAt {Y : Type₀} (x : Y) where
    left : {y : Y} (r : x ≡ y) → r ≡ r → I → x ≡ x
    left r p t = sym (λ i → r (t ∧ ~ i)) ∙ (λ i → p i t) ∙ (λ i → r (t ∧ ~ i))

    right : {y : Y} (r : x ≡ y) → r ≡ r → I → x ≡ x
    right r p t = sym (p t ∙ sym r)

    base : (z : x ≡ x) → refl ∙ z ∙ refl ≡ z
    base z = sym (lUnit (z ∙ refl)) ∙ sym (rUnit z)

    corner : refl ∙ refl ∙ refl ≡ sym (refl {x = x} ∙ refl)
    corner = base refl ∙ refl ∙ cong sym (rUnit refl)

    start end : {y : Y} (r : x ≡ y) → Type₀
    start r = left r refl i0 ≡ right r refl i0
    end r = left r refl i1 ≡ right r refl i1
    a : {y : Y} (r : x ≡ y) → start r
    a = J (λ y r → start r) corner
    b : {y : Y} (r : x ≡ y) → end r
    b = J (λ y r → end r) corner

    abstract
      transpose : {y : Y} (r : x ≡ y) (p : r ≡ r) →
        PathP (λ t → left r p t ≡ right r p t) (a r) (b r)
      transpose = J (λ y r → (p : r ≡ r) →
        PathP (λ t → left r p t ≡ right r p t) (a r) (b r)) at-refl
        where
        at-refl : (p : refl {x = x} ≡ refl) →
          PathP (λ t → left refl p t ≡ right refl p t) (a refl) (b refl)
        at-refl p = subst2 (PathP (λ t → left refl p t ≡ right refl p t))
          (sym (JRefl (λ y r → start r) corner))
          (sym (JRefl (λ y r → end r) corner)) sq
          where
          sq : PathP (λ t → left refl p t ≡ right refl p t) corner corner
          sq t = base (λ i → p i t) ∙ (λ i → flipSquare≡cong-sym p i t) ∙ cong sym (rUnit (p t))

  module Ends {X Y : Pointed₀} (f : X →∙ Y) where
    join : (t : Susp (typ X)) → suspFun (λ _ → pt Y) t ≡ north
    join north = refl
    join south = sym (merid (pt Y))
    join (merid z t) i = merid (pt Y) (t ∧ ~ i)

    cone : suspFun∙ (λ (_ : typ X) → pt Y) ≡ const∙ (Susp∙ (typ X)) (Susp∙ (typ Y))
    cone = ΣPathP (funExt join , refl)

  expand : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) →
    suspFun∙ (fst f) ∘∙ suspFun∙ (fst g) ≡ suspFun∙ (fst (f ∘∙ g))
  expand f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) ,
    sym (rUnit refl))

lift : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) (p : f ∘∙ g ≡ const∙ X Z) →
  suspFun∙ (fst f) ∘∙ suspFun∙ (fst g) ≡ const∙ (Susp∙ (typ X)) (Susp∙ (typ Z))
lift f g p = expand f g ∙ cong (λ u → suspFun∙ (fst u)) p ∙ Ends.cone (f ∘∙ g)

private
  cancel : {X : Type₀} {a b d : X} (s : a ≡ b) (p q : b ≡ d) →
    sym (s ∙ p) ∙ s ∙ q ≡ sym p ∙ q
  cancel s p q = cong (_∙ s ∙ q) (symDistr s p) ∙ sym (assoc _ _ _)
    ∙ cong (sym p ∙_) (assoc _ _ _ ∙ cong (_∙ q) (lCancel s) ∙ sym (lUnit q))

  compare : {X Y : Type₀} {b c : X} {a d : Y} (F : X → Y) (s : a ≡ F b)
    (t : F c ≡ d) (p q : b ≡ c) →
    sym (s ∙ cong F p ∙ t) ∙ s ∙ cong F q ∙ t ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
  compare F s t p q = cancel s _ _
    ∙ cong (_∙ cong F q ∙ t) (symDistr (cong F p) t) ∙ sym (assoc _ _ _)
    ∙ cong (sym t ∙_) (assoc _ _ _ ∙ cong (_∙ t) (sym (cong-∙ F (sym p) q)))

open import HigherStems.TodaNullVariation using (module Adjunct)
module Pair {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (g : S₊∙ (suc n) →∙ Y)
  (p q : f ∘∙ g ≡ const∙ _ _) where
  private
    X = S₊∙ (suc n)
    module A = Adjunct X Z
    module B = Adjunct (Susp∙ (typ X)) (Susp∙ (typ Z))
    module S = SquareAt (north {A = typ Z})
    r = merid (pt Z)
    P = sym p ∙ q
    Q = sym (lift f g p) ∙ lift f g q
    V = suspMap (suc n) (A.map P)
    F : (X →∙ Z) → Susp∙ (typ X) →∙ Susp∙ (typ Z)
    F u = suspFun∙ (fst u)
    t = Ends.cone (f ∘∙ g)
    L : Susp (typ X) → north {A = typ Z} ≡ north
    L north = S.left r refl i0
    L south = S.left r refl i1
    L (merid x j) = S.left r (cong merid (λ i → fst (P i) x)) j
    abstract
      loop : (x : Susp (typ X)) → (λ i → fst (Q i) x) ≡ L x
      loop x = cong ev (compare F (expand f g) t p q)
        ∙ cong-∙ eval (sym t) (cong F P ∙ t)
        ∙ cong (cong eval (sym t) ∙_) (cong-∙ eval (cong F P) t)
        ∙ finish x
        where
        eval : (Susp∙ (typ X) →∙ Susp∙ (typ Z)) → Susp (typ Z)
        eval z = fst z x
        ev : (const∙ (Susp∙ (typ X)) (Susp∙ (typ Z)) ≡ const∙ _ _) → north {A = typ Z} ≡ north
        ev z = cong eval z
        finish : (y : Susp (typ X)) →
          sym (Ends.join (f ∘∙ g) y) ∙ (λ i → suspFun (fst (P i)) y) ∙ Ends.join (f ∘∙ g) y ≡ L y
        finish north = refl
        finish south = refl
        finish (merid a i) = refl

      transpose : (x : Susp (typ X)) → L x ≡ sym (cong (fst V) (merid x))
      transpose north = S.a r
      transpose south = S.b r
      transpose (merid x j) = S.transpose r (cong merid (λ i → fst (P i) x)) j

  abstract
    difference : B.map Q ≡ -Π V
    difference = ΣPathP (funExt eq , refl)
      where
      adjust : (x : S₊ (suc (suc n))) →
        sym (cong (fst V) (merid x)) ≡ sym (cong (fst V) (merid x ∙ sym (merid north)))
      adjust x = cong sym (rUnit _ ∙ cong (cong (fst V) (merid x) ∙_) (sym (cong sym (rCancel r)))
        ∙ sym (cong-∙ (fst V) (merid x) (sym (merid north))))
      eq : (x : S₊ (suc (suc (suc n)))) → fst (B.map Q) x ≡ fst (-Π V) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = (loop x ∙ transpose x ∙ adjust x) j i
