{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaMatrixSuspension where

-- Suspending all three maps moves the new suspension coordinate
-- past the meridian of the Toda representative. This reverses sign.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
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
open import Cubical.Algebra.Group.Base using (GroupStr)
import TodaMatrix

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

  abstract
    lift-at : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) (p : f ∘∙ g ≡ const∙ X Z)
      (s : Susp (typ X)) → (λ i → fst (lift f g p i) s) ≡
      (λ i → fst (expand f g i) s) ∙ (λ i → suspFun (fst (p i)) s) ∙ Ends.join (f ∘∙ g) s
    lift-at {X} {Y} {Z} f g p s = cong-∙ eval (expand f g) (q ∙ r)
      ∙ cong (cong eval (expand f g) ∙_) (cong-∙ eval q r)
      where
      eval : (Susp∙ (typ X) →∙ Susp∙ (typ Z)) → Susp (typ Z)
      eval u = fst u s
      q : suspFun∙ (fst (f ∘∙ g)) ≡ suspFun∙ (λ (_ : typ X) → pt Z)
      q = cong (λ u → suspFun∙ (fst u)) p
      r : suspFun∙ (λ (_ : typ X) → pt Z) ≡ const∙ (Susp∙ (typ X)) (Susp∙ (typ Z))
      r = Ends.cone (f ∘∙ g)

    algebra : {Z : Type₀} {a b d x : Z} (z : d ≡ x)
      (p : a ≡ d) (q : a ≡ b) (s : b ≡ d) (u : a ≡ d) (v : d ≡ d) →
      u ≡ q ∙ s → v ≡ sym p ∙ u →
      sym (p ∙ z) ∙ q ∙ s ∙ z ≡ sym z ∙ v ∙ z
    algebra z p q s u v j t =
      cong (sym (p ∙ z) ∙_) (assoc _ _ _ ∙ cong (_∙ z) (sym j))
      ∙ cong (_∙ (u ∙ z)) (symDistr p z)
      ∙ sym (assoc _ _ _)
      ∙ cong (sym z ∙_) (assoc _ _ _ ∙ cong (_∙ z) (sym t))

  normalize : {U Z : Type₀} {x : Z} (k : U → Z)
    {a b d : U} (z : k d ≡ x) (p : a ≡ d) (q : a ≡ b) (s : b ≡ d) →
    sym (cong k p ∙ z) ∙ cong k q ∙ cong k s ∙ z ≡ sym z ∙ cong k (sym p ∙ q ∙ s) ∙ z
  normalize k z p q s =
    algebra z (cong k p) (cong k q) (cong k s) (cong k (q ∙ s))
      (cong k (sym p ∙ q ∙ s)) (cong-∙ k q s) (cong-∙ k (sym p) (q ∙ s))

module For {A B C D X : Pointed₀} (d : B →∙ A)
  (f : C →∙ B) (g : D →∙ B) (b : X →∙ C) (c : X →∙ D) where
  module Before = TodaMatrix.Pair d f g b c
  module After = TodaMatrix.Pair (suspFun∙ (fst d)) (suspFun∙ (fst f))
    (suspFun∙ (fst g)) (suspFun∙ (fst b)) (suspFun∙ (fst c))

  module With (p : Before.Left) (q : Before.Right) (t : Before.Match) where
    u : After.Match
    u = expand f b ∙ cong (λ z → suspFun∙ (fst z)) t ∙ sym (expand g c)
    up = After.representative (lift d f p) (lift d g q) u
    down = Before.representative p q t
    private
      Y = Susp (typ A)
      r = merid (pt A)
      module S = SquareAt (north {A = typ A})

      L R : Susp (typ X) → north {A = typ A} ≡ north
      L north = S.left r refl i0
      L south = S.left r refl i1
      L (merid a j) = S.left r (cong merid (Before.loop p q t a)) j
      R x = sym (merid (fst down x) ∙ sym r)

      P : (a : typ X) → fst d (fst f (fst b a)) ≡ pt A
      P = λ a i → fst (p i) (fst b a)
      Q : (a : typ X) → fst d (fst g (fst c a)) ≡ pt A
      Q = λ a i → fst (q i) (fst c a)
      T₀ : (a : typ X) → fst d (fst f (fst b a)) ≡ fst d (fst g (fst c a))

      T₀ = λ a i → fst d (fst (t i) a)

      abstract
        image : (s : Susp (typ X)) → (λ i → fst (u i) s) ≡
          (λ i → fst (expand f b i) s) ∙ (λ i → suspFun (fst (t i)) s) ∙
          (λ i → fst (expand g c (~ i)) s)
        image s = cong-∙ ev (expand f b) (v ∙ sym (expand g c))
          ∙ cong (cong ev (expand f b) ∙_) (cong-∙ ev v (sym (expand g c)))
          where
          ev : (Susp∙ (typ X) →∙ Susp∙ (typ B)) → Susp (typ B)
          ev a = fst a s
          v : suspFun∙ (fst (f ∘∙ b)) ≡ suspFun∙ (fst (g ∘∙ c))
          v = cong (λ z → suspFun∙ (fst z)) t

        first : (x : Susp (typ X)) → After.loop (lift d f p) (lift d g q) u x ≡ L x
        first north =
          cong₂ _∙_ (cong sym (lift-at d f p north ∙ sym (lUnit _)))
            (cong₂ _∙_
              (cong (cong (suspFun (fst d))) (image north ∙ sym (lUnit _) ∙ sym (rUnit _)))
              (lift-at d g q north ∙ sym (lUnit _)))
          ∙ normalize {Z = Y} (λ _ → north) refl (P (pt X)) (T₀ (pt X)) (Q (pt X))
        first south =
          cong₂ _∙_ (cong sym (lift-at d f p south ∙ sym (lUnit _)))
            (cong₂ _∙_
              (cong (cong (suspFun (fst d))) (image south ∙ sym (lUnit _) ∙ sym (rUnit _)))
              (lift-at d g q south ∙ sym (lUnit _)))
          ∙ normalize {Z = Y} (λ _ → south) (sym r) (P (pt X)) (T₀ (pt X)) (Q (pt X))
        first (merid a j) =
          cong₂ _∙_ (cong sym (lift-at d f p (merid (fst b a) j) ∙ sym (lUnit _)))
            (cong₂ _∙_
              (cong (cong (suspFun (fst d))) (image (merid a j) ∙ sym (lUnit _) ∙ sym (rUnit _)))
              (lift-at d g q (merid (fst c a) j) ∙ sym (lUnit _)))
          ∙ normalize (λ y → merid y j) (λ i → r (j ∧ ~ i)) (P a) (T₀ a) (Q a)

        second : (x : Susp (typ X)) → L x ≡ R x
        second north = S.a r
        second south = S.b r
        second (merid a j) = S.transpose r (cong merid (Before.loop p q t a)) j

    abstract
      reversed : (x : Susp (typ X)) → After.loop (lift d f p) (lift d g q) u x ≡ R x
      reversed x = first x ∙ second x

module OnSphere {n : ℕ} {A B C D : Pointed₀} (d : B →∙ A) (f : C →∙ B) (g : D →∙ B)
  (b : S₊∙ (suc n) →∙ C) (c : S₊∙ (suc n) →∙ D) where
  open For d f g b c

  E = suspMapπ'Hom {A = A} (suc n)
  module G = GroupStr (snd (π'Gr (suc (suc n)) (Susp∙ (typ A))))

  private
    V : Before.Left → Before.Right → Before.Match → S₊∙ (suc (suc (suc n))) →∙ Susp∙ (typ A)
    V p q t = suspMap (suc n) (With.down p q t)

  abstract
    representative : (p : Before.Left) (q : Before.Right) (t : Before.Match) →
      With.up p q t ≡ -Π (suspMap (suc n) (With.down p q t))
    representative p q t = ΣPathP (funExt eq , refl)
      where
      adjust : (x : S₊ (suc (suc n))) →
        sym (cong (fst (V p q t)) (merid x)) ≡
          sym (cong (fst (V p q t)) (merid x ∙ sym (merid north)))
      adjust x = cong sym (rUnit _ ∙ cong (cong (fst (V p q t)) (merid x) ∙_) (sym (cong sym (rCancel (merid (pt A)))))
        ∙ sym (cong-∙ (fst (V p q t)) (merid x) (sym (merid north))))
      eq : (x : S₊ (suc (suc (suc n)))) → fst (With.up p q t) x ≡ fst (-Π (V p q t)) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = (With.reversed p q t x ∙ adjust x) j i

    member : (x : Before.Classes) → Before.Member x → After.Member (G.inv (fst E x))
    member x = T.map λ { (p , q , t , e) → lift d f p , lift d g q , With.u p q t ,
      cong ∣_∣₂ (representative p q t) ∙ cong (λ z → G.inv (fst E z)) e }
