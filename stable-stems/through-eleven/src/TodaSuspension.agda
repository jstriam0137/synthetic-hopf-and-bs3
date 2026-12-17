{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaSuspension where

-- Suspending all three maps moves the new suspension coordinate
-- past the meridian of the Toda representative. This reverses sign.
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
open import Cubical.Algebra.Group.Base using (GroupStr)
import HigherStems.Toda as Toda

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

    algebra : {Z : Type₀} {a b d x : Z} (z : d ≡ x) (w : b ≡ x)
      (p : a ≡ d) (q : a ≡ b) (s : b ≡ d) (u : a ≡ d) (v : d ≡ d) →
      w ≡ s ∙ z → u ≡ q ∙ s → v ≡ sym p ∙ u →
      sym (p ∙ z) ∙ q ∙ w ≡ sym z ∙ v ∙ z
    algebra z w p q s u v e j t =
      cong (sym (p ∙ z) ∙_) (cong (q ∙_) e ∙ assoc _ _ _ ∙ cong (_∙ z) (sym j))
      ∙ cong (_∙ (u ∙ z)) (symDistr p z)
      ∙ sym (assoc _ _ _)
      ∙ cong (sym z ∙_) (assoc _ _ _ ∙ cong (_∙ z) (sym t))

  normalize : {U Z : Type₀} {x : Z} (k : U → Z) (c : (w : U) → k w ≡ x)
    {a b d : U} (p : a ≡ d) (q : a ≡ b) (s : b ≡ d) →
    sym (cong k p ∙ c d) ∙ cong k q ∙ c b ≡ sym (c d) ∙ cong k (sym p ∙ q ∙ s) ∙ c d
  normalize {x = x} k c {a} {b} {d} p q s =
    algebra (c d) (c b) (cong k p) (cong k q) (cong k s) (cong k (q ∙ s))
      (cong k (sym p ∙ q ∙ s)) (natural s) (cong-∙ k q s) (cong-∙ k (sym p) (q ∙ s))
    where
    natural : {u v : _} (s : u ≡ v) → c u ≡ cong k s ∙ c v
    natural {u} = J (λ v s → c u ≡ cong k s ∙ c v) (lUnit _)

  abstract
    through : {Y Z : Type₀} {u v w : Y} (F : Y → Z) (P : u ≡ w) (a : u ≡ v) (b : v ≡ w) →
      P ≡ refl ∙ a ∙ b → cong F P ∙ refl ≡ cong F a ∙ cong F b
    through F P a b e = sym (rUnit (cong F P)) ∙ cong (cong F) (e ∙ sym (lUnit _)) ∙ cong-∙ F a b

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module Before = Toda.Bracket f g h
  module After = Toda.Bracket (suspFun∙ (fst f)) (suspFun∙ (fst g)) (suspFun∙ (fst h))

  module With (p : Before.LeftNull) (q : Before.RightNull) where
    up = After.representative (lift f g p) (lift g h q)
    down = Before.representative p q
    private
      Y = Susp (typ D)
      r = merid (pt D)
      module S = SquareAt (north {A = typ D})

      L R : Susp (typ A) → north {A = typ D} ≡ north
      L north = S.left r refl i0
      L south = S.left r refl i1
      L (merid a t) = S.left r (cong merid (Before.loop p q a)) t
      R x = sym (merid (fst down x) ∙ sym r)

      abstract
        first : (x : Susp (typ A)) → After.loop (lift f g p) (lift g h q) x ≡ L x
        first north =
          cong₂ (λ u (v : _ ≡ (north {A = typ D})) → sym u ∙ v)
            (lift-at f g p north ∙ sym (lUnit _))
            (through (suspFun (fst f)) _ refl refl (lift-at g h q north))
          ∙ normalize {Z = Y} (λ _ → north) (λ _ → refl) (λ i → fst (p i) (fst h (pt A)))
            (cong (fst f) (λ i → fst (q i) (pt A))) (snd f)
        first south =
          cong₂ (λ u (v : _ ≡ (north {A = typ D})) → sym u ∙ v)
            (lift-at f g p south ∙ sym (lUnit _))
            (through (suspFun (fst f)) _ refl (sym (merid (pt C))) (lift-at g h q south))
          ∙ normalize {Z = Y} (λ _ → south) (λ d → sym (merid d)) (λ i → fst (p i) (fst h (pt A)))
            (cong (fst f) (λ i → fst (q i) (pt A))) (snd f)
        first (merid a t) =
          cong₂ (λ u (v : _ ≡ (north {A = typ D})) → sym u ∙ v)
            (lift-at f g p (merid (fst h a) t) ∙ sym (lUnit _))
            (through (suspFun (fst f)) _ (λ i → merid (fst (q i) a) t)
              (λ j → merid (pt C) (t ∧ ~ j)) (lift-at g h q (merid a t)))
          ∙ normalize (λ d → merid d t) (λ d i → merid d (t ∧ ~ i)) (λ i → fst (p i) (fst h a))
            (cong (fst f) (λ i → fst (q i) a)) (snd f)

        second : (x : Susp (typ A)) → L x ≡ R x
        second north = S.a r
        second south = S.b r
        second (merid a t) = S.transpose r (cong merid (Before.loop p q a)) t

    abstract
      reversed : (x : Susp (typ A)) → After.loop (lift f g p) (lift g h q) x ≡ R x
      reversed x = first x ∙ second x

module OnSphere {n : ℕ} {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C)
  (h : S₊∙ (suc n) →∙ B) where
  open For f g h

  E = suspMapπ'Hom {A = D} (suc n)
  module G = GroupStr (snd (π'Gr (suc (suc n)) (Susp∙ (typ D))))

  private
    V : Before.LeftNull → Before.RightNull → S₊∙ (suc (suc (suc n))) →∙ Susp∙ (typ D)
    V p q = suspMap (suc n) (With.down p q)

  abstract
    representative : (p : Before.LeftNull) (q : Before.RightNull) →
      With.up p q ≡ -Π (suspMap (suc n) (With.down p q))
    representative p q = ΣPathP (funExt eq , refl)
      where
      adjust : (x : S₊ (suc (suc n))) →
        sym (cong (fst (V p q)) (merid x)) ≡
          sym (cong (fst (V p q)) (merid x ∙ sym (merid north)))
      adjust x = cong sym (rUnit _ ∙ cong (cong (fst (V p q)) (merid x) ∙_) (sym (cong sym (rCancel (merid (pt D)))))
        ∙ sym (cong-∙ (fst (V p q)) (merid x) (sym (merid north))))
      eq : (x : S₊ (suc (suc (suc n)))) → fst (With.up p q) x ≡ fst (-Π (V p q)) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = (With.reversed p q x ∙ adjust x) j i

    member : (x : Before.Classes) → Before.Member x → After.Member (G.inv (fst E x))
    member x = T.map λ { ((p , q) , e) → _ ,
      cong ∣_∣₂ (representative p q) ∙ cong (λ z → G.inv (fst E z)) e }

-- The input squares may be supplied in homotopy classes.
module Between {a b c : ℕ} {D : Pointed₀}
  (f : S₊∙ (suc c) →∙ D) (g : S₊∙ (suc b) →∙ S₊∙ (suc c))
  (h : S₊∙ (suc a) →∙ S₊∙ (suc b)) where
  open OnSphere f g h
  open For f g h

  abstract
    member-at : (F : S₊∙ (suc (suc c)) →∙ Susp∙ (typ D))
      (G : S₊∙ (suc (suc b)) →∙ S₊∙ (suc (suc c)))
      (H : S₊∙ (suc (suc a)) →∙ S₊∙ (suc (suc b))) →
      ∣ suspFun∙ (fst f) ∣₂ ≡ ∣ F ∣₂ → ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ G ∣₂ →
      ∣ suspFun∙ (fst h) ∣₂ ≡ ∣ H ∣₂ →
      (x : Before.Classes) → Before.Member x → Toda.Bracket.Member F G H (G.inv (fst E x))
    member-at F G H p q r x hx =
      T.rec T.squash₁ (λ u → T.rec2 T.squash₁ (λ v w →
        transport (λ i → Toda.Bracket.Member (u i) (v i) (w i) (G.inv (fst E x)))
          (member x hx)) (Iso.fun ST.PathIdTrunc₀Iso q) (Iso.fun ST.PathIdTrunc₀Iso r))
        (Iso.fun ST.PathIdTrunc₀Iso p)
