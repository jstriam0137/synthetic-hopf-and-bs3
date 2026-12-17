{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaThreeWord where

-- For two consecutive suspended maps and zero composites, choose
-- defining systems for the three positions of the degree-three map.
-- The middle representative is then the sum of the outside ones.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙; ·Susp;
  ΩSuspAdjointIso; toΩ→fromSusp; toSusp)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import SuspendedWord using (N; D)
import SuspendedWord
import HigherStems.Toda as Toda

triple : (A : Pointed₀) → Susp∙ (typ A) →∙ Susp∙ (typ A)
triple A = D (pt A) , refl

private
  module Fold (A B : Pointed₀) where
    abstract
      read : (p : typ A → pt B ≡ pt B) (e : p (pt A) ≡ refl) (a : typ A) →
        fst (Ω→ (toΩ→fromSusp {A = A} {B = B} (p , e))) (toSusp A a) ≡ p a
      read p e a = cong (λ u → fst u a) (Iso.ret (ΩSuspAdjointIso {A = A} {B = B}) (p , e))

  module Pinch (A : Pointed₀) where
    S = Susp∙ (typ A)
    u = idfun∙ S
    r = toSusp A
    h : r (pt A) ≡ refl
    h = rCancel (merid (pt A))
    c : r (pt A) ∙ r (pt A) ≡ refl
    c = cong₂ _∙_ h h ∙ sym (rUnit refl)
    v : S →∙ S
    v = toΩ→fromSusp {A = A} {B = S} ((λ a → r a ∙ r a) , c)

    half : (z : Susp (typ A)) → fst v z ≡ fst (·Susp A u u) z
    half north = refl
    half south = refl
    half (merid a i) j = cong₂ _∙_ (rUnit (r a)) (rUnit (r a)) j i

    full : (z : Susp (typ A)) → D (pt A) z ≡ fst (·Susp A u v) z
    full north = refl
    full south = refl
    full (merid a i) j = cong₂ _∙_ (rUnit (r a))
      (sym (Fold.read A S (λ b → r b ∙ r b) c a)) j i

abstract
  pinch : (A : Pointed₀) →
    triple A ≡ ·Susp A (idfun∙ _) (·Susp A (idfun∙ _) (idfun∙ _))
  pinch A = ΣPathP (funExt (Pinch.full A) , refl)
    ∙ cong (·Susp A (idfun∙ _)) (ΣPathP (funExt (Pinch.half A) , refl))

private
  abstract
    turns : {X : Type₀} {c x y z : X} (m : x ≡ y) (n : y ≡ z)
      (u : z ≡ c) (v : x ≡ c) (b : z ≡ c) (d : x ≡ c) →
      (m ∙ n) ∙ b ≡ d →
      sym (n ∙ u) ∙ sym m ∙ v ≡ (sym u ∙ b) ∙ sym d ∙ v
    turns m n u v b d eq =
      cong (_∙ sym m ∙ v) (symDistr n u)
      ∙ sym (assoc (sym u) (sym n) (sym m ∙ v))
      ∙ cong (sym u ∙_) (sym (
        cong (b ∙_) (cong (_∙ v) (cong sym (sym eq) ∙ symDistr (m ∙ n) b))
        ∙ cong (b ∙_) (sym (assoc (sym b) (sym (m ∙ n)) v))
        ∙ compPathl-cancel b _
        ∙ cong (_∙ v) (symDistr m n)
        ∙ sym (assoc (sym n) (sym m) v)))
      ∙ assoc (sym u) b _

    based : {X Y : Pointed₀} {u : X →∙ Y} (p : u ≡ const∙ _ _) →
      (λ i → fst (p i) (pt X)) ≡ snd u
    based p = rUnit _ ∙ Square→compPath (λ i → snd (p i)) ∙ sym (rUnit _)

    trivial : {Y Z : Type₀} (f : Y → Z) {x : Y}
      {a : f x ≡ f x} {b : x ≡ x} →
      a ≡ refl ∙ refl → b ≡ refl ∙ refl → sym a ∙ cong f b ∙ refl ≡ refl
    trivial f p q = cong₂ _∙_ (cong sym (p ∙ sym (rUnit refl)))
      (cong (_∙ refl) (cong (cong f) (q ∙ sym (rUnit refl))) ∙ sym (rUnit refl))
      ∙ sym (rUnit refl)

module At {X Y Z : Type₀} (x : X) (f : Y → Z) (g : X → Y)
  (p : _≡_ {A = (X , x) →∙ (Z , f (g x))} (f ∘ g , refl) (const∙ _ _)) where
  private
    y = g x
    z = f y
    A B C : Pointed₀
    A = X , x
    B = Y , y
    C = Z , z
    F = suspFun∙ f
    G = suspFun∙ g
    U = fst F
    V = fst G
    module Q = SuspendedWord.Null x f g p

  module L = Toda.Bracket (triple C) F G
  module M = Toda.Bracket F (triple B) G
  module R = Toda.Bracket F G (triple A)

  private
    a : F ∘∙ triple B ≡ triple C ∘∙ F
    a = ΣPathP (funExt (N y f) , refl)
    b : G ∘∙ triple A ≡ triple B ∘∙ G
    b = ΣPathP (funExt (N x g) , refl)
    c : F ∘∙ G ≡ const∙ _ _
    c = ΣPathP (cong fst Q.path ,
      _◁_ {A = λ i → fst (Q.path i) north ≡ north} (sym (rUnit refl)) (λ i → snd (Q.path i)))

  module Choices (u : L.LeftNull) (v : R.RightNull) where
    left : L.Choices
    left = u , c
    right : R.Choices
    right = c , v
    middle : M.Choices
    middle = a ∙ u , sym b ∙ v

    private
      l = L.loop u c
      r = R.loop c v
      m = M.loop (a ∙ u) (sym b ∙ v)
      T = Susp∙ X
      S = Susp∙ Z

      abstract
        edge : (s : Susp X) → m s ≡ l s ∙ r s
        edge s =
          cong₂ _∙_ (cong sym (cong-∙ (λ t → fst t (V s)) a u))
            (sym (rUnit _) ∙ cong (cong U) (cong-∙ (λ t → fst t s) (sym b) v)
               ∙ cong-∙ U (sym (N x g s)) (λ i → fst (v i) s))
          ∙ turns (cong U (N x g s)) (N y f (V s)) (λ i → fst (u i) (V s))
            (cong U (λ i → fst (v i) s)) (cong (D z) (Q.P s)) (Q.P (D x s)) (Q.square s)
          ∙ cong₂ _∙_ (cong (sym (λ i → fst (u i) (V s)) ∙_) (rUnit _))
            (cong (sym (Q.P (D x s)) ∙_) (rUnit _))

        lc : l north ≡ refl
        lc = trivial (D z) (based u) (based c)
        rc : r north ≡ refl
        rc = trivial U (based c) (based v)

        adjoint : (s : Susp X) → m s ≡
          fst (Ω→ (L.representative u c)) (toSusp T s) ∙ fst (Ω→ (R.representative c v)) (toSusp T s)
        adjoint s = edge s ∙ cong₂ _∙_ (sym (Fold.read T S l lc s)) (sym (Fold.read T S r rc s))

      compare : (s : Susp (Susp X)) →
        fst (M.representative (a ∙ u) (sym b ∙ v)) s ≡
        fst (·Susp T (L.representative u c) (R.representative c v)) s
      compare north = refl
      compare south = refl
      compare (merid s i) j = adjoint s j i

    abstract
      formula : M.representative (fst middle) (snd middle)
        ≡ ·Susp T (L.representative (fst left) (snd left)) (R.representative (fst right) (snd right))
      formula = ΣPathP (funExt compare , refl)
