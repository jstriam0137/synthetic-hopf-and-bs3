{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoextensionTranslation where

-- Changing the nullhomotopy of a composite translates the coextension
-- by the image of the difference under the bottom inclusion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid; ΩSuspAdjointIso; suspFun∙)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (∙Π)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HigherStems.TodaNullVariation using (module Adjunct)

private
  module Split {n : ℕ} (X : Pointed₀) where
    D = S₊∙ (suc n)
    E = S₊∙ (suc (suc n))
    module F = Iso (ΩSuspAdjointIso {A = D} {B = X})

    pathMap : {y : typ X} → (typ D → pt X ≡ y) → E →∙ X
    fst (pathMap u) north = pt X
    fst (pathMap {y} u) south = y
    fst (pathMap u) (merid a i) = u a i
    snd (pathMap u) = refl

    loopMap : {y : typ X} → (pt X ≡ y) → (typ D → y ≡ y) → E →∙ X
    fst (loopMap {y} p v) north = y
    fst (loopMap {y} p v) south = y
    fst (loopMap p v) (merid a i) = v a i
    snd (loopMap p v) = sym p

    opaque
      split : {y : typ X} (p : pt X ≡ y) (u : typ D → pt X ≡ y) (v : typ D → y ≡ y) →
        u (pt D) ≡ p → v (pt D) ≡ refl →
        pathMap (λ a → u a ∙ v a) ≡ ∙Π (pathMap u) (loopMap p v)
      split = J (λ y p → (u : typ D → pt X ≡ y) (v : typ D → y ≡ y) →
        u (pt D) ≡ p → v (pt D) ≡ refl →
        pathMap (λ a → u a ∙ v a) ≡ ∙Π (pathMap u) (loopMap p v)) at
        where
        at : (u v : typ D → pt X ≡ pt X) → u (pt D) ≡ refl → v (pt D) ≡ refl →
          pathMap (λ a → u a ∙ v a) ≡ ∙Π (pathMap u) (loopMap refl v)
        at u v a b = ΣPathP (funExt eq , refl) ∙ cong₂ ∙Π first second
          where
          first : F.fun (u , a) ≡ pathMap u
          first = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
          second : F.fun (v , b) ≡ loopMap refl v
          second = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
          eq : (x : typ E) → fst (pathMap (λ z → u z ∙ v z)) x ≡
            fst (∙Π (F.fun (u , a)) (F.fun (v , b))) x
          eq north = refl
          eq south = refl
          eq (merid x i) j = cong₂ _∙_
            (cong (λ w → fst w x) (sym (F.ret (u , a))))
            (cong (λ w → fst w x) (sym (F.ret (v , b)))) j i

module Over {n : ℕ} {A B : Pointed₀} (f : A →∙ B) (g : S₊∙ (suc n) →∙ A) where
  module C = PointedArrow f
  X = S₊∙ (suc n)
  module M = Split {n} C.Cofiber
  module R = Adjunct X B
  Null = f ∘∙ g ≡ const∙ _ _
  Loop = const∙ X B ≡ const∙ X B
  private
    i = fst C.quotient
    p = sym (snd C.quotient)
    line : Null → (x : typ X) → pt C.Cofiber ≡ i (pt B)
    line q x = P.push (fst g x) ∙ cong i (cong (λ h → fst h x) q)
    image : Loop → (x : typ X) → i (pt B) ≡ i (pt B)
    image r x = cong i (cong (λ h → fst h x) r)

    opaque
      center : (q : Null) → line q (pt X) ≡ p
      center q = cong (λ z → P.push (fst g (pt X)) ∙ cong i z) (rUnit _
        ∙ Square→compPath (λ j → snd (q j)) ∙ sym (rUnit _))
        ∙ base (snd g)
        where
        base : {a : typ A} (t : a ≡ pt A) →
          P.push a ∙ cong i (cong (fst f) t ∙ snd f) ≡ p
        base t = J (λ a t → P.push a ∙ cong i (cong (fst f) (sym t) ∙ snd f) ≡ p)
          (cong (λ z → P.push (pt A) ∙ cong i z) (sym (lUnit (snd f)))
            ∙ sym (symDistr (cong i (sym (snd f))) (sym (P.push (pt A))))) (sym t)

      loop-center : (r : Loop) → image r (pt X) ≡ refl
      loop-center r = cong (cong i) square
        where
        square : cong (λ h → fst h (pt X)) r ≡ refl
        square j k = snd (r k) j

      append : (q : Null) (r : Loop) (x : typ X) → line (q ∙ r) x ≡ line q x ∙ image r x
      append q r x = cong (P.push (fst g x) ∙_)
        (cong (cong i) (cong-∙ (λ h → fst h x) q r)
          ∙ cong-∙ i (cong (λ h → fst h x) q) (cong (λ h → fst h x) r))
        ∙ assoc _ _ _

  liftMap : Null → S₊∙ (suc (suc n)) →∙ C.Cofiber
  liftMap q = M.pathMap (line q)

  opaque
    projects : (q : Null) → connecting∙ (fst f) ∘∙ liftMap q ≡ suspFun∙ (fst g)
    projects q = ΣPathP (funExt eq , sym (rUnit refl))
      where
      top : typ C.Cofiber → Susp (typ A)
      top = fst (connecting∙ (fst f))
      eq : (x : typ M.E) → top (fst (liftMap q) x) ≡ fst (suspFun∙ (fst g)) x
      eq north = refl
      eq south = refl
      eq (merid x j) k = (cong-∙ top (P.push (fst g x)) (cong i (cong (λ h → fst h x) q))
        ∙ sym (rUnit (merid (fst g x)))) k j

    translate : (q : Null) (r : Loop) →
      liftMap (q ∙ r) ≡ ∙Π (liftMap q) (C.quotient ∘∙ R.map r)
    translate q r = cong M.pathMap (funExt (append q r))
      ∙ M.split p (line q) (image r) (center q) (loop-center r)
      ∙ cong (∙Π (liftMap q)) (ΣPathP (funExt
        (λ { north → refl ; south → refl ; (merid x j) → refl }) , lUnit (snd C.quotient)))
