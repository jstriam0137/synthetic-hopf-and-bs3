{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaTranslation where

-- The two nullhomotopies of a triple define paths with a common end in
-- a mapping space. Changing them gives a left and a right translation.
-- Work before truncation, keeping all basepoint paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; ·Susp; ΩSuspAdjointIso; suspFun∙)
open import Cubical.Homotopy.Loopspace using (ΩfunExtIso)
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as V

private
  const-pre : {A B D : Pointed₀} (h : A →∙ B) →
    const∙ B D ∘∙ h ≡ const∙ A D
  const-pre h = ΣPathP (refl , sym (rUnit refl))

  const-post : (A : Pointed₀) {C D : Pointed₀} (f : C →∙ D) →
    f ∘∙ const∙ A C ≡ const∙ A D
  const-post A f = post∘∙ A f .snd

  image-difference : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
    (t : F b ≡ c) (p q : x ≡ b) →
    sym (cong F p ∙ t) ∙ (cong F q ∙ t)
      ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
  image-difference F t p q =
    cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
    ∙ sym (assoc (sym t) (sym (cong F p)) (cong F q ∙ t))
    ∙ cong (sym t ∙_) (assoc (sym (cong F p)) (cong F q) t)
    ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))

  splice : {X : Type₀} {b x y : X} (p p′ : x ≡ b) (t : x ≡ y) (q q′ : y ≡ b) →
    sym p′ ∙ t ∙ q′ ≡ (sym p′ ∙ p) ∙ (sym p ∙ t ∙ q) ∙ (sym q ∙ q′)
  splice p p′ t q q′ = sym (
      sym (assoc (sym p′) p ((sym p ∙ t ∙ q) ∙ (sym q ∙ q′)))
    ∙ cong (sym p′ ∙_) (
        cong (p ∙_) (sym (assoc (sym p) (t ∙ q) (sym q ∙ q′)))
      ∙ assoc p (sym p) ((t ∙ q) ∙ (sym q ∙ q′))
      ∙ cong (_∙ ((t ∙ q) ∙ (sym q ∙ q′))) (rCancel p)
      ∙ sym (lUnit _)
      ∙ sym (assoc t q (sym q ∙ q′))
      ∙ cong (t ∙_) (assoc q (sym q) q′ ∙ cong (_∙ q′) (rCancel q) ∙ sym (lUnit q′))))

module Adjunction (A D : Pointed₀) where
  private
    module J = Iso (ΩSuspAdjointIso {A = A} {B = D})
    module L = V.Adjunct A D
    loops = Iso.fun (ΩfunExtIso A D)
  abstract
    product : (s t : const∙ A D ≡ const∙ A D) →
      L.map (s ∙ t) ≡ ·Susp A (L.map s) (L.map t)
    product s t = ΣPathP (funExt eq , refl)
      where
      eq : (y : Susp (typ A)) → fst (L.map (s ∙ t)) y ≡ fst (·Susp A (L.map s) (L.map t)) y
      eq north = refl
      eq south = refl
      eq (merid a i) j = (cong-∙ (λ r → fst r a) s t ∙ cong₂ _∙_
        (cong (λ w → fst w a) (sym (J.ret (loops s))))
        (cong (λ w → fst w a) (sym (J.ret (loops t))))) j i

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module K = Toda.Bracket f g h
  open K using (LeftNull; RightNull; representative)
  module L = V.Adjunct B D
  module R = V.Adjunct A C
  private
    module M = V.Adjunct A D
    open Adjunction A D
    pull : LeftNull → (f ∘∙ g) ∘∙ h ≡ const∙ A D
    pull p = cong (_∘∙ h) p ∙ const-pre h
    push : RightNull → f ∘∙ (g ∘∙ h) ≡ const∙ A D
    push q = cong (f ∘∙_) q ∙ const-post A f
    span : LeftNull → RightNull → const∙ A D ≡ const∙ A D
    span p q = sym (pull p) ∙ ∘∙-assoc f g h ∙ push q

    abstract
      read : (p : LeftNull) (q : RightNull) → M.map (span p q) ≡ representative p q
      read p q = ΣPathP (funExt eq , refl)
        where
        law : (a : typ A) → (λ i → fst (span p q i) a) ≡ K.loop p q a
        law a = cong-∙ ev (sym (pull p)) (∘∙-assoc f g h ∙ push q)
          ∙ cong₂ _∙_ (cong sym (cong-∙ ev (cong (_∘∙ h) p) (const-pre h)
            ∙ sym (rUnit _)))
            (cong-∙ ev (∘∙-assoc f g h) (push q) ∙ sym (lUnit _)
            ∙ cong-∙ ev (cong (f ∘∙_) q) (const-post A f))
          where
          ev : (A →∙ D) → typ D
          ev z = fst z a
        eq : (x : Susp (typ A)) → fst (M.map (span p q)) x ≡ fst (representative p q) x
        eq north = refl
        eq south = refl
        eq (merid a i) j = law a j i

  translate : (x : Susp∙ (typ A) →∙ D) → (Susp∙ (typ B) →∙ D) →
    (Susp∙ (typ A) →∙ C) → Susp∙ (typ A) →∙ D
  translate x u v = ·Susp A (u ∘∙ suspFun∙ (fst h)) (·Susp A x (f ∘∙ v))

  abstract
    difference : (p p′ : LeftNull) (q q′ : RightNull) →
      representative p′ q′ ≡ translate (representative p q)
        (L.map (sym p′ ∙ p)) (R.map (sym q ∙ q′))
    difference p p′ q q′ =
      sym (read p′ q′) ∙ cong M.map (splice (pull p) (pull p′) (∘∙-assoc f g h) (push q) (push q′))
      ∙ product _ _ ∙ cong₂ (·Susp A)
        (cong M.map (image-difference (_∘∙ h) (const-pre h) p′ p) ∙ V.Pre.natural h (sym p′ ∙ p))
        (product _ _ ∙ cong₂ (·Susp A) (read p q)
          (cong M.map (image-difference (f ∘∙_) (const-post A f) q q′)
            ∙ sym (V.Post.natural A f (sym q ∙ q′))))
