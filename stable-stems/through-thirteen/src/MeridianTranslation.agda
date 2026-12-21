{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianTranslation where

-- Changing a filling by a loop at its endpoint changes a
-- coextension by the adjunct of that loop on the bottom cell.
-- The orientation here starts at the old complex and ends at the apex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
open import Cubical.Homotopy.Group.Base using (∙Π)
open import HigherStems.TodaNullVariation using (module Adjunct)

module At {n : ℕ} (X : Pointed₀) where
  D = S₊∙ (suc n)
  E = S₊∙ (suc (suc n))
  private module F = Iso (ΩSuspAdjointIso {A = D} {B = X})

  suspension : {y : typ X} → (typ D → pt X ≡ y) → E →∙ X
  fst (suspension u) north = pt X
  fst (suspension {y} u) south = y
  fst (suspension u) (merid a i) = u a i
  snd (suspension u) = refl

  opaque
    split : {y : typ X} (p : pt X ≡ y)
      (v : typ D → pt X ≡ pt X) (u : typ D → pt X ≡ y) →
      v (pt D) ≡ refl → u (pt D) ≡ p →
      suspension (λ a → v a ∙ u a) ≡ ∙Π (suspension v) (suspension u)
    split = J (λ y p → (v : typ D → pt X ≡ pt X) (u : typ D → pt X ≡ y) →
      v (pt D) ≡ refl → u (pt D) ≡ p →
      suspension (λ a → v a ∙ u a) ≡ ∙Π (suspension v) (suspension u)) at
      where
      at : (v u : typ D → pt X ≡ pt X) → v (pt D) ≡ refl → u (pt D) ≡ refl →
        suspension (λ a → v a ∙ u a) ≡ ∙Π (suspension v) (suspension u)
      at v u a b = ΣPathP (funExt eq , refl) ∙ cong₂ ∙Π first second
        where
        first : F.fun (v , a) ≡ suspension v
        first = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
        second : F.fun (u , b) ≡ suspension u
        second = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
        eq : (x : typ E) → fst (suspension (λ z → v z ∙ u z)) x ≡
          fst (∙Π (F.fun (v , a)) (F.fun (u , b))) x
        eq north = refl
        eq south = refl
        eq (merid x i) j = cong₂ _∙_
          (cong (λ w → fst w x) (sym (F.ret (v , a))))
          (cong (λ w → fst w x) (sym (F.ret (u , b)))) j i

  module Loops (B : Pointed₀) where
    module A = Adjunct D B
    Loop = const∙ D B ≡ const∙ D B
    at : Loop → typ D → pt B ≡ pt B
    at r x = cong (λ f → fst f x) r

    opaque
      point : (r : Loop) → at r (pt D) ≡ refl
      point r j k = snd (r k) j

module Strict {n : ℕ} (B : Pointed₀) {Y : Type₀} (i : typ B → Y) where
  X : Pointed₀
  X = Y , i (pt B)
  open At {n} X
  open Loops B public
  j : B →∙ X
  j = i , refl

  opaque
    prepend : {y : typ X} (u : typ D → pt X ≡ y) (r : Loop) →
      suspension (λ a → cong i (at r a) ∙ u a) ≡ ∙Π (j ∘∙ A.map r) (suspension u)
    prepend u r = split (u (pt D)) (λ x → cong i (at r x)) u (cong (cong i) (point r)) refl
      ∙ cong (λ v → ∙Π v (suspension u)) (ΣPathP (funExt
        (λ { north → refl ; south → refl ; (merid x k) → refl }) , rUnit refl))
