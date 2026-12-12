{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdLift where

-- Both projective variables extend over their chosen order-three rim.
-- Multiplying the outer degree preserves this coherent lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
import StemSeven.ThirdWitness as W
import StemSeven.ThirdMap as Map
import StemSeven.DoubleThree as R
open import StemSeven.FixedThird using (α)
open import ThirdTargets
import ThirdBounds as Bounds
import ThirdLine as Line
import ThirdPairing as Pair
open import ThirdPairing using (D; outer)

degree-map : ℕ → S₊∙ 5 →∙ S₊∙ 5
degree-map n = pinchMultiple n (idfun∙ _)

abstract
  pre : (n : ℕ) (u : S₊∙ 5 →∙ K) → ST.∣ u ∘∙ degree-map n ∣₂ ≡ pos n ℤ[ G ]· ST.∣ u ∣₂
  pre n u = let p = π'∘∙Hom 4 u in
    cong (fst p) (sym (pinchMultiple-class 4 n (idfun∙ _)))
      ∙ homPresℤ· p ST.∣ idfun∙ _ ∣₂ (pos n)
      ∙ cong (pos n ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ u))

private
  open IsGroupHom

  E : {A B : Pointed₀} → (A →∙ B) → Susp∙ (typ A) →∙ Susp∙ (typ B)
  E f = suspFun (fst f) , refl

  change : {A B : Pointed₀} (n : ℕ) (f : A →∙ B) (a : S₊∙ (suc n) →∙ A) →
    E f ∘∙ suspMap n a ≡ suspMap n (f ∘∙ a)
  change n f a j .fst north = north
  change n f a j .fst south = north
  change {A} n f a j .fst (merid x i) = (cong-∙ (fst (E f)) (merid (fst a x))
    (sym (merid (pt A))) ∙ cong (λ z → merid (fst f (fst a x)) ∙ sym (merid z)) (snd f)) j i
  change n f a j .snd = rUnit refl (~ j)

  abstract
    send : {A B : Pointed₀} (n : ℕ) (f : A →∙ B) (x : π' (suc n) A) →
      fst (π'∘∙Hom n f) x ≡ 1π' (suc n) →
      fst (π'∘∙Hom (suc n) (E f)) (fst (suspMapπ'Hom n) x) ≡ 1π' (suc (suc n))
    send {B = B} n f = ST.elim (λ _ → isProp→isSet (λ g h → funExt λ x → ST.squash₂ _ _ (g x) (h x)))
      λ a z → let q = suspMapπ'Hom {A = B} n in
        cong ST.∣_∣₂ (change n f a) ∙ cong (fst q) z ∙ pres1 (snd q)

  φ = π'∘∙Hom 7 outer
  y = fst R.double W.element

  abstract
    zero : fst φ y ≡ 1π' 8
    zero = send 6 (E Line.mark) (fst (suspMapπ'Hom 5) W.element)
      (send 5 Line.mark W.element Line.kills)

    period : pos 3 ℤ[ R.G ]· y ≡ 1π' 8
    period = sym (homPresℤ· R.double W.element (pos 3)) ∙ cong (fst R.double) W.period
      ∙ pres1 (snd R.double)

    killed : fst φ (fst α) ≡ 1π' 8
    killed = let n , q = Bounds.Bottom.span y period (λ z → W.nonzero (R.injective W.element z))
                   (fst α) (fst (snd α)) in
      cong (fst φ) (sym q) ∙ homPresℤ· φ y (pos n)
        ∙ cong (pos n ℤ[ π'Gr 7 D ]·_) zero ∙ rUnitℤ· (π'Gr 7 D) (pos n)

abstract
  outer-zero : (a : S₊∙ 8 →∙ S₊∙ 5) → ST.∣ a ∣₂ ≡ fst α → (n : ℕ) →
    T.∥ outer ∘∙ (degree-map n ∘∙ a) ≡ const∙ _ _ ∥₁
  outer-zero a rep n = Iso.fun ST.PathIdTrunc₀Iso
    (cong (fst φ) (Map.scale (degree-map n) (pos n)
      (sym (pinchMultiple-class 4 n (idfun∙ _))) ST.∣ a ∣₂ ∙ cong (pos n ℤ[ R.G ]·_) rep)
      ∙ homPresℤ· φ (fst α) (pos n) ∙ cong (pos n ℤ[ π'Gr 7 D ]·_) killed
      ∙ rUnitℤ· (π'Gr 7 D) (pos n))

module On (F : Pair.Family) (a : S₊∙ 6 →∙ S₊∙ 3) (rep : ST.∣ a ∣₂ ≡ W.element) where
  open Pair.On F

  Null = (v : typ D) → pt V ≡ fst (restrict a) (lowered v)

  abstract
    inside : T.∥ Null ∥₁
    inside = T.map (λ q v → →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x → sym (snd (pair v)) ∙ cong (fst (pair v))
        (sym (cong (λ u → fst u x) q))))
      (Iso.fun (ST.PathIdTrunc₀Iso {a = Line.mark ∘∙ a} {b = const∙ _ _})
        (cong (fst (π'∘∙Hom 5 Line.mark)) rep ∙ Line.kills))

    first : fst (π'∘∙Hom 4 (restrict a)) value ≡ 1π' 5
    first = T.rec (ST.squash₂ _ _) (λ s → cong ST.∣_∣₂
      (→∙Homogeneous≡ (homogeneous 6) (funExt λ x → sym (s (fst outer x))))) inside
