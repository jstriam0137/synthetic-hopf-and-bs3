{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesPlane where

-- Compare the second James stage on S² with the complex projective
-- plane. Every loop-valued function null on the Hopf attachment
-- splits into a part through the plane and a part through the top cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel; lCancel; assoc; rUnit)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus; isPropIsOfHLevel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereElim)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.S1 using (isGroupoidS¹; base)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.HopfInvariant.HopfMap as H using (HopfMap)
open import HopfLiftDesuspension using (lift-over-sphere)
open import StemSeven.JamesEtaLift using (module W; attaching)
import JamesRimPrimaryLift as J

Flat : {X Y : Type₀} → (X → Y) → Type₀
Flat {Y = Y} f = T.∥ Σ[ y ∈ Y ] (∀ x → f x ≡ y) ∥₁

private
  Lifts : Type₀ → Type₀
  Lifts B = (f : S₊ 12 → B) →
    T.∥ Σ[ h ∈ (S₊ 5 → B) ] Σ[ z ∈ (S₊ 12 → S₊ 5) ] (∀ x → h (z x) ≡ f x) ∥₁

  abstract
    plane : Lifts H.CP²
    plane f = ST.rec (isProp→isSet T.squash₁)
      (λ p → let seed = subst H.fibr p base
                 section = sphereElim 11 {A = H.fibr ∘ f} (λ x → high (f x)) seed
              in T.∣ fst ∘ Iso.inv H.E'S⁴Iso , (λ x → Iso.fun H.E'S⁴Iso (f x , section x)) ,
                (λ x → cong fst (Iso.ret H.E'S⁴Iso (f x , section x))) ∣₁)
      (H.conCP² (P.inl tt) (f north))
      where
      high : (x : H.CP²) → isOfHLevel 12 (H.fibr x)
      high x = ST.rec (isProp→isSet (isPropIsOfHLevel 12))
        (λ p → subst (λ y → isOfHLevel 12 (H.fibr y)) p (isOfHLevelPlus 9 isGroupoidS¹))
        (H.conCP² (P.inl tt) x)

    lift-plane : Lifts (P.cofib (fst HopfMap))
    lift-plane = subst Lifts (sym (cong (λ h → P.cofib (fst h)) H.hopfMap≡HopfMap'
      ∙ H.CP2≡CP²')) plane

    compare : typ J.stage → P.cofib (fst HopfMap)
    compare (P.inl _) = P.inl tt
    compare (P.inr x) = P.inr x
    compare (P.push a i) = (P.push (fst u y) ∙ cong inc e) i
      where
      inc : S₊ 2 → P.cofib (fst HopfMap)
      inc = P.inr
      u : S₊∙ 3 →∙ S₊∙ 3
      u = fst (lift-over-sphere 0 W.w)
      y : S₊ 3
      y = join→Sphere 1 1 a
      e : fst HopfMap (fst u y) ≡ fold⋁ (J.J₂.W a)
      e = cong (λ h → fst h y) (snd (lift-over-sphere 0 W.w))
        ∙ sym (attaching y) ∙ cong (fold⋁ ∘ J.J₂.W) (Iso.ret (IsoSphereJoin 1 1) a)

    restriction : (x : S₊ 2) → compare (P.inr x) ≡ P.inr x
    restriction _ = refl

  module Difference {Y : Type₀} {b : Y} (d : typ J.stage → b ≡ b)
    (base-zero : ∀ x → d (P.inr x) ≡ refl) where
    edge : (a : _) → d (P.inl tt) ≡ refl
    edge a = cong d (P.push a) ∙ base-zero _

    v : S₊ 4 → b ≡ b
    v north = refl
    v south = d (P.inl tt)
    v (merid x i) = edge (Iso.inv (IsoSphereJoin 1 1) x) (~ i)

    through : (x : typ J.stage) → d x ≡ v (fst J.collapse x)
    through (P.inl _) = refl
    through (P.inr x) = base-zero x
    through (P.push a i) j = path j i
      where
      path : PathP (λ j → d (P.inl tt) ≡ base-zero (fold⋁ (J.J₂.W a)) j)
        (cong d (P.push a)) (edge (Iso.inv (IsoSphereJoin 1 1) (join→Sphere 1 1 a)))
      path = compPath-filler (cong d (P.push a)) (base-zero _) ▷
        cong edge (sym (Iso.ret (IsoSphereJoin 1 1) a))

abstract
  comparison : {Y : Type₀} {b : Y} (u : typ J.stage → b ≡ b)
    (z : S₊ 12 → typ J.stage) (ρ : S₊ 12 → S₊ 12) → Flat (u ∘ P.inr ∘ fst HopfMap) →
    ((h : S₊ 5 → b ≡ b) (w : S₊ 12 → S₊ 5) → Flat (h ∘ w ∘ ρ)) →
    ((v : S₊ 4 → b ≡ b) → Flat (v ∘ fst J.collapse ∘ z ∘ ρ)) → Flat (u ∘ z ∘ ρ)
  comparison {b = b} u z ρ p small top = T.rec T.squash₁ split p
    where
    split : Σ[ c ∈ (b ≡ b) ] (∀ x → u (P.inr (fst HopfMap x)) ≡ c) → Flat (u ∘ z ∘ ρ)
    split (c , e) = T.rec T.squash₁ (λ { (h , w , point) →
      T.rec T.squash₁ (λ { (a , l) → T.map (λ { (d' , r) → d' ∙ a , λ x →
        (rUnit (u (z (ρ x))) ∙ cong (u (z (ρ x)) ∙_) (sym (lCancel (k (z (ρ x))))) ∙ assoc (u (z (ρ x))) (sym (k (z (ρ x)))) (k (z (ρ x))))
        ∙ cong₂ _∙_ (D.through (z (ρ x)) ∙ r x) (sym (cong extend (point (ρ x))) ∙ l x) })
          (top D.v) }) (small (extend ∘ h) w) }) (lift-plane (compare ∘ z))
      where
      extend : P.cofib (fst HopfMap) → b ≡ b
      extend (P.inl _) = c
      extend (P.inr x) = u (P.inr x)
      extend (P.push a i) = e a (~ i)
      k : typ J.stage → b ≡ b
      k x = extend (compare x)
      d : typ J.stage → b ≡ b
      d x = u x ∙ sym (k x)
      module D = Difference d (λ x →
        cong (λ a → u (P.inr x) ∙ sym (extend a)) (restriction x) ∙ rCancel (u (P.inr x)))
