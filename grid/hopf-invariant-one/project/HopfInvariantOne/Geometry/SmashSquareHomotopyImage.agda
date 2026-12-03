{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSquareHomotopyImage where

-- The actual self-smash induces a map with image killed by two, on
-- the whole bottom homotopy group of its source. This lets us apply
-- the geometric result to arbitrary choices of fundamental classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Degree using (πₙSⁿCompComm)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ-unpointIso)
open import Cubical.Homotopy.Group.Base using (π'Gr; πGr; πHom; π'∘∙Hom; π'Gr≅πGr; GroupHomπ≅π'PathP-hom)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereSmashTwist as Sign
import HopfInvariantOne.Geometry.OddSmashSquare as O

private variable ℓ : Level

DoubleZero : (G H : Group ℓ) → GroupHom G H → Type ℓ
DoubleZero G H u = (x : G .fst) → GroupStr._·_ (H .snd) (u .fst x) (u .fst x) ≡ GroupStr.1g (H .snd)

transfer : {A B : Pointed ℓ} (k : ℕ) (h : A →∙ B)
  → DoubleZero (π'Gr k A) (π'Gr k B) (π'∘∙Hom k h)
  → DoubleZero (πGr k A) (πGr k B) (πHom k h)
transfer {A = A} {B} k h = transport (λ i → DoubleZero (P A i) (P B i) (GroupHomπ≅π'PathP-hom k h (~ i)))
  where
  P : (X : Pointed _) → π'Gr k X ≡ πGr k X
  P X = GroupPath _ _ .fst (GroupIso→GroupEquiv (π'Gr≅πGr k X))

commute : (k : ℕ) (u v : S₊∙ (suc k) →∙ S₊∙ (suc k))
  → ST.∣ u ∘∙ v ∣₂ ≡ ST.∣ v ∘∙ u ∣₂
commute k u v = isoFunInjective (πₙSⁿ-unpointIso k) _ _
  (PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂) (πₙSⁿCompComm k (u .fst) (v .fst)))

module Construction (n m : ℕ) (α : S₊∙ (suc n) →∙ S₊∙ (suc m))
  (a b : ℕ) (odd : suc n ≡ suc (a + a)) (even : suc m ≡ b + b) where
  module Q = O.Construction n m α a b odd even
  module D = Sign.At n
  module T = Sign.At m
  k = D.k
  f = Q.f
  neg = Sign.negative k
  module G = GroupStr (π'Gr k T.S .snd)

  private
    fn = cong ST.∣_∣₂ (O.pre-reflection k f) ∙ Q.own-inverse

    fixed-composite : (z : D.S →∙ D.S) → G.inv (ST.∣ f ∘∙ z ∣₂) ≡ ST.∣ f ∘∙ z ∣₂
    fixed-composite z = cong ST.∣_∣₂ (sym (O.pre-reflection k (f ∘∙ z)) ∙ ∘∙-assoc f z neg)
      ∙ cong (ST.map (f ∘∙_)) (commute k z neg)
      ∙ cong ST.∣_∣₂ (sym (∘∙-assoc f neg z))
      ∙ cong (ST.map (_∘∙ z)) fn

    double-f : DoubleZero (π'Gr k D.S) (π'Gr k T.S) (π'∘∙Hom k f)
    double-f = ST.elim (λ u → ST.isSetPathImplicit) λ z →
      cong (G._·_ (ST.∣ f ∘∙ z ∣₂)) (sym (fixed-composite z)) ∙ G.·InvR _

    tback = ≃∙map (invEquiv∙ T.orientation)
    unwind : tback ∘∙ (f ∘∙ D.orient) ≡ Q.smash
    unwind = cong (tback ∘∙_) (∘∙-assoc (T.orient ∘∙ Q.smash) Q.back D.orient
        ∙ cong ((T.orient ∘∙ Q.smash) ∘∙_) (≃∙→ret/sec∙ D.orientation .fst) ∙ ∘∙-idˡ _)
      ∙ sym (∘∙-assoc tback T.orient Q.smash) ∙ cong (_∘∙ Q.smash) (≃∙→ret/sec∙ T.orientation .fst)
      ∙ ∘∙-idʳ Q.smash

  pointed-image : DoubleZero (π'Gr k D.X) (π'Gr k T.X) (π'∘∙Hom k Q.smash)
  pointed-image = ST.elim (λ _ → ST.isSetPathImplicit) at-rep
    where
    module H = GroupStr (π'Gr k T.X .snd)
    h = π'∘∙Hom k tback
    at-rep : (z : D.S →∙ D.X) → H._·_ (ST.∣ Q.smash ∘∙ z ∣₂) (ST.∣ Q.smash ∘∙ z ∣₂) ≡ H.1g
    at-rep z = cong₂ H._·_ p p ∙ sym (IsGroupHom.pres· (h .snd) (ST.∣ f ∘∙ (D.orient ∘∙ z) ∣₂) (ST.∣ f ∘∙ (D.orient ∘∙ z) ∣₂))
      ∙ cong (h .fst) (double-f (ST.∣ D.orient ∘∙ z ∣₂)) ∙ IsGroupHom.pres1 (h .snd)
      where
      p = cong ST.∣_∣₂ (cong (_∘∙ z) (sym unwind) ∙ ∘∙-assoc tback (f ∘∙ D.orient) z
        ∙ cong (tback ∘∙_) (∘∙-assoc f D.orient z))

  loop-image : DoubleZero (πGr k D.X) (πGr k T.X) (πHom k Q.smash)
  loop-image = transfer k Q.smash pointed-image
