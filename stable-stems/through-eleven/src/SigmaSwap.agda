{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SigmaSwap where

-- For every v : S¹¹ → Cη₉, vη₁₁ lifts to an even class of π₁₂(S⁹).
-- The proof uses the cofiber sequence and the extension of twice the
-- identity. No choice of degree, orientation, or lift of v is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.Signs using (module At)
open import StemSeven.EtaPre using (module With)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η; module Degree; module StableRight)
open import ConeNineDouble using (C; i; Di; exists; fold)
import ConeNine
import EnhancedDegrees
import PostDouble
import EtaSigma

private
  module A = ConeNine.On (η 6)
  open A using (q)
  Y = π'Gr 11 (S₊∙ 9)
  B = π'Gr 11 C
  j = π'∘∙Hom 11 i
  module H = At Y
  module Cyclic = Chart 23 Y (third-stem 4)

  -- The next two maps in the Puppe sequence compose to zero.
  null : (x : typ C) → fst (With.straight (η 6)) (fst q x) ≡ north
  null (P.inl tt) = refl
  null (P.inr x) t = merid x (~ t)
  null (P.push x r) t = merid (fst (η 6) x) (r ∧ ~ t)

abstract
  consecutive : η 7 ∘∙ q ≡ const∙ _ _
  consecutive = cong (_∘∙ q) (sym (With.to-normal (η 6)))
    ∙ constantPointed≡ (With.straight (η 6) ∘∙ q) (funExt null)

private
  abstract
    -- Compare left and right multiplication by the same signed degree.
    vanishes : (v : S₊∙ 11 →∙ C) → ∣ q ∘∙ (v ∘∙ η 8) ∣₂ ≡ 1π' 12
    vanishes v =
      let d = q ∘∙ v
          E = suspMapπ'Hom {A = S₊∙ 10} 10
          a = Degree.degree 10 d
      in cong ∣_∣₂ (sym (∘∙-assoc q v (η 8)))
        ∙ StableRight.degree-on-left 1 8 d (η 8)
        ∙ sym (homPresℤ· E ∣ η 7 ∣₂ a)
        ∙ cong (fst E) (sym (Degree.on-right 10 (η 7) d)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 7) q v) ∙ cong (_∘∙ v) consecutive
            ∙ constantPointed≡ (const∙ _ _ ∘∙ v) refl))
        ∙ IsGroupHom.pres1 (snd E)

    twice : (v : S₊∙ 11 →∙ C) → pos 2 ℤ[ B ]· ∣ v ∘∙ η 8 ∣₂ ≡ 1π' 12
    twice v =
      let post = π'∘∙Hom 11 v
      in sym (homPresℤ· post ∣ η 8 ∣₂ (pos 2)) ∙ cong (fst post) (EnhancedDegrees.first 8 _)
        ∙ IsGroupHom.pres1 (snd post)

    recover : (D : C →∙ S₊∙ 9) → Di D → (y : fst Y) →
      pos 2 ℤ[ Y ]· y ≡ fst (π'∘∙Hom 11 D) (fst j y)
    recover D p = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      sym (PostDouble.Range.action 3 4 ∣ u ∣₂)
      ∙ cong ∣_∣₂ (cong (_∘∙ u) (sym p) ∙ ∘∙-assoc D i u)

    -- Lifting a two-torsion element gives a class killed by four,
    -- hence divisible by six in the cyclic group of order 24.
    four : (y : fst Y) → pos 2 ℤ[ B ]· fst j y ≡ 1π' 12 → pos 4 ℤ[ Y ]· y ≡ 1π' 12
    four y h = T.rec (ST.squash₂ _ _) (λ { (D , p) →
      let post = π'∘∙Hom 11 D
      in multiply Y y 2 2 ∙ cong (pos 2 ℤ[ Y ]·_) (recover D p y)
        ∙ sym (homPresℤ· post (fst j y) (pos 2)) ∙ cong (fst post) h
        ∙ IsGroupHom.pres1 (snd post) }) exists

abstract
  even : (y : fst Y) → pos 2 ℤ[ B ]· fst j y ≡ 1π' 12 → H.Half y
  even y h = Cyclic.divide 11 2 refl y
    (multiply Y y 3 4 ∙ cong (pos 3 ℤ[ Y ]·_) (four y h) ∙ rUnitℤ· Y (pos 3))

  lifts : (v : S₊∙ 11 →∙ C) → T.∥ Σ[ y ∈ fst Y ] H.Half y × (fst j y ≡ ∣ v ∘∙ η 8 ∣₂) ∥₁
  lifts v = T.map (λ { (y , p) → y , even y (cong (pos 2 ℤ[ B ]·_) p ∙ twice v) , p })
    (A.image 11 (5 , refl) ∣ v ∘∙ η 8 ∣₂ (vanishes v))

EvenProducts : Type₀
EvenProducts = (y : S₊∙ 12 →∙ S₊∙ 9) → H.Half ∣ y ∣₂ →
  ∣ i ∘∙ (y ∘∙ σ 3) ∣₂ ≡ 1π' 19

private
  abstract
    right : EvenProducts → (y : fst Y) → H.Half y →
      ST.map (_∘∙ σ 3) (fst j y) ≡ 1π' 19
    right kill = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ y h →
      cong ∣_∣₂ (∘∙-assoc i y (σ 3)) ∙ kill y h

    commute : ∣ suspMap 17 (σ 1 ∘∙ η 14) ∣₂ ≡ ∣ η 8 ∘∙ σ 3 ∣₂
    commute = cong (fst (suspMapπ'Hom {A = S₊∙ 10} 17)) (sym EtaSigma.commute)
      ∙ cong ∣_∣₂ (suspend-composite-at 10 17 (η 7) (σ 2))

abstract
  finish : EvenProducts → (v : S₊∙ 11 →∙ C) →
    ∣ v ∘∙ suspMap 17 (σ 1 ∘∙ η 14) ∣₂ ≡ 1π' 19
  finish kill v = cong (fst (π'∘∙Hom 18 v)) commute
    ∙ cong ∣_∣₂ (sym (∘∙-assoc v (η 8) (σ 3)))
    ∙ T.rec (ST.squash₂ _ _) (λ { (y , h , p) →
      cong (ST.map (_∘∙ σ 3)) (sym p) ∙ right kill y h }) (lifts v)
