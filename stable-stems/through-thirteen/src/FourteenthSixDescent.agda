{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthSixDescent where

-- The first James invariant is binary in this degree. Inside its
-- kernel, the remaining obstruction lies in the third-stem image
-- of the bottom cell of the mod-three Moore comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import LowProducts using (module StableRight)
open import EighthClassification using (C₂; Klein; eighth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (H; module Source; module Target)
open import SevenRestriction using (encode; u; letter; one)
import JamesCupLift
import SixthFibre
import SixthFibreCover
open IsGroupHom
open S using (∣_∣₂)

A₆ = π'Gr 19 (S₊∙ 6)
A₇ = π'Gr 20 (S₊∙ 7)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 19

private
  module Cup = JamesCupLift.At 4
  module Bit = Chart 1 C₂ idGroupEquiv
  e = eighth-stem 3

  abstract
    plane : (v : fst Klein) → Period 2 Klein v
    plane (i , j) = ΣPathP (Bit.period i , Bit.period j)

    two : (x : fst (Stem.G 8 3)) → Period 2 (Stem.G 8 3) x
    two x = subst (Period 2 (Stem.G 8 3)) (secEq (fst e) x)
      (send {n = 2} (GroupEquiv→GroupHom e) _ (plane (invEq (fst e) x)))

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F)
  module R = SixthFibreCover.At h p
  include = G.A→B 19
  project = compGroupHom (F.fib→A 19) (Source.up 19)
  out = G.B→fib 18
  Middle = π'Gr 19 F.fib

  private
    abstract
      bottom : (v : S₊∙ 16 →∙ G.fib) (z : π' 19 (S₊∙ 16)) →
        Period 3 R.H (fst (π'∘∙Hom 18 v) z)
      bottom v = S.elim (λ _ → S.isSetPathImplicit) λ g →
        send {n = 3} (StableRight.precompose 3 11 g G.fib) ∣ v ∣₂ (R.three ∣ v ∣₂)

      square : (x : fst A₆) → fst E₆ x ≡ fst project (fst include x)
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 19 f)
        ∙ cong (fst (Source.up 19)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

  abstract
    obstruction : (x : fst R.H) → Period 3 R.H x
    obstruction x = T.rec (S.squash₂ _ _) (λ { (v , q) → T.rec (S.squash₂ _ _)
      (λ { (z , l) → cong (pos 3 ℤ[ R.H ]·_) (sym l) ∙ bottom v z }) q }) (R.cover x)

    lift-three : (y : fst Middle) → isInIm include (pos 3 ℤ[ Middle ]· y)
    lift-three y = G.Ker-B→fib⊂Im-A→B 18 _
      (homPresℤ· out y (pos 3) ∙ obstruction (fst out y))

    exact : (x : fst A₇) → isInKer (H h 19) x → isInIm project x
    exact x q = T.map (λ { (v , t) → v , cong (fst (Source.up 19)) t ∙ Iso.sec (fst (Source.adj 19)) x })
      (F.Ker-A→B⊂Im-fib→A 19 (fst (Source.down 19) x)
        (isoFunInjective (fst (Target.adj 19)) _ _ (q ∙ sym (pres1 (snd (Target.up 19))))))

    kills : (x : fst A₆) → isInKer (H h 19) (fst E₆ x)
    kills x = cong (fst (H h 19)) (square x)
      ∙ cong (λ z → fst (Target.up 19) (fst (F.A→B 19) z)) (Iso.ret (fst (Source.adj 19)) _)
      ∙ cong (fst (Target.up 19)) (F.Im-fib→A⊂Ker-A→B 19 _ T.∣ fst include x , refl ∣₁)
      ∙ pres1 (snd (Target.up 19))

    triple : (x : fst A₇) → isInKer (H h 19) x → isInIm E₆ (pos 3 ℤ[ A₇ ]· x)
    triple x q = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (z , l) → z , square z ∙ cong (fst project) l ∙ homPresℤ· project v (pos 3)
        ∙ cong (pos 3 ℤ[ A₇ ]·_) t }) (lift-three v) }) (exact x q)

    six : (x : fst A₇) → isInIm E₆ (pos 6 ℤ[ A₇ ]· x)
    six x = subst (isInIm E₆) (sym (multiply A₇ x 3 2))
      (triple _ (homPresℤ· (H h 19) x (pos 2) ∙ two (fst (H h 19) x)))

abstract
  six : (x : fst A₇) → isInIm E₆ (pos 6 ℤ[ A₇ ]· x)
  six x = T.rec T.squash₁ (λ { (h , p) → At.six h p x }) (Cup.extension encode one u letter)
