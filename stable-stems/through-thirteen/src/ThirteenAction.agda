{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenAction where

-- The two columns of postcomposition S¹⁰ → S⁷ in degree twenty.
-- The middle generator of π₂₀(S¹⁰) comes from η₁₀ and so disappears
-- already on S⁷. The outer two columns are the marked Hopf products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspensionComposition using (iterate; module Post; raise)
open import TenthSuspensions using (A; E₉; onto-nine)
open import TenthUnstable as Ten using (β₁₀; μη₁₀; twenty-ten)
open import ThreeByThree using (send; Period)
open import ThirteenSeven using (A₇)
open import ThirteenAlphaBeta using (low; post)
open import ThirteenBinary using (νσν; by-ν; order)
open import LowProducts using (ν)
import NullHopf as H
import BetaOne as B
import StemSeven.EtaPre as Pre
import BetaSeven
open ST using (∣_∣₂)
open IsGroupHom

private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd (A 10))
  η₁₀ = raise 2 1 8 HopfMap

  opaque
    kills : (f : S₊∙ 10 →∙ S₊∙ 7) (x : π' 20 (S₊∙ 11)) →
      fst (π'∘∙Hom 19 f) (fst (π'∘∙Hom 19 η₁₀) x) ≡ X.1g
    kills f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (∘∙-assoc f η₁₀ g))
      ∙ cong (ST.map (_∘∙ g)) (isContr→isProp (fourth-stem 1) ∣ f ∘∙ η₁₀ ∣₂ (1π' 11))
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    scalar : (x : fst (A 9)) → fst post (fst E₉ x) ≡ pos 16 ℤ[ A₇ ]· fst by-ν (fst E₉ x)
    scalar = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let h = Pre.With.At.by g (S₊∙ 7) in
        cong (fst h) (B.α₁-class 2) ∙ homPresℤ· h ∣ ν 2 ∣₂ (pos 16)

    triple : (x : fst A₇) → Period 3 A₇ x → pos 16 ℤ[ A₇ ]· x ≡ x
    triple x p = cong (x X.·_) (multiply A₇ x 5 3 ∙ cong (pos 5 ℤ[ A₇ ]·_) p ∙ rUnitℤ· A₇ (pos 5))
      ∙ X.·IdR x

    binary : pos 3 ℤ[ A₇ ]· νσν ≡ νσν
    binary = cong (νσν X.·_) order ∙ X.·IdR νσν

opaque
  middle : (f : S₊∙ 10 →∙ S₊∙ 7) → isInKer (π'∘∙Hom 19 f) μη₁₀
  middle f = T.rec (X.is-set _ _) (λ { (x , q) →
    cong (fst (π'∘∙Hom 19 f)) (cong (fst E₉) (sym q) ∙ Post.natural 11 2 1 HopfMap 8 x)
      ∙ kills f (fst (iterate 11 2 8) x) }) Ten.image

  odd : fst by-ν β₁₀ ≡ low
  odd = sym (scalar Ten.β₉ ∙ triple (fst by-ν β₁₀)
    (send {n = 3} (compGroupHom (iterate 16 6 3) by-ν) BetaSeven.β₁ BetaSeven.three))

  even : isInKer post H.s₁₀
  even = scalar H.s₉ ∙ multiply A₇ νσν 8 2
    ∙ cong (pos 8 ℤ[ A₇ ]·_) order ∙ rUnitℤ· A₇ (pos 8)

private
  module Evaluate (f : S₊∙ 10 →∙ S₊∙ 7) where
    h = π'∘∙Hom 19 f
    opaque
      apply : (k : Fin 4) (i : Fin 2) (j : Fin 3) →
        fst h (fst (fst twenty-ten) (k , i , j)) ≡
          (pos (fst k) ℤ[ A₇ ]· (pos 3 ℤ[ A₇ ]· fst h H.s₁₀)) X.·
          (pos (fst j) ℤ[ A₇ ]· fst h β₁₀)
      apply k i j = cong (fst h) (Ten.ten k i j) ∙ pres· (snd h) _ _
        ∙ cong₂ X._·_ (homPresℤ· h (pos 3 ℤ[ A 10 ]· H.s₁₀) (pos (fst k))
            ∙ cong (pos (fst k) ℤ[ A₇ ]·_) (homPresℤ· h H.s₁₀ (pos 3)))
          (pres· (snd h) _ _
            ∙ cong₂ X._·_ (homPresℤ· h μη₁₀ (pos (fst i))
              ∙ cong (pos (fst i) ℤ[ A₇ ]·_) (middle f) ∙ rUnitℤ· A₇ (pos (fst i)))
              (homPresℤ· h β₁₀ (pos (fst j))) ∙ X.·IdL _)

opaque
  nu : (k : Fin 4) (i : Fin 2) (j : Fin 3) →
    fst by-ν (fst (fst twenty-ten) (k , i , j)) ≡
      (pos (fst k) ℤ[ A₇ ]· νσν) X.· (pos (fst j) ℤ[ A₇ ]· low)
  nu k i j = Evaluate.apply (ν 2) k i j
    ∙ cong₂ X._·_ (cong (pos (fst k) ℤ[ A₇ ]·_) binary) (cong (pos (fst j) ℤ[ A₇ ]·_) odd)

  alpha : (k : Fin 4) (i : Fin 2) (j : Fin 3) →
    fst post (fst (fst twenty-ten) (k , i , j)) ≡ pos (fst j) ℤ[ A₇ ]· low
  alpha k i j = Evaluate.apply (B.α₁ 2) k i j ∙ cong (X._· (pos (fst j) ℤ[ A₇ ]· low))
    (cong (pos (fst k) ℤ[ A₇ ]·_) (cong (pos 3 ℤ[ A₇ ]·_) even ∙ rUnitℤ· A₇ (pos 3))
      ∙ rUnitℤ· A₇ (pos (fst k))) ∙ X.·IdL _
