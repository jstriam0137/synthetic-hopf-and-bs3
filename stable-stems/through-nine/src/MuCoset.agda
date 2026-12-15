{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuCoset where

-- Interpret the recovered bracket in the sphere spectrum. Its left
-- variation is zero, and its right variation is exactly multiplication
-- by η on degree eight, with all classes at cutoff nine.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; ·π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open SpectrumCharts.Products using (image; zero-class)
open import SpectrumPairings using (read; read-class)
open import NineSpectrum using (module EtaLeft; η; commute)
open import NineSpectrumImage using (multiply)
open import NinthStemCandidate public using (Candidate; exists; module Bracket)
open import NinthStemCandidate using (left; middle; right)
import LowProducts as P
import HigherStems.TodaNullVariation as V
import StemSeven.EtaPre as Pre
import MuVariation
import MuPeriod

class : Candidate → fst (G 9 0)
class c = image 9 0 (fst c)

private
  module A = GroupStr (snd (G 9 0))
  module L = V.For left middle right
  module R = MuVariation.Right {n = 18} {C = S₊∙ 12} (fst left) middle right
    (isConnectedSubtr 3 9 (sphereConnected 11))
  X = G 8 1
  Z = G 9 0
  j = fst (from-base 9 0)
  post = π'∘∙Hom 19 left
  e : GroupEquiv X (Stem.G 8 2)
  e = compGroupEquiv (read 8 1 1) (Stem.step 8 1)
  t = fst e

  abstract
    post-η : (y : fst X) → image 9 0 (fst post (fst t y)) ≡ fst multiply y
    post-η y = sym (proof y (fst (fst (read 8 1 1)) y) refl) ∙ commute y
      where
      proof : (z : fst X) (x : fst (Stem.G 8 1)) → fst (fst (read 8 1 1)) z ≡ x →
        EtaLeft.product η z ≡ image 9 0 (fst post (fst (fst (Stem.step 8 1)) x))
      proof z = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → A.is-set _ _ _ _))
        (λ f p → EtaLeft.evaluate η z (P.η 8) f (read-class 1 8 8 (P.η 0)) p)

    same-left : (p p′ : Bracket.LeftNull) (q : Bracket.RightNull) →
      Bracket.value (p , q) ≡ Bracket.value (p′ , q)
    same-left p p′ q = L.left-variation p p′ q
      (cong ∣_∣₂ (cong (L.left-difference p p′ ∘∙_) (Pre.With.to-normal right))
        ∙ MuPeriod.outer ∣ L.left-difference p p′ ∣₂)

abstract
  twice : (c : Candidate) → pos 2 ℤ[ Z ]· class c ≡ zero-class 9 0
  twice c = sym (homPresℤ· (GroupEquiv→GroupHom (from-base 9 0)) (fst c) (pos 2))
    ∙ cong (image 9 0) (MuPeriod.two c) ∙ IsGroupHom.pres1 (snd (from-base 9 0))

  difference : (c d : Candidate) →
    PT.∥ Σ[ y ∈ fst X ] class d ≡ class c A.· fst multiply y ∥₁
  difference (x , m) (z , n) = PT.map2 (λ { ((p , q) , a) ((p′ , q′) , b) →
    let v = ∣ L.right-difference q q′ ∣₂
        y = invEq t v in y ,
      cong (image 9 0) (sym b ∙ same-left p′ p q′ ∙ R.difference p q q′
        ∙ cong (λ w → ·π' 19 w (fst post v)) a)
      ∙ IsGroupHom.pres· (snd (from-base 9 0)) x (fst post v)
      ∙ cong (image 9 0 x A.·_) (cong (λ w → image 9 0 (fst post w)) (sym (secEq t v))
        ∙ post-η y) }) m n

  translate : (c : Candidate) (y : fst X) →
    PT.∥ Σ[ d ∈ Candidate ] class d ≡ class c A.· fst multiply y ∥₁
  translate (x , m) y = PT.map (λ { ((p , q) , a) →
    let w = fst post (fst t y)
        h : Bracket.Member (·π' 19 x w)
        h = subst Bracket.Member (cong (λ z → ·π' 19 z w) a)
          (all p q (fst t y))
    in (·π' 19 x w , h) , IsGroupHom.pres· (snd (from-base 9 0)) x w
        ∙ cong (image 9 0 x A.·_) (post-η y) }) m
    where
    all : (p : Bracket.LeftNull) (q : Bracket.RightNull) (v : fst (Stem.G 8 2)) →
      Bracket.Member (·π' 19 (Bracket.value (p , q)) (fst post v))
    all p q = ST.elim (λ _ → isProp→isSet PT.squash₁) (R.realize p q)
