{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixHopfParity where

-- The integral H invariant at S⁶ has even degree on π₁₁.
-- Consequently in π₁₇ it kills the entire suspension kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.Data.Empty
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import UnstableClient using (nine-five)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import FibreCohomology using (down)
open import SixFibreDetection using (detect)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import SixFibre
import SixJames
import SixClassification
import LoopHopf
import SixthImage
import BinaryRead
import StemSeven.EtaPre as Pre
open IsGroupHom
open ST using (∣_∣₂)

module L = LoopHopf.Between (S₊∙ 5) (S₊∙ 10)
I₁₁ = π'Gr 10 (S₊∙ 11)
id₁₁ = ∣ idfun∙ (S₊∙ 11) ∣₂
B = π'Gr 8 (S₊∙ 5)

private
  e = degree-basis 10
  abstract
    span : (x : fst I₁₁) → Σ[ n ∈ ℤ ] n ℤ[ I₁₁ ]· id₁₁ ≡ x
    span x = z , cong (z ℤ[ I₁₁ ]·_) (sym (degree-basis-at-one 10))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (pos 1) z)
      ∙ cong (fst (fst e)) (rUnitℤ·ℤ z) ∙ secEq (fst e) x
      where
      z : ℤ
      z = invEq (fst e) x

    two : (x : fst B) → pos 2 ℤ[ B ]· x ≡ 1π' 9
    two = Chart.period 1 B nine-five

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  module D = SixFibre.On h (fst p)
  module C = SixClassification.On h p
  module G = D.G
  module Image = SixFibre.Along D.j
  private
    connect = isConnectedSubtr 3 6 D.second
    abstract
      twelve : isContr (π' 12 G.fib)
      twelve = detect 11 G.fib connect (λ A → down A 12 (down A 13 (D.acyclic C.comparison A)))
      nine : isContr (π' 9 G.fib)
      nine = detect 8 G.fib connect (λ A → down A 9 (down A 10 (down A 11
        (down A 12 (down A 13 (D.acyclic C.comparison A))))))
      eight : isContr (π' 8 G.fib)
      eight = detect 7 G.fib connect (λ A → down A 8 (down A 9 (down A 10 (down A 11
        (down A 12 (down A 13 (D.acyclic C.comparison A)))))))

  module Low = L.Degree h D.j (λ _ → refl) 8 (Image.inclusion 7 eight nine)
  module Mid = L.Degree h D.j (λ _ → refl) 12 (Image.inclusion 11 twelve (D.thirteen C.comparison))
  module High = L.With h D.j (λ _ → refl) 15
  module Test = BinaryRead.On id₁₁ span Low.boundary

  abstract
    twice : isInIm (L.H h 9) (pos 2 ℤ[ I₁₁ ]· id₁₁)
    twice = Low.hit _ (homPresℤ· Low.boundary id₁₁ (pos 2) ∙ two _)

    detects : ¬ isInKer Low.boundary id₁₁
    detects = Test.detects λ z → T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , t) →
      fzero≠fone {k = 0} (sym (retEq (fst nine-five) (0 , tt)) ∙ cong (invEq (fst nine-five))
        (pres1 (snd nine-five) ∙ sym (z v) ∙ t) ∙ retEq (fst nine-five) (1 , tt)) })
      (Low.previous (fst (fst nine-five) (1 , tt)) (isContr→isProp (fourth-stem 0) _ _))

  private
    abstract
      killed : (a : S₊∙ 11 →∙ S₊∙ 6) → (z : π' 17 (S₊∙ 11)) →
        isInKer (L.H h 15) (fst (π'∘∙Hom 16 a) z)
      killed a z = subst (λ y → isInKer (L.H h 15) (fst (π'∘∙Hom 16 a) y))
        (secEq (fst (Stem.step 6 2)) z)
        (on-source (invEq (fst (Stem.step 6 2)) z))
        where
        on-source : (v : fst (Stem.G 6 2)) →
          isInKer (L.H h 15) (fst (π'∘∙Hom 16 a) (fst (fst (Stem.step 6 2)) v))
        on-source = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          L.Right.natural 15 9 v h ∣ a ∣₂
          ∙ Test.transfer detects (two _) (Pre.With.At.by v (S₊∙ 11))
            (Chart.period 1 _ (sixth-stem 3) _) _ (Low.following ∣ a ∣₂)

  abstract
    kernel : (x : π' 17 (S₊∙ 6)) → isInKer (suspMapπ'Hom 16) x → isInKer (L.H h 15) x
    kernel x q = T.rec (ST.squash₂ _ _) (λ { (z , s) →
      cong (fst (L.H h 15)) (sym s) ∙ killed SixthImage.W.w z }) (SixthImage.trace x q)
