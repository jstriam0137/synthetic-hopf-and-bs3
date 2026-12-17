{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdAxes where

-- The James invariant distinguishes the two unstable axes.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import PrimaryProjection using (Source; lower)
open import PrimaryImage using (V; primary; E₆; E²; killed; binary)
open import PrimaryCosets using (Lifts; compare; from-five)
open import PrimaryEpsilon using (b; E₅; ε₆; read)
open import LowClassification using (thirteen-five)
open import SplitKernel using (Klein; a₁; a₂)
open import NineProducts using (sum)
open import MuClassification using (Candidate)
open import StableStems.Range using (module Stem)
open import CyclicStabilization using (combine)
open import SuspensionComposition using (iterate)
import PrimaryEpsilon
import PrimarySurvival
import PrimaryStable
import PrimaryBoundary
import PrimaryAtEight
import NineQuotient
import JamesTest
import FiveClassification
open IsGroupHom

up = iterate 13 2 10

module At (c : Candidate) (u : fst V) (r : Lifts u) (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = PrimaryEpsilon.On h p
  module D = PrimaryStable.At c
  X = fst primary ε₆
  Y = fst primary u
  module L = Generated Source X 1 (binary ε₆)
  module R = Generated Source Y 1 (binary u)
  axes : GroupHom Klein Source
  axes = combine (π'-comm 12 {A = S₊∙ 3}) L.hom R.hom
  private
    module A = GroupStr (snd Source)
    module B = GroupStr (snd V)
    module G = GroupStr (snd (Stem.G 9 0))
    W = π'Gr 13 (S₊∙ 5)
    module F = GroupStr (snd W)
    e = NineQuotient.at-eleven c
    abstract
      high : fst (fst e) a₂ ≡ fst (fst e) a₁ G.· fst PrimaryStable.stable (fst read u)
      high = sum c ∙ cong (fst (fst e) a₁ G.·_) (sym (PrimaryStable.lifted u r))

      other : (¬ isInKer J.H Y) × (¬ (fst J.H Y ≡ b))
      other = D.P.avoid (fst J.H Y) (fst read u) high
        (cong (PrimaryStable.Axis.project (Stem.G 9 0) e) (PrimarySurvival.On.stable h p u))

      same : (v w : fst V) → fst E₆ v ≡ fst E₆ w → fst primary v ≡ fst primary w
      same v w t = cong (fst (compGroupHom (π'∘∙Hom 14 PrimaryBoundary.W.w) lower)) t

      bottom : (v : fst V) → isInIm from-five (fst E₆ v) → isInIm L.hom (fst primary v)
      bottom v = T.map λ { (w , t) → invEq (fst thirteen-five) w ,
        step (invEq (fst thirteen-five) w) ∙ cong (fst (compGroupHom E₅ primary)) (secEq (fst thirteen-five) w)
        ∙ same (fst E₅ w) v t }
        where
        step : (i : Fin 2) → L.map i ≡ fst primary (fst E₅ (fst (fst thirteen-five) i))
        step (0 , _) = sym (cong (fst (compGroupHom E₅ primary)) (pres1 (snd thirteen-five))
          ∙ pres1 (snd (compGroupHom E₅ primary)))
        step (1 , _) = A.·IdR _
        step (2 , ())

      spans : (v : fst V) → isInIm axes (fst primary v)
      spans v = T.rec T.squash₁ (Sum.rec
        (λ q → T.map (λ { (i , t) → (i , fzero) , A.·IdR _ ∙ t }) (bottom v q))
        (λ q → T.map (λ { (i , t) → (i , fone) ,
          cong₂ A._·_ (t ∙ pres· (snd primary) v (B.inv u)
            ∙ cong (fst primary v A.·_) (presinv (snd primary) u)) (A.·IdR Y)
          ∙ sym (A.·Assoc _ _ _) ∙ cong (fst primary v A.·_) (A.·InvL _) ∙ A.·IdR _ })
          (bottom (v B.· B.inv u) q))) (compare u r v)

  abstract
    detects : isInjective (compGroupHom axes J.H)
    detects ((0 , _) , (0 , _)) t = ≡-× (toℕ-injective refl) (toℕ-injective refl)
    detects ((1 , _) , (0 , _)) t = Empty.rec (PrimaryEpsilon.nonzero
      (sym J.value ∙ cong (fst J.H) (sym (A.·IdR _ ∙ A.·IdR X)) ∙ t))
    detects ((0 , _) , (1 , _)) t = Empty.rec (fst other
      (cong (fst J.H) (sym (A.·IdL _ ∙ A.·IdR Y)) ∙ t))
    detects ((1 , _) , (1 , _)) t = Empty.rec (snd other
      (GroupTheory.·CancelL W b (cong (F._· fst J.H Y) (sym J.value)
        ∙ sym (pres· (snd J.H) X Y)
        ∙ cong (fst J.H) (sym (cong₂ A._·_ (A.·IdR X) (A.·IdR Y))) ∙ t
        ∙ sym (cong (b F.·_) (sym (F.·IdR b)) ∙ FiveClassification.exponent b))))

    cover : (n : ℕ) (x : fst Source) → Period (2 ^ n) Source x → isInKer up x → isInIm axes x
    cover n x t q = T.rec T.squash₁ (λ { (v , s) → subst (isInIm axes) s (spans v) })
      (transport (PrimaryAtEight.stable-kernel n x t) q)

    injective : isInjective axes
    injective i q = detects i (cong (fst J.H) q ∙ pres1 (snd J.H))

    reflect : (n : ℕ) (x : fst Source) → Period (2 ^ n) Source x → isInKer up x → isInKer J.H x → x ≡ A.1g
    reflect n x t q j = T.rec (A.is-set _ _) (λ { (i , s) →
      sym s ∙ cong (fst axes) (detects i (cong (fst J.H) s ∙ j)) ∙ pres1 (snd axes) }) (cover n x t q)
