{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyThirteenBinary where

-- The two axes of the eighth stem inject under P₁₃. An involution
-- lifting W₁₄(120σ) supplies a third axis, killed one step later.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module SeparatedProduct where
  -- Independent families can be combined whenever a homomorphism
  -- kills one and detects the other. The target need not be finite.
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemSeven.TorsionTransfer using (Comm)
  open import CyclicStabilization using (combine)
  open IsGroupHom

  module Along {U V A B : Group₀} (c : Comm A)
    (i : GroupHom U A) (j : GroupHom V A) (p : GroupHom A B)
    (mono : isInjective i) (zero : (u : fst U) → isInKer p (fst i u))
    (read : isInjective (compGroupHom j p)) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
    map = combine c i j

    abstract
      injective : isInjective map
      injective (u , v) t = ≡-× (mono u s) r
        where
        r : v ≡ GroupStr.1g (snd V)
        r = read v (sym (Y.·IdL _) ∙ cong (Y._· fst p (fst j v)) (sym (zero u))
          ∙ sym (pres· (snd p) (fst i u) (fst j v)) ∙ cong (fst p) t ∙ pres1 (snd p))
        s : isInKer i u
        s = sym (X.·IdR _) ∙ cong (fst i u X.·_) (sym (pres1 (snd j)) ∙ cong (fst j) (sym r)) ∙ t

open import Cubical.Foundations.Equiv using (_≃_; invEquiv; compEquiv; idEquiv; invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; fone; fzero; factorEquiv)
open import Cubical.Data.Unit using (tt)
open import StableStems.Range using (module Stem)
open import Cubical.Data.Sigma using (_×_; ≃-×; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period; both)
open import ThreeByThree using (send; Period)
open import EighthClassification using (eighth-stem)
open import TwentyRimBound using (A; c; E₁₃; E₁₄; P₁₃; P₁₄; module B; thirteen; fourteen)
open import TwentyRimTransfer using (module X; module Y)
open import TwentyFourteenBinary using (module Size; Long)
import TwentyFourteenBinary as D
import TwentyThirteenInput as R
import BinaryBlock

import BinaryFullKernel
open IsGroupHom

Plane = C 2 ⊕ C 2
ShortAxes = Plane ⊕ C 2
Model = ShortAxes ⊕ C 8
Binary = Torsion.group (A 13) (c 13) 8
up = compGroupHom E₁₃ E₁₄
Raised = Σ[ z ∈ fst (A 13) ] Period 2 (A 13) z × (fst E₁₃ z ≡ fst P₁₄ R.axis)
private
  module K = BinaryFullKernel.At (c 13) E₁₃ 15 4 Size.thirteen-low (B.image₁₃ fourteen)
  module G = GroupStr (snd (A 13))
  module H = GroupStr (snd (A 14))
  u = eighth-stem 15
  axes = compGroupHom (GroupEquiv→GroupHom u) P₁₃
  top : Fin 16
  top = 8 , tt

abstract
  monic : isInjective P₁₃
  monic = K.monic P₁₃ B.small (λ _ x _ → X.Current.preimage (4 , refl) (3 , refl) x)

  live : ¬ (fst P₁₄ R.axis ≡ H.1g)
  live t = snotz (cong fst (D.mono top
    (cong (fst P₁₄) (sym (multiply (Stem.G 7 18) R.F.generator 8 15)) ∙ t)))

  independent : isInjective axes
  independent k t = sym (retEq (fst u) k)
    ∙ cong (invEq (fst u)) (monic _ t ∙ sym (pres1 (snd u))) ∙ retEq (fst u) _

  vanish : (k : fst Plane) → isInKer E₁₃ (fst axes k)
  vanish k = X.Current.killed (fst (fst u) k)

module Added (b : Raised) where
  z = fst b
  private
    j = Generated.hom (A 13) z 1 (fst (snd b))
    h = compGroupHom j E₁₃

    abstract
      detected : isInjective h
      detected = ℤ/2-elim {A = λ k → isInKer h k → k ≡ fzero}
        (λ _ → refl)
        (λ p → Empty.rec (live (sym (cong (fst E₁₃) (G.·IdR z) ∙ snd (snd b)) ∙ p)))

      twice : (k : Fin 2) → isInKer up (fst j k)
      twice = ℤ/2-elim {A = λ k → isInKer up (fst j k)}
        (pres1 (snd (compGroupHom j up)))
        (cong (fst up) (G.·IdR z) ∙ cong (fst E₁₄) (snd (snd b)) ∙ Y.Current.killed R.axis)

  module U = SeparatedProduct.Along (c 13) axes j E₁₃ independent vanish detected
  open U public using (map; injective)

  abstract
    short : (k : fst ShortAxes) → Period 8 (A 13) (fst map k)
    short k = send {n = 8} map k
      (both {Plane} {C 2} 8 (both {C 2} {C 2} 8 (period 1 4) (period 1 4)) (period 1 4) k)

    killed : (k : fst ShortAxes) → isInKer up (fst map k)
    killed (a , i) = pres· (snd up) (fst axes a) (fst j i)
      ∙ cong₂ (GroupStr._·_ (snd (A 15))) (cong (fst E₁₄) (vanish a) ∙ pres1 (snd E₁₄))
        (twice i) ∙ GroupStr.·IdR (snd (A 15)) _

  module With (t : Long) where
    private
      labels : Fin 8 ≃ fst ShortAxes
      labels = compEquiv (invEquiv (factorEquiv {4} {2}))
        (≃-× (invEquiv (factorEquiv {2} {2})) (idEquiv _))
      module V = BinaryBlock.Split (c 13) up map injective killed
        (fst t) (fst (snd t)) (snd (snd t))
    open V.Full 3 8 (0 , refl) labels short thirteen public using (chart; exponent; first; last)
