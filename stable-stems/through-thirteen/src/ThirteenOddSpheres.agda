{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenOddSpheres where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.Algebra.Group.Morphisms using (bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import StemThree.CyclicPower using (module Generated)
open import SuspensionComposition using (iterate)
open import ThirteenJames using (Stable; E₁₄)
open import ThirteenPrimary using (C₃)
open import ThirteenOdd using (sc)
open import ThirteenOddKernels using (Reflect)
open import AlphaBetaSubgroup using (module StableAxis; αβ)
import ThirteenFive as F
import AlphaBetaFive as B
import AlphaBetaRise
import ThirteenSeven as S
import SixthReflection as R
import ThirteenKernel as K
import ThirteenOddKernels as Test
import ThirteenOddSurjection as O

private
  module Y = GroupStr (snd Stable)
  abstract
    sign : fst F.stabilize B.second ≡ Y.inv αβ
    sign = cong (fst F.stabilize) (sym B.on-first) ∙ AlphaBetaRise.stable

-- Normalize the generator by requiring that its stabilization be
-- the chosen positive product. This is the negative of the suspension
-- of the explicit product on S⁵, with our choices for β₁.
module At {G : Group₀} (c : Comm G) (h : GroupHom F.A G)
    (f : GroupHom G Stable) (reflect : Reflect f)
    (agreement : fst f (fst h B.second) ≡ fst F.stabilize B.second) where
  module Odd = Torsion G c 3
  private module X = GroupStr (snd G)
  generator : fst G
  generator = X.inv (fst h B.second)
  abstract
    projects : fst f generator ≡ αβ
    projects = presinv (snd f) (fst h B.second)
      ∙ cong Y.inv (agreement ∙ sign) ∙ GroupTheory.invInv Stable αβ
    three : Period 3 G generator
    three = presinv (snd Odd.scale) (fst h B.second) ∙ cong X.inv (send {n = 3} h B.second B.three)
      ∙ GroupTheory.inv1g G
    odd : (n : ℕ) (x : fst G) → Period (suc (2 · n)) G x → Period 3 G x
    odd n x t = reflect n _ (times G 3 (suc (2 · n)) x t)
      (homPresℤ· f x (pos 3) ∙ O.period _ (O.odd n _ (send {n = suc (2 · n)} f x t)))

  private
    module A = Generated G generator 2 three
    into : GroupHom C₃ Odd.group
    into = (λ a → fst A.hom a , times G (fst a) 3 generator three) ,
      makeIsGroupHom (λ a b → kerGroup≡ Odd.scale (pres· (snd A.hom) a b))

    abstract
      value : (a : fst C₃) → fst f (fst A.hom a) ≡ fst StableAxis.hom a
      value a = homPresℤ· f generator (pos (fst a)) ∙ cong (pos (fst a) ℤ[ Stable ]·_) projects

      mono : isInjective into
      mono a p = StableAxis.injective {a} {GroupStr.1g (snd C₃)}
        (sym (value a) ∙ cong (fst f) (cong fst p) ∙ pres1 (snd f) ∙ sym (pres1 (snd StableAxis.hom)))

      equal : (x y : fst G) → Period 3 G x → Period 3 G y → fst f x ≡ fst f y → x ≡ y
      equal x y u v p = GroupTheory.·CancelR G (X.inv y)
        (reflect 1 (x X.· X.inv y)
          (pres· (snd Odd.scale) x _ ∙ cong₂ X._·_ u (presinv (snd Odd.scale) y ∙ cong X.inv v)
            ∙ X.·InvR _)
          (pres· (snd f) x _ ∙ cong₂ Y._·_ p (presinv (snd f) y) ∙ Y.·InvR _)
          ∙ sym (X.·InvR y))

      onto : isSurjective into
      onto (x , t) = T.map (λ { (a , p) → a , kerGroup≡ Odd.scale
        (equal (fst A.hom a) x (snd (fst into a)) t (value a ∙ p)) })
        (O.coordinate _ (O.odd 1 _ (send {n = 3} f x t)))

  chart : GroupEquiv C₃ Odd.group
  chart = BijectionIsoToGroupEquiv (bijIso into mono onto)

  marked : fst (fst (fst chart) (1 , tt)) ≡ generator
  marked = X.·IdR generator

module Five = At (π'-comm 16 {A = S₊∙ 5}) (iterate 17 4 0)
  F.stabilize Test.five refl
module Six = At (π'-comm 17 {A = S₊∙ 6}) (iterate 17 4 1)
  F.above Test.six refl
module Seven = At (π'-comm 18 {A = S₊∙ 7}) (iterate 17 4 2)
  S.stabilize Test.seven refl
module Eight = At (π'-comm 19 {A = S₊∙ 8}) (iterate 17 4 3)
  (iterate 20 7 7) Test.eight refl
module Nine = At (π'-comm 20 {A = S₊∙ 9}) (iterate 17 4 4)
  K.rise Test.nine refl
module Ten = At (π'-comm 21 {A = S₊∙ 10}) (iterate 17 4 5)
  (iterate 22 9 5) Test.ten refl
module Eleven = At (π'-comm 22 {A = S₊∙ 11}) (iterate 17 4 6)
  (iterate 23 10 4) Test.eleven refl
module Twelve = At (π'-comm 23 {A = S₊∙ 12}) (iterate 17 4 7)
  (iterate 24 11 3) Test.twelve refl
module Thirteen = At (π'-comm 24 {A = S₊∙ 13}) (iterate 17 4 8)
  (iterate 25 12 2) Test.thirteen refl
module Fourteen = At (π'-comm 25 {A = S₊∙ 14}) (iterate 17 4 9)
  E₁₄ Test.fourteen refl
