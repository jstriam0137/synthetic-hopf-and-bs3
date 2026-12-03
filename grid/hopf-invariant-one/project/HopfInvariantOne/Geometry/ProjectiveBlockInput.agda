{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockInput where

-- The sum is formed on the genuine classifying space. Its classified
-- pullback splits on primitive classes, including the empty family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomFun; coHomHom; _+ₕ_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Geometry.ProjectiveBlockProducts as Blocks
import HopfInvariantOne.Geometry.EMAdmissiblePrimitive as Prim
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Read
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

module Classified (Z : Type₀) (n : ℕ) where
  module P = Prim.At n using (X; Primitive; pull; module U)
  module T = Read.At.Test Z n using (pull; graded)
  private
    setClass : isSet (Mon.At.P.Class Z)
    setClass = isSetΣ isSetℕ (λ _ → ST.squash₂)
  unit : (u : coHom n ℤ/2 Z) → T.graded u (Mon.At.P.one P.X) ≡ Mon.At.P.one Z
  unit = ST.elim (λ _ → isProp→isSet (setClass _ _)) (λ _ → refl)
  product : (u : coHom n ℤ/2 Z) (v w : P.U.C.Class) →
    T.graded u (Mon.At.raw P.X v w) ≡ Mon.At.raw Z (T.graded u v) (T.graded u w)
  product u v w = ST.elim {B = λ x → T.graded x (Mon.At.raw P.X v w) ≡ Mon.At.raw Z (T.graded x v) (T.graded x w)}
    (λ _ → isProp→isSet (setClass _ _)) (λ f → Tag.Tag.pull-raw Z f v w) u
  action : (v : P.U.C.Class) → P.Primitive v → AbGroupHom (coHomGr n ℤ/2 Z) (coHomGr (v .fst) ℤ/2 Z)
  action (d , v) p .fst u = T.pull u d .fst v
  action (d , v) p .snd = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → P.pull f g (d , v) p))

module At (Y : Type₀) (n : ℕ) (u : coHom n ℤ/2 Y) where
  module P = Prim.At n using (X; Primitive; module U)
  Z = Blocks.Blocks Y
  module Test (b : ℕ) = Read.At.Test (Z b) n using (pull; graded)
  module Single = Read.At.Test Y n using (pull; graded)
  module S (b d : ℕ) = Sum.Summation (coHomGr d ℤ/2 (Z b)) using (sumFin; sum-cong)
  by-axis : ∀ {b} → F.Fin b → coHom n ℤ/2 (Z b)
  by-axis i = coHomFun n (Blocks.axis Y i) u
  total : (b : ℕ) → coHom n ℤ/2 (Z b)
  total b = S.sumFin b n b by-axis
  pull : (b d : ℕ) → AbGroupHom (coHomGr d ℤ/2 P.X) (coHomGr d ℤ/2 (Z b))
  pull b = Test.pull b (total b)
  graded : (b : ℕ) → P.U.C.Class → Mon.At.P.Class (Z b)
  graded b = Test.graded b (total b)
  unit : (b : ℕ) → graded b (Mon.At.P.one P.X) ≡ Mon.At.P.one (Z b)
  unit b = Classified.unit (Z b) n (total b)
  product : (b : ℕ) (v w : P.U.C.Class) →
    graded b (Mon.At.raw P.X v w) ≡ Mon.At.raw (Z b) (graded b v) (graded b w)
  product b = Classified.product (Z b) n (total b)
  component : ∀ {b} → F.Fin b → (d : ℕ) → AbGroupHom (coHomGr d ℤ/2 P.X) (coHomGr d ℤ/2 (Z b))
  component i d = compGroupHom (Single.pull u d) (coHomHom {G = ℤ/2} d (Blocks.axis Y i))
  private
    natural : ∀ {b} (i : F.Fin b) (d : ℕ) (c : coHom d ℤ/2 P.X) →
      Test.pull b (by-axis i) d .fst c ≡ component i d .fst c
    natural {b} i d c = ST.elim {B = λ x → Test.pull b (coHomFun n axis x) d .fst c ≡
      coHomFun d axis (Single.pull x d .fst c)} (λ _ → ST.isSetPathImplicit)
      (λ f → ST.elim {B = λ w → coHomFun d (λ z → f (axis z)) w ≡ coHomFun d axis (coHomFun d f w)}
        (λ _ → ST.isSetPathImplicit) (λ _ → refl) c) u
      where axis = Blocks.axis Y i
  splits : (b : ℕ) (v : P.U.C.Class) → P.Primitive v →
    pull b (v .fst) .fst (v .snd) ≡ S.sumFin b (v .fst) b (λ i → component i (v .fst) .fst (v .snd))
  splits b v p = Sum.HomSummation.preserves-sum (Classified.action (Z b) n v p) b by-axis
    ∙ S.sum-cong b (v .fst) b _ _ (λ i → natural i (v .fst) (v .snd))
