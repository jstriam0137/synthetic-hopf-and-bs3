{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains where

-- Ordered words of the actual primitive exterior functionals define
-- genuine normalized bar cocycles. The proof checks every actual face:
-- the coefficient face vanishes under augmentation, and every internal
-- product is killed by the appropriate primitive functional.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Primitive
import HopfInvariantOne.Algebra.ExteriorNormalizedResolution as Resolution
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.ExteriorNormalizedHomotopyFaces as HomotopyFaces
import HopfInvariantOne.Algebra.ResolutionDualCohomology as Dual
import HopfInvariantOne.Algebra.LinearHomGroup as LinearHom

module Construction (n : ℕ) where
  module Res = Resolution.Construction n
  module C = Res.C
  module N = Res.N
  private
    module BS = CommRingStr (BoolCR .snd)
    module BT = RingTheory (CommRing→Ring BoolCR)
    module Free (q : ℕ) = FM.Construction Res.R (N.Word q)

  Word : ℕ → Type₀
  Word zero = Unit
  Word (suc q) = Fin.Fin n × Word q

  factors : (q : ℕ) → Word q → N.Word q
  factors zero tt = tt
  factors (suc q) (i , w) = Primitive.atom n i , factors q w

  value : (q : ℕ) → Word q → N.Word q → Bool
  value zero tt tt = true
  value (suc q) (i , w) (a , v) = BS._·_ (Primitive.linear n i .fst (Squarefree.monomial n (a .fst))) (value q w v)

  cochain : (q : ℕ) → Word q → LeftModuleHom (N.At.Free q) Res.K
  cochain q w = Free.extend q Res.K (value q w)

  cochain-generator : (q : ℕ) (w : Word q) (v : N.Word q)
    → cochain q w .fst (N.At.generator q v) ≡ value q w v
  cochain-generator q w = Free.extend-on-generator q Res.K (value q w)

  cochain-coefficient : (q : ℕ) (w : Word q) (v : N.Word q) (r : Res.R .fst)
    → cochain q w .fst (N.At.inclusion q v .fst r)
      ≡ BS._·_ (Primitive.augmentation n .fst r) (value q w v)
  cochain-coefficient q w v r = refl

  maybeValue : (q : ℕ) → Word q → Maybe (N.Word q) → Bool
  maybeValue q w nothing = false
  maybeValue q w (just v) = value q w v

  cochain-maybe : (q : ℕ) (w : Word q) (v : Maybe (N.Word q))
    → cochain q w .fst (C.basisValue q v) ≡ maybeValue q w v
  cochain-maybe q w nothing = IsLeftModuleHom.pres0 (cochain q w .snd)
  cochain-maybe q w (just v) = cochain-generator q w v

  private
    attach-value : (q : ℕ) (i : Fin.Fin n) (w : Word q)
      (m : Maybe (Product.Nonempty n)) (v : N.Word q)
      → maybeValue (suc q) (i , w) (C.F.attach q m v)
        ≡ BS._·_ (Primitive.linear n i .fst (C.F.coefficient m)) (value q w v)
    attach-value q i w nothing v = sym
      (cong (λ b → BS._·_ b (value q w v)) (IsGroupHom.pres1 (Primitive.linear n i .snd))
        ∙ BT.0LeftAnnihilates (value q w v))
    attach-value q i w (just a) v = refl

    prefix-value : (q : ℕ) (i : Fin.Fin n) (w : Word q)
      (a : Product.Nonempty n) (v : Maybe (N.Word q))
      → maybeValue (suc q) (i , w) (C.F.prefix q a v)
        ≡ BS._·_ (Primitive.linear n i .fst (Squarefree.monomial n (a .fst))) (maybeValue q w v)
    prefix-value q i w a nothing = sym (BT.0RightAnnihilates (Primitive.linear n i .fst (Squarefree.monomial n (a .fst))))
    prefix-value q i w a (just v) = refl

  internal-zero : (q : ℕ) (w : Word q) (i : Fin.Fin (suc q)) (v : N.Word (suc q))
    → maybeValue q w (C.F.tailFace q i v) ≡ false
  internal-zero zero tt Fin.zero v = refl
  internal-zero zero tt (Fin.suc ()) v
  internal-zero (suc q) (j , w) Fin.zero (a , b , v) = attach-value q j w (C.F.combine a b) v
    ∙ cong (λ r → BS._·_ (Primitive.linear n j .fst r) (value q w v)) (sym (C.F.combine-value a b))
    ∙ cong (λ z → BS._·_ z (value q w v)) (Primitive.nonempty-product-vanishes n j a b)
    ∙ BT.0LeftAnnihilates (value q w v)
  internal-zero (suc q) (j , w) (Fin.suc i) (a , v) = prefix-value q j w a (C.F.tailFace q i v)
    ∙ cong (BS._·_ (Primitive.linear n j .fst (Squarefree.monomial n (a .fst)))) (internal-zero q w i v)
    ∙ BT.0RightAnnihilates (Primitive.linear n j .fst (Squarefree.monomial n (a .fst)))

  private
    face-generator-zero : (q : ℕ) (w : Word q) (i : Fin.Fin (suc (suc q))) (v : N.Word (suc q))
      → cochain q w .fst (C.face q i .fst (N.At.generator (suc q) v)) ≡ false
    face-generator-zero q w Fin.zero (a , v) = cong (cochain q w .fst) (C.face-generator q Fin.zero (a , v))
      ∙ cong (λ b → BS._·_ b (value q w v)) (Product.augmentation-monomial n (a .fst) ∙ a .snd)
      ∙ BT.0LeftAnnihilates (value q w v)
    face-generator-zero q w (Fin.suc i) v = cong (cochain q w .fst) (C.face-generator q (Fin.suc i) v)
      ∙ cochain-maybe q w (C.F.tailFace q i v) ∙ internal-zero q w i v

  face-zero : (q : ℕ) (w : Word q) (i : Fin.Fin (suc (suc q))) (x : N.At.Free (suc q) .fst)
    → cochain q w .fst (C.face q i .fst x) ≡ false
  face-zero q w i = Free.hom-agreement (suc q) Res.K
    (compLeftModuleHom (C.face q i) (cochain q w)) (FM.Maps.zeroHom Res.R (N.At.Free (suc q)) Res.K)
    (face-generator-zero q w i)

  closed : (q : ℕ) (w : Word q) (x : N.At.Free (suc q) .fst)
    → cochain q w .fst (C.differential q .fst x) ≡ false
  closed q w x = Sum.HomSummation.preserves-sum
    (FM.Maps.underlying Res.R {M = N.At.Free q} {N = Res.K} (cochain q w)) (suc (suc q))
    (λ i → C.face q i .fst x)
    ∙ HomotopyFaces.ZeroSum.sum-zero AC.Scalars (suc (suc q))
      (λ i → cochain q w .fst (C.face q i .fst x)) (λ i → face-zero q w i x)

  module Cohomology = Dual.Construction Res.R Res.K Res.K Res.augmented-complex

  class : (q : ℕ) → Word (suc q) → Cohomology.Cohomology q .fst
  class q w = Cohomology.Homology.class q (cochain (suc q) w ,
    LinearHom.Construction.hom-path Res.R (N.At.Free (suc (suc q))) Res.K (funExt (closed (suc q) w)))
