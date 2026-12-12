{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayConcatenation where

-- Actual ordered concatenation respects the sum of May bounds and
-- restricts to normalized filtered cochains. Its differential obeys
-- the same actual Leibniz identity, with explicit successor arities.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as NM
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as Map
import HopfInvariantOne.Algebra.MayNormalizedFiltration as Filtered

module Renaming (n m : ℕ) (ren : Fin.Fin n → Fin.Fin m) where
  module Source = Filtration.Construction n
  module Target = Filtration.Construction m
  module SE = Map.Evaluation n using (monomial-frobenius)
  module TE = Map.Evaluation m using (monomial-frobenius)
  hom = M.renameSlots ren
  module Mapping = Map.Construction n m hom using (BinaryBound)

  binary-image : (v : Source.W.Variable) (k : ℕ)
    → hom .fst (Source.P.monomial-value (Source.W.M.power FCM.⟦ v ⟧ (CF.twoPower k)))
      ≡ Target.P.monomial-value (Target.W.M.power FCM.⟦ ren (v .fst) , v .snd ⟧ (CF.twoPower k))
  binary-image v k = cong (hom .fst) (SE.monomial-frobenius FCM.⟦ v ⟧ k)
    ∙ CF.HomPowers.preserves-frobenius hom k (Source.P.monomial-value FCM.⟦ v ⟧)
    ∙ sym (TE.monomial-frobenius FCM.⟦ ren (v .fst) , v .snd ⟧ k)

  binary-bound : Mapping.BinaryBound
  binary-bound v k = cong (Target.Level.discard (Source.W.cost v) .fst) (binary-image v k)
    ∙ Target.binary-generator (ren (v .fst) , v .snd) k .snd

  open Map.Construction.FromBinary n m hom binary-bound public using (restrict; underlying)

module FullProduct (n m p q : ℕ) where
  module A = Filtration.Construction n using (Filtered)
  module B = Filtration.Construction m using (Filtered)
  module T = Filtration.Construction (n + m) using (Filtered; product; leftLinear; rightLinear)
  module Left = Renaming n (n + m) (Concat.left n m) using (restrict)
  module Right = Renaming m (n + m) (Concat.right n m) using (restrict)

  product : A.Filtered p .fst → B.Filtered q .fst → T.Filtered (p + q) .fst
  product a b = T.product p q (Left.restrict p .fst a) (Right.restrict q .fst b)

  underlying : (a : A.Filtered p .fst) (b : B.Filtered q .fst)
    → product a b .fst ≡ Concat.concatenate n m (a .fst) (b .fst)
  underlying a b = refl

  leftLinear : (b : B.Filtered q .fst) → AbGroupHom (A.Filtered p) (T.Filtered (p + q))
  leftLinear b = compGroupHom (Left.restrict p) (T.leftLinear p q (Right.restrict q .fst b))

  rightLinear : (a : A.Filtered p .fst) → AbGroupHom (B.Filtered q) (T.Filtered (p + q))
  rightLinear a = compGroupHom (Right.restrict q) (T.rightLinear p q (Left.restrict p .fst a))

module FullRightSuc (n m p q : ℕ) where
  module A = Filtration.Construction n using (Filtered)
  module B = Filtration.Construction (suc m) using (Filtered)
  module T = Filtration.Construction (suc (n + m)) using (Filtered; product)
  module Left = Renaming n (suc (n + m)) (Concat.left₊ n m) using (restrict)
  module Right = Renaming (suc m) (suc (n + m)) (Concat.right₊ n m) using (restrict)

  product : A.Filtered p .fst → B.Filtered q .fst → T.Filtered (p + q) .fst
  product a b = T.product p q (Left.restrict p .fst a) (Right.restrict q .fst b)

  underlying : (a : A.Filtered p .fst) (b : B.Filtered q .fst)
    → product a b .fst ≡ Concat.concatenateRightSuc n m (a .fst) (b .fst)
  underlying a b = refl

product : (n m p q : ℕ) → Filtered.Filtered p n .fst → Filtered.Filtered q m .fst
  → Filtered.Filtered (p + q) (n + m) .fst
product n m p q a b = NM.product n m (a .fst) (b .fst) ,
  FullProduct.product n m p q (Filtered.asFiltered p n .fst a) (Filtered.asFiltered q m .fst b) .snd

leftLinear : (n m p q : ℕ) (b : Filtered.Filtered q m .fst)
  → AbGroupHom (Filtered.Filtered p n) (Filtered.Filtered (p + q) (n + m))
leftLinear n m p q b .fst a = product n m p q a b
leftLinear n m p q b .snd = makeIsGroupHom λ a a′ → kerGroup≡ (Filtered.discard (p + q) (n + m))
  (IsGroupHom.pres· (NM.leftLinear n m (b .fst) .snd) (a .fst) (a′ .fst))

rightLinear : (n m p q : ℕ) (a : Filtered.Filtered p n .fst)
  → AbGroupHom (Filtered.Filtered q m) (Filtered.Filtered (p + q) (n + m))
rightLinear n m p q a .fst b = product n m p q a b
rightLinear n m p q a .snd = makeIsGroupHom λ b b′ → kerGroup≡ (Filtered.discard (p + q) (n + m))
  (IsGroupHom.pres· (NM.rightLinear n m (a .fst) .snd) (b .fst) (b′ .fst))

productRightSuc : (n m p q : ℕ) → Filtered.Filtered p n .fst → Filtered.Filtered q (suc m) .fst
  → Filtered.Filtered (p + q) (suc (n + m)) .fst
productRightSuc n m p q a b = NM.productRightSuc n m (a .fst) (b .fst) ,
  (cong (Filtered.F.Level.discard (suc (n + m)) (p + q) .fst)
      (NM.productRightSuc-image n m (a .fst) (b .fst))
    ∙ FullRightSuc.product n m p q (Filtered.asFiltered p n .fst a)
        (Filtered.asFiltered q (suc m) .fst b) .snd)

rightSucLinear : (n m p q : ℕ) (a : Filtered.Filtered p n .fst)
  → AbGroupHom (Filtered.Filtered q (suc m)) (Filtered.Filtered (p + q) (suc (n + m)))
rightSucLinear n m p q a .fst b = productRightSuc n m p q a b
rightSucLinear n m p q a .snd = makeIsGroupHom λ b b′ → kerGroup≡ (Filtered.discard (p + q) (suc (n + m)))
  (IsGroupHom.pres· (NM.rightSucLinear n m (a .fst) .snd) (b .fst) (b′ .fst))

filtered-Leibniz : (n m p q : ℕ) (a : Filtered.Filtered p n .fst) (b : Filtered.Filtered q m .fst)
  → Filtered.d (p + q) (n + m) .fst (product n m p q a b)
    ≡ AbGroupStr._+_ (Filtered.Filtered (p + q) (suc (n + m)) .snd)
      (product (suc n) m p q (Filtered.d p n .fst a) b)
      (productRightSuc n m p q a (Filtered.d q m .fst b))
filtered-Leibniz n m p q a b = kerGroup≡ (Filtered.discard (p + q) (suc (n + m)))
  (NM.normalized-Leibniz n m (a .fst) (b .fst))
