{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenLongAxis where

-- In C(2^(r+2)) × C₂ with a marked second axis, any element
-- surviving r+1 doublings may be used for the long generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; snotz)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import DyadicPowers using (module Op; dyadic; natural; size)
open import CyclicDyadicPair using (Independent; module Pair)
open IsGroupHom

module Long (r m : ℕ) (size-law : size (suc (suc r)) ≡ 2 + m) where
  module M = Pair (suc r) 0 m 0 size-law refl
  axis : fst M.C
  axis = Op.1g M.A.C , M.B.one
  private
    left : GroupHom M.C M.A.C
    left = fst , makeIsGroupHom λ _ _ → refl
    right : GroupHom M.C M.B.C
    right = snd , makeIsGroupHom λ _ _ → refl
    abstract
      period : (x : fst M.C) → dyadic M.C (suc (suc r)) x ≡ Op.1g M.C
      period x = ≡-× (natural left (suc (suc r)) x ∙ M.A.period (fst x))
        (natural right (suc (suc r)) x ∙ M.B.period (dyadic M.B.C (suc r) (snd x)))

  module In (G : Group₀) (y : fst G)
    (marked : T.∥ Σ[ e ∈ GroupEquiv M.C G ] fst (fst e) axis ≡ y ∥₁) where
    private
      module X = GroupStr (snd G)
      abstract
        exponent : (x : fst G) → dyadic G (suc (suc r)) x ≡ X.1g
        exponent x = T.rec (X.is-set _ _) (λ { (e , _) →
          let u = invEq (fst e) x
          in cong (dyadic G (suc (suc r))) (sym (secEq (fst e) x))
            ∙ sym (natural (GroupEquiv→GroupHom e) (suc (suc r)) u)
            ∙ cong (fst (fst e)) (period u) ∙ pres1 (snd e) }) marked

        twice : Op.twice G y ≡ X.1g
        twice = T.rec (X.is-set _ _) (λ { (e , p) →
          cong (Op.twice G) (sym p) ∙ sym (pres· (snd e) axis axis)
            ∙ cong (fst (fst e)) (≡-× (GroupStr.·IdR (snd M.A.C) _) (M.B.period M.B.one))
            ∙ pres1 (snd e) }) marked

        indivisible : (x : fst G) → ¬ (Op.twice G x ≡ y)
        indivisible x t = T.rec Empty.isProp⊥ (λ { (e , p) →
          snotz (cong (λ u → fst (snd u)) (sym (retEq (fst e) axis)
            ∙ cong (invEq (fst e)) (p ∙ sym t)
            ∙ pres· (snd (invGroupEquiv e)) x x)
            ∙ cong fst (M.B.period (snd (invEq (fst e) x)))) }) marked

    abstract
      independent : (x : fst G) → ¬ (dyadic G (suc r) x ≡ X.1g) → Independent G (suc r) 0 x y
      independent x p = exponent x , twice , p ,
        (λ z → indivisible X.1g (X.·IdL _ ∙ sym z)) , indivisible (dyadic G r x)

open import FifteenPrimary using (K; comm; module Model)
open import FifteenMark using (Marked; short; long-axis)
import FifteenMark
import FifteenBinary as Base

private module Axis = Long.In 3 30 refl K short FifteenMark.marked
open Axis public using (independent)

module _ (x : fst K) (p : ¬ (dyadic K 4 x ≡ Op.1g K)) where
  private module Chart = Model.With K comm x short (independent x p)

  marked : Marked
  marked = Chart.chart Base.bound , Chart.second

  first : fst (fst (fst marked)) long-axis ≡ x
  first = Chart.first
